"""Isolate the flat SSA reader from model fingerprints and proof construction."""

from std.testing import assert_equal, assert_raises
from execution import read_execution
from bindings import width_read


def _edges() raises:
    # No fingerprints in this unit test. A matching shape read elsewhere
    # in the region is insufficient to identify the returned correction.
    var body = String(
        "\n  } execute (%arg0: t) {\n"
        "    %buf = mogg.compiled.call @__primitive_12_async(%arg0)\n"
        "    %arm = mogg.compiled.call @__primitive_15_async(%arg12, %buf)\n"
        "    %dim = mogg.compiled.call @__primitive_15_async(%arg13, %buf)\n"
        "    %inc = mogg.compiled.call @__primitive_12_async(%dim)\n"
        "    %sum = mogg.compiled.call @__add_async(%dim, %buf, %inc)\n"
        "    %cache:2 = mogg.compiled.call @__static_broadcast_to_3_range_a("
        "%arg0, %arg0, %arg0, %arg0, %arg0, %arg0, %arg0, %sum, %buf, %inc)\n"
        "    %trim:2 = mogg.compiled.call @__range_cast_1_range_cast_b("
        "%arg0, %arg0, %arg0, %arg0, %arm)\n"
        "    mef.output %arg0, %arg0, %trim#1, %cache#1 : t\n  }\n"
    )
    var shared, source, buffer = width_read(read_execution(body))
    assert_equal(shared, False)
    assert_equal(source, "%arg13")
    assert_equal(buffer, "%0")
    for broken in [
        body.replace("%sum, %buf,", "%sum, %inc,"),
        body.replace("%sum, %buf, %inc)", "%sum, %buf, %buf)"),
        body.replace("%dim, %buf, %inc", "%arm, %buf, %inc"),
        body.replace("%cache#1", "%cache#0"),
    ]:
        with assert_raises():
            _ = width_read(read_execution(broken))


def main() raises:
    _edges()
    var fixture = String(
        "\n  } execute (%arg0: t) {\n"
        "    %0:2 = mogg.compiled.call @send(%1, %arg0) : t\n"
        "    %1 = mogg.compiled.call @read(%arg0) : t\n"
        "    mef.output %0#1 : t\n  }\n"
    )
    var renamed = fixture.replace("%1", "%buffer").replace("%0", "%pair")
    var graph = read_execution(renamed)
    assert_equal(graph.canonical, fixture)
    var send = graph.returned(0, 1)
    assert_equal(send.callee, "send")
    assert_equal(graph.producer(send.operand(0)).callee, "read")
    assert_equal(send.operand(1), "%arg0")
    with assert_raises():
        _ = graph.returned(0, 0)
    with assert_raises():
        _ = graph.returned(1, 1)
    with assert_raises():
        _ = send.operand(2)
    for broken in [
        renamed.replace("%buffer =", "%other ="),
        renamed.replace("%buffer", "%pair"),
        renamed.replace("%buffer", "%arg0"),
        renamed.replace("%buffer", "%09"),
        renamed.replace("%buffer", "%1a"),
        renamed.replace("%pair", "%"),
        renamed + fixture,
    ]:
        with assert_raises():
            _ = read_execution(broken)
    print("PASS flat execution definitions, references and result identity")
