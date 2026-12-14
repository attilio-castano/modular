"""Follow the returned buffers back to the calls that produce them.

The surrounding unmodeled code and the layout of each call are covered
by the reader's independent whole-module profile check.
"""

from execution import Call, Execution


def _check(condition: Bool) raises:
    if not condition:
        raise Error("unsupported execution binding")


def _buffer(call: Call, slot: Int) raises -> String:
    """Recover the chain and planner slot of a returned tensor."""
    _check(call.callee.startswith("__primitive_") and len(call.args) == 3)
    _check(
        call.operand(0) == "%arg5" and call.operand(2) == String("%5#", slot)
    )
    return call.operand(1)


def direct_gather(g: Execution) raises -> Bool:
    """Does the final gather consume the same buffer as the accepted count?"""
    _check(len(g.outputs) == 6)
    var accepted = g.returned(1)
    var gather = g.returned(2, 1)
    var length = g.returned(3)
    var position = g.returned(4)
    var prefill = g.returned(5)
    _check(gather.callee.startswith("__static_reshape_slice_slice_"))
    var direct = gather.operand(8) == accepted.operand(2)
    var decision = _buffer(accepted, 8 if direct else 9)
    var commit = _buffer(length, 10)
    var first = _buffer(prefill, 1 if direct else 8)
    _check(_buffer(position, 11 if direct else 12) == commit)
    _check(gather.operand(10) == decision)
    var writer = g.producer(decision)
    if direct:
        var reload = g.producer(commit)
        _check(reload.callee.startswith("__slice_slice_sub_"))
        _check(reload.operand(7) == prefill.operand(2))
        _check(reload.operand(10) == accepted.operand(2))
        _check(reload.operand(13) == decision)
        var tail = len(writer.args) - 3
        _check(writer.operand(tail) == prefill.operand(2))
        _check(writer.operand(tail + 1) == accepted.operand(2))
        _check(writer.operand(tail + 2) == first)
        _check(
            g.producer(first).callee.startswith("__range_static_reshape_equal_")
        )
    else:
        _check(first == decision and decision == commit)
        _check(gather.operand(8) == "%5#11")
        _check(len(writer.args) >= 5)
        for i in range(5):
            _check(
                writer.operand(len(writer.args) - 5 + i) == String("%5#", 8 + i)
            )
    return direct


def width_read(g: Execution) raises -> Tuple[Bool, String, String]:
    """Trace the cache output through the delta call to the shape writer.

    In the shared form the trim and correction consume a common dimension.
    The other form computes them separately. In both, the scalar buffer
    must agree with its producing chain and the dependent allocation.
    """
    _check(len(g.outputs) == 4)
    var delta = g.returned(3, 1)
    var shared = delta.callee.startswith("__range_static_broadcast_to_3_")
    _check(shared or delta.callee.startswith("__static_broadcast_to_3_range_"))
    var at = 0 if shared else 7
    var increment = g.producer(delta.operand(at))
    _check(
        increment.callee
        == ("__add_cast_cast_async" if shared else "__add_async")
    )
    var buffer = delta.operand(at + 1)
    _check(increment.operand(1) == buffer)
    _check(increment.operand(2) == delta.operand(at + 2))
    var allocated = g.producer(increment.operand(2))
    _check(allocated.callee == "__primitive_12_async")
    _check(allocated.operand(0) == increment.operand(0))
    var shape = g.producer(increment.operand(0))
    _check(shape.callee == "__primitive_15_async" and len(shape.args) == 2)
    _check(shape.operand(1) == buffer)
    _check(g.producer(buffer).callee == "__primitive_12_async")
    var trim = g.returned(2, 1)
    _check(trim.callee.startswith("__range_cast_1_range_cast_"))
    _check((trim.operand(4) == delta.operand(at)) == shared)
    if shared:
        _check(shape.operand(0) == "%arg10")
    return (shared, shape.operand(0), buffer^)
