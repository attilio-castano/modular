"""Verify stores individually, then change just one operand."""

from std.testing import assert_equal
from kernel import check, ACCEPTED, INVALID, MISMATCH
from logic import implies, falsehood
from syntax import Terms
import effects
import effect_proof


def run() raises:
    var code = effect_proof.reference()
    effects.validate(code)
    var p = Terms()
    effect_proof.prove(p, code)
    var t = Terms()
    effects.required(t, code)
    assert_equal(check(p, t, 25_000_000), ACCEPTED)
    for side in range(2):
        for place in [4, 7, 13, 18, 20, 22]:
            var bad = code.copy()
            var at = side * effects.WORDS + place
            if place == 4:
                bad[at] = 7
                var blocked = False
                try:
                    effects.validate(bad)
                except:
                    blocked = True
                assert_equal(blocked, True)
                continue
            bad[at] = (
                6 if place == 7 else 7 if place == 13 or place == 18 else 5
            )
            effects.validate(bad)
            var changed = Terms()
            effects.required(changed, bad)
            assert_equal(check(p, changed, 25_000_000), MISMATCH)
            if place == 18:
                var j = side * effects.FIELDS + effects.POSITION
                var proof = effect_proof.refute_position(bad, side)
                var goal = changed.roots[j]
                changed.roots = List[Int]()
                changed.roots.append(implies(changed, goal, falsehood(changed)))
                assert_equal(check(proof, changed, 25_000_000), ACCEPTED)
                var original = effect_proof.refute_position(code, side)
                assert_equal(check(original, changed, 25_000_000), INVALID)
    print(
        "PASS all ten decision stores, twelve controls and two position"
        " refutations"
    )


def main() raises:
    run()
