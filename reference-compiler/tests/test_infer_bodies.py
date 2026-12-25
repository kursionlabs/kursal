"""Each function body is inferred by its own `FnInfer`: what one body opens, defers or captures does not reach
the next."""

import unittest

from tests import test_closure_boundary

# Unrelated bodies that open a brand, take a generic brand of the same name, map with a foreach that reads
# a local, and leave a literal's type to be determined later.
BODIES = (
    '''fn tagged(n: u32) -> exists 'r. (core::cap::Brand['r], u32) {
    let exists 'a. w = core::cap::fresh();
    pack 'a. (w, n)
}''',
    "forall 'a. fn same(b: core::cap::Brand['a]) -> core::cap::Brand['a] { b }",
    '''fn mapped() -> u32 {
    let bias = 2u32;
    let m = foreach item of (3u32, 4u32) { (item, bias) };
    let (a, b) = m;
    let (x, y) = a;
    let (z, w) = b;
    x + y + z + w
}''',
    "fn deferred() -> u32 { let v = 5; v + 1u32 }",
)
MAIN = '''fn main() -> i32 {
    let exists 'x. (w, n) = tagged(5u32);
    let kept = same(w);
    (n + mapped() + deferred()) as i32
}'''


class InferBodiesTests(unittest.TestCase):
    run_source = test_closure_boundary.ClosureBoundaryTests.run_source

    def test_consecutive_bodies_keep_their_own_state(self):
        self.run_source("\n".join((*BODIES, MAIN)), 22)

    def test_bodies_in_the_other_order(self):
        self.run_source("\n".join((MAIN, *reversed(BODIES))), 22)


if __name__ == "__main__":
    unittest.main()
