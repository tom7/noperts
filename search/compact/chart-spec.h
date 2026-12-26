// The local charts of a solid, as data.
//
// Next to a few special views the first order of the leaf inequality vanishes
// at the identity, and the boxes of the main cover would never end. A family
// of charts gives such a neighbourhood other coordinates x = (s, x1, x2, a, b),
// where s is the distance from the special pose:
//
//   point   The view is n = e + c1 b1 + c2 b2.
//             Region 1: (c1, c2) = s (x1, x2), and r = 1.
//             Region 2: one of c1, c2 is s or -s (the view face: 0 and 1 for
//             c1, 2 and 3 for c2), the other one is s x1, and r = x2.
//   curve   All views on a curve are special: n = e + t b2 + c b1, t = x1.
//             Region 1: c = s x2, r = 1.
//             Region 2: c = s or -s (view face 0 or 1), r = x2.
//
// In all of them the quaternion is (q, u) with
//   u = s r (u0 w0 + u1 w1 + s^k l u2 w2),
// where one of the u_i is 1 or -1 (the rotation face is 2 i, or 2 i + 1 for
// -1), and the others are a and b, in this order. All of s, x1, x2, a, b are in
// intervals, so a box of a chart is a product of five intervals.
//
// A file (charts/*.txt) has keywords with rational numbers. Everything after a
// # is a comment.
//
//   chart NAME            begins a family
//   region NAME           the region of the solid's file that it helps to cover
//   kind point            or curve
//   e, b1, b2, w0, w1, w2 X Y Z      the vectors above; integers
//   size S                s is in [0, S]
//   wedge                 only c1, c2 >= 0
//   curve_range T0 T1     t is in [T0, T1]
//   spin_power K          k above; 0 if this is absent
//   spin_factor L         l; 1 if this is absent
//   scalar Q              q; 1 if this is absent
//   chamber A B           only the views with A c1 + B c2 >= 0 matter (or
//                         A t + B c >= 0 for a curve)
//   mirror M0 M1 M2 M3    use the inequality of the cell for this improper
//                         symmetry (cell_reflections in solid.h) with
//                         multipliers l0 + l1 r
//   skip R V F            no chart for this region, view face, rotation face
//   only_rotation_face F  no charts for the others
//   loose I J             the inner vertex I may touch the outer vertex J with
//                         a weight s: for vertices that are next to each other
//                         in the shadow, and not I = J (which is always used)
//   unused I ...          vertices that can't touch, inside of the shadow
//   depth D               for the search: the largest depth of a tree
