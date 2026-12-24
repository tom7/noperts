module

public import MinimalityExtra.TriakisNearCerts
public import MinimalityExtra.NearViewCones

/-!
# The views of the triakis tetrahedron near which small rotations never fit

The symmetries of the tetrahedron and `u ↦ -u` bring every view into the chamber `u₁ ≥ u₃ ≥ u₂ ≥ 0`, which is 1/48 of the sphere. We cut out a cone of
views around the mirror normal `(1, 0, 1)`. `chamber`: at every other view of the chamber no motion with `0 < |x| ≤ 1 / 200` satisfies the rows. The proof
is a division of the chamber into triangles. Each of them lies in the cone or has certificates.
-/

@[expose] public section

namespace MinimalityExtra.TriakisNear
open NearCover NoFitOr

/-- `|2 u₂|, |u₁ - u₃| ≤ (u₁ + u₃) / 16` -/
def capG : List V3 := [(1, -32, 1), (1, 32, 1), (-15, 0, 17), (17, 0, -15)]

/-- **The views of the chamber.** -/
theorem chamber : NoFitOr dat (Cone (1, 0, 1) capG) [(1, 0, -1), (0, -1, 1), (0, 1, 0)] :=
  (split (-9, 9, 22)
  (split (-9, 22, 9)
  (split (9, -22, 9)
  (split (9, 9, -22)
  (of_good (by exact c0))
  (split (612, 1573, -1899)
  (of_good (by exact c1))
  (split (9, -208, 69)
  (split (630, 1144, -1059)
  (of_good (by exact c2))
  (split (-162, -2288, 591)
  (split (1497, 2288, -1926)
  (of_good (by exact c3))
  (split (-51, -416, 90)
  (split (6441, 9152, -7299)
  (split (-280848, 1859, 304443)
  (split (219138, -505219, -195543)
  (split (45039, 336193, -68634)
  (of_good (by exact c4))
  (split (426579, -1012297, -402984)
  (of_cone 4 0 3 (7349, 399, 6777) (3681, 117, 3395) (14563, 681, 13705) (by decide))
  (of_good (by exact c5))))
  (of_good (by exact c6)))
  (split (114186, 167167, -137781)
  (of_good (by exact c7))
  (split (-45039, -336193, 68634)
  (of_cone 2 0 12 (2499, 117, 2213) (3681, 117, 3395) (7349, 399, 6777) (by decide))
  (of_good (by exact c8)))))
  (split (-2697, -18304, 3555)
  (of_cone 0 10 12 (1, 0, 1) (64, 3, 64) (3681, 117, 3395) (by decide))
  (split (-7863, 18304, 7005)
  (of_good (by exact c9))
  (split (6915, 0, -7201)
  (split (-15351, 36608, 14493)
  (of_good (by exact c10))
  (of_cone 3 0 4 (14563, 681, 13705) (3681, 117, 3395) (7201, 282, 6915) (by decide)))
  (of_good (by exact c11))))))
  (of_good (by exact c12))))
  (of_good (by exact c13))))
  (of_good (by exact c14)))))
  (of_good (by exact c15)))
  (split (9, 9, -22)
  (of_good (by exact c16))
  (split (234, -293, -351)
  (of_good (by exact c17))
  (split (-234, -160, 351)
  (split (585, -698, -702)
  (of_good (by exact c18))
  (split (-195, -64, 234)
  (split (-195, -655, 234)
  (split (429, 83, -468)
  (of_good (by exact c19))
  (of_cone 7 0 11 (12, 0, 11) (1, 0, 1) (3681, 117, 3395) (by decide)))
  (of_good (by exact c20)))
  (of_good (by exact c21))))
  (of_good (by exact c22))))))
  (of_good (by exact c23)))

end MinimalityExtra.TriakisNear
