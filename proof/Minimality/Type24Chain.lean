module

public import Minimality.Type24Metric
public import Minimality.Type24WP

@[expose] public section

/-!
# Type 24 at every metric: the window chain (§20.3–20.5) and a uniform statement (20.9)

`FEWER-FACES-PROOFS.md` §20 (refereed 2026-10-22), at `K`'s own metric (the depth at a view `d`
is `⟪·, d⟫`).  Arc 2 is the arc `d(t) = e_a + t e_b` of the cap face `1 0 2` (`wpView x 2 t`),
WP_2 asks `z6 < z4 < z0 < z2` there (`WPChain x 2 6 4 t`); arc 6 is the mirror (`2 ↔ 6`,
`4 ↔ 5`, `b ↔ c`).  Everything is stated once for a general arc `b` with the other axis `c`
and the WP corner `q` (oblique coordinates `Xa, Xb, Xc` in the frame `x 1; e_a, e_b, e_c`).

* **Lemma 20.3 (WP at the view `t3`)** (`wpChain_after`): if `z0 = z2` at the view `t3 ≥ 0`,
  `g_b > h_ab`, `u_c(t3) ≤ 0`, `a4 + b4 < 1` and (L) (`c4 ≤ 1`, or `z4 > z6` at `t3`), then WP_2's
  depth chain holds at every view `t ∈ (t3, t3 + ε)`.  (At `t3`, `z0 = z2 = w > 0` since
  `(1 + t3) w = ⟪d, d⟫`.)  `t3 = (g_a − h_ab)/(g_b − h_ab)` (`wpView_t3`); Rupert form
  `isRupert_wp2_after` (`t3 ∈ [lo_f, hi_f)`).
* **Theorem 20.4 (the window chain)** (`windowChain`): two circle-2 tests `τ_h`, `τ_l` at the
  views `t_h`, `t_l ∈ [lo, hi]`, with the X-only hypotheses (H_h) (every failure pattern of
  `τ_h` forces `u_b ≥ u_a` on `U(t_h) = {u_c ≤ 0, u_a + t_h u_b > 0}`, `CovFails`) and (H_l);
  under (S) (`u_c ≤ 0` at both views, `g_b > h_ab`) and (L) or (H⁺), either a test does not fail
  or WP_2's chain holds just above `t3 ∈ [lo, hi)`, off the hyperplanes `z0 = z2` at `t_h`,
  `z4 = z6` at `t_l`, `t_h`.  The proof is Cramer-free: `ℓ3 = z2 − z0` is increasing in `t`, so
  `t_l ≤ t3 < t_h`, and `u_c`, `ℓ1` are linear in `t`.
* **Rupert forms** (`WindowChain`: the data of 20.4 on one arc, X-only except for the ties and
  the certificates of the two tests and of WP; `isRupert_windowChain2`, `isRupert_windowChain6`):
  under (S), `K` is Rupert.  **Corollary 20.5** (`isRupert_windowChain_octant`): on the closed
  obtuse octant `c_ab, c_ac, c_bc ≤ 0`, (S) holds at all lengths.
* **Theorem 20.9 (a uniform statement)** (`isRupert_type24_uniform`): two acute-safe cap edges
  (`Type24.TwoSafe`, Theorem 20.8) and the window chain on arc 2 or arc 6 make `K` Rupert at
  `K`'s own metric, whatever its angles and lengths (off the ties and HDNs carried by the data).

Not formalized: Proposition 20.7 (the per-class LP certificates) and the class counts; that `B`'s
rim is `(6, 4, 0, 2, 3)` on `(lo_f, hi_f)` is part of the data (`WPItem` off a finite set of
views), as in `isRupert_m1_corner_wp`.
-/

namespace Minimality

open Finset
open scoped RealInnerProductSpace

/-! ### Linear functions of the arc parameter -/

/-! ### Lemma 20.3: WP at the view `t3` -/

/-! ### Theorem 20.4: the window chain -/

/-! ### Rupert forms -/

/-- **The data of the window chain (Theorem 20.4) on one arc**: the face interval `[lo, hi]`
(`lo ≥ 0`) on which `B`'s rim is WP's pentagon (`WPItem`, off a finite set `S` of views), the
tests `τ_h`, `τ_l` at views `t_l, t_h ∈ [lo, hi]` with the rims `(yh, ah, ch, bh)`,
`(yl, al, cl, bl)` certified up to their depth patterns (`QuadTest'`), the X-only hypotheses
(H_h), (H_l), `a + b' < 1` and `c ≤ 1` or (H⁺), and the three ties excluded. -/
structure WindowChain (x : Fin 7 → ℝ³) (b c q i : Fin 7) (Xa Xb Xc : Fin 7 → ℝ) where
  lo : ℝ
  hi : ℝ
  tl : ℝ
  th : ℝ
  yh : Fin 7
  ah : Fin 7
  ch : Fin 7
  bh : Fin 7
  yl : Fin 7
  al : Fin 7
  cl : Fin 7
  bl : Fin 7
  S : Finset ℝ
  hlo : 0 ≤ lo
  hlol : lo ≤ tl
  hloh : lo ≤ th
  hhi : th ≤ hi
  hr : Xa q + Xb q < 1
  Hh : ∀ ua ub uc : ℝ, uc ≤ 0 → 0 < ua + th * ub → CovFails Xa Xb Xc ua ub uc yh ch ah bh →
    ua ≤ ub
  Hl : ∀ ua ub uc : ℝ, uc ≤ 0 → 0 < ua + tl * ub → CovFails Xa Xb Xc ua ub uc yl cl al bl →
    ub ≤ ua
  hL : Xc q ≤ 1 ∨
    ((∀ ua ub uc : ℝ, uc ≤ 0 → 0 < ua + th * ub → CovFails Xa Xb Xc ua ub uc yh ch ah bh →
        uc ≤ covDepth Xa Xb Xc ua ub uc q) ∧
      (∀ ua ub uc : ℝ, uc ≤ 0 → 0 < ua + tl * ub → CovFails Xa Xb Xc ua ub uc yl cl al bl →
        uc ≤ covDepth Xa Xb Xc ua ub uc q))
  testH : QuadTest' (univ.image x) (wpView x b th) (x yh) (x ah) (x ch) (x bh)
  testL : QuadTest' (univ.image x) (wpView x b tl) (x yl) (x al) (x cl) (x bl)
  n0b : ⟪x 0, wpView x b th⟫ ≠ ⟪x b, wpView x b th⟫
  nqh : ⟪x c, wpView x b th⟫ ≠ ⟪x q, wpView x b th⟫
  nql : ⟪x c, wpView x b tl⟫ ≠ ⟪x q, wpView x b tl⟫
  wp : ∀ t, lo < t → t < hi → t ∉ S → WPItem x b c q i t

namespace Type24

variable {x : Fin 7 → ℝ³} (T : Type24 x)
include T

end Type24

end Minimality

end
