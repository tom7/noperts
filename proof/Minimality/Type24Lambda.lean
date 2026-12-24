module

public import Minimality.Type24Chain
public import Minimality.SlideDS
public import Minimality.RobustCert

@[expose] public section

/-!
# Type 24 at every metric: (L) from the high test, the chain without `r4 > 1`, and 20.9′

`FEWER-FACES-PROOFS.md` §20, continued (refereed 2026-10-22, scratch `referee_OO/`), at `K`'s own
metric.  Arc `b` of the cap face `1 0 b` (views `d(t) = e_a + t e_b`, `wpView x b t`), the other
axis `c` and the WP corner `q` (arc 2: `b, c, q = 2, 6, 4`; arc 6: `6, 2, 5`), in oblique
coordinates `x q = x 1 + a e_a + b' e_b + c' e_c`.  With `ℓ1 = z_q − z_c`, `ℓ2 = z_0 − z_q`,
`ℓ3 = z_b − z_0` at the view `d(t)`:

* **Lemma 20.10** (`Lambda.identity`, `Lambda.lemma_20_10`, `Lambda.lemma_20_10_strict`; at
  `K`'s metric `lemma_20_10_wp`): if `a, b' > 0`, `a + b' < 1 < c'`, `t_l < t_h`, `h_bc ≤ 0`,
  `ℓ1(t_h) ≥ 0`, `ℓ2(t_h) ≤ 0`, `ℓ3(t_l) ≤ 0` and
  (Λ) `b'(c' − 1)(t_h − t_l) ≤ (a + b' + c' − 1)(a t_l − b')`, then `ℓ1(t_l) ≥ 0`, and
  `ℓ1(t_l) > 0` if (Λ) is strict.  The proof is OO's linear identity (`cu12_Lambda.lean`,
  denominators cleared), reused verbatim; the strict clause is new.
* **The window chain, general form** (`windowChain_gen`): Theorem 20.4 with `a + b' < 1`
  replaced by "`a + b' < 1` or (L2)" (**Theorem 20.4″**: (L2) is `z0 > z_q` wherever `z0 = z_b`
  on the arc, `WPL2At`; its closed form at `t3` is `wpL2_of_poly`), and (L) supplied by
  `c' ≤ 1`, by (L) itself (`WPLAt`), by (H⁺) (`HPlus`), or by **Corollary 20.11** (`LamCond`:
  `τ_h` with the rim `(0, b, c, q)`, `a + b' < 1 < c'`, (Λ), at a metric with `h_bc ≤ 0`).
  Factored through `windowChain_core` (`t3 ∈ [t_l, t_h)` with `z0 = z_b`, `u_c(t3) ≤ 0`) and
  `wpChain_of_pos` (WP's chain just above `t3` from `ℓ1(t3), ℓ2(t3) > 0`).
* **Rupert forms** (`ChainData`: the window-chain data without `a + b' < 1` and without (L);
  `ChainData.cases`, `isRupert_chainData2`, `isRupert_chainData6`).  20.4″:
  `isRupert_chainData2_L2`, `isRupert_chainData6_L2`.  20.11: `WindowChainΛ` (the data with
  `τ_h = T′` of rim `(0, b, c, q)` and (Λ)), `isRupert_windowChainΛ2`, `isRupert_windowChainΛ6`,
  and on the closed obtuse octant `isRupert_windowChainΛ_octant`.
* **Theorem 20.9′** (`isRupert_type24_uniform_side`): side-covered cosines (20.8′) and the window
  chain on arc 2 or arc 6, with `c4 ≤ 1` or (H⁺) (`WindowChain`) or with (Λ) (`WindowChainΛ`),
  make `K` Rupert at every metric.

Not formalized: the LPs deciding (H_h), (H_l), (H⁺) and side-safety (carried as X-only
∀-statements), the third item `012/0345` of §13 (per-arc certificates), Conjecture B_DS, the
per-class certificates of §16, the counts.
-/

namespace Minimality

open Finset
open scoped RealInnerProductSpace

/-! ### Lemma 20.10: the linear identity -/

namespace Lambda

end Lambda

/-! ### The forms `ℓ1, ℓ2, ℓ3` at `K`'s metric -/

section Forms

variable {x : Fin 7 → ℝ³} {b c q : Fin 7} {aq bq cq : ℝ}

end Forms

/-! ### The window chain, general form -/

/-! ### Rupert forms -/

/-- **The data of the window chain on one arc, without `a + b' < 1` and without (L)**: the face
interval `[lo, hi]` (`lo ≥ 0`) on which `B`'s rim is WP's pentagon (`WPItem`, off a finite set
`S` of views), the tests `τ_h`, `τ_l` at views `t_l, t_h ∈ [lo, hi]` with the rims
`(yh, ah, ch, bh)`, `(yl, al, cl, bl)` certified up to their depth patterns (`QuadTest'`), the
X-only hypotheses (H_h), (H_l), and the ties `z0 = z_b` at `t_h` and `z_q = z_c` at `t_l`
excluded. -/
structure ChainData (x : Fin 7 → ℝ³) (b c q i : Fin 7) (Xa Xb Xc : Fin 7 → ℝ) where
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
  Hh : ∀ ua ub uc : ℝ, uc ≤ 0 → 0 < ua + th * ub → CovFails Xa Xb Xc ua ub uc yh ch ah bh →
    ua ≤ ub
  Hl : ∀ ua ub uc : ℝ, uc ≤ 0 → 0 < ua + tl * ub → CovFails Xa Xb Xc ua ub uc yl cl al bl →
    ub ≤ ua
  testH : QuadTest' (univ.image x) (wpView x b th) (x yh) (x ah) (x ch) (x bh)
  testL : QuadTest' (univ.image x) (wpView x b tl) (x yl) (x al) (x cl) (x bl)
  n0b : ⟪x 0, wpView x b th⟫ ≠ ⟪x b, wpView x b th⟫
  nql : ⟪x c, wpView x b tl⟫ ≠ ⟪x q, wpView x b tl⟫
  wp : ∀ t, lo < t → t < hi → t ∉ S → WPItem x b c q i t

end Minimality

end
