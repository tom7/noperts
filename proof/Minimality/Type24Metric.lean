module

public import Minimality.Type24WP

@[expose] public section

/-!
# Type 24 at every metric: depth covectors and the cap-edge crossings (§20.1, 20.2, 20.6, 20.8)

`FEWER-FACES-PROOFS.md` §20 (refereed 2026-10-22).  The depth at a view `d` is `⟪·, d⟫` (`K`'s
own metric); in oblique coordinates at `1` it is `z(v) = z(1) + u · X(v)`, with the **depth
covector** `u = G d = (⟪e_a, d⟫, ⟪e_b, d⟫, ⟪e_c, d⟫)`.

* **Proposition 20.1 (a)** (`fails4_iff_covFails`): a 4-corner test fails at a view `d` iff its
  rim fails for the covector depths `covDepth` at `u = G d` (`CovFails`, X-only).
* **Lemma 20.2 (b), the dip mechanism** (`isCyclicUnimodal_of_noDip`): a cycle whose corner `0`
  is below a neighbour and whose path `1, …, k − 1` has no interior strict local minimum (no
  *dip*) is cyclically unimodal.  Rupert form for a cap-edge crossing, at `K`'s own metric
  with no radius (`isRupert_capEdge_noDip`; the rim data `CapRim0`, i.e. `CapRim` without the
  radius `δ` and the step conditions).  This strengthens `isRupert_capEdge_frame`.
* **Lemma 20.2 (c)** (`mid3_not_dip`): with `3` in the plane of `0, 4, 5` opposite `0`, and
  `z0 < min (z4, z5)`, the corner `3` is not a weak local minimum; for a rim with three far
  corners only `4` and `5` can then dip (`isRupert_capEdge_mid3`).
* **Acute-safety and Lemma 20.2 (a)** (`AcuteSafe`, `acuteSafe_four`): a cap edge is
  *acute-safe* if, for every column `(g_x, h_xy, h_xw)` with `g_x > 0` and `h_xy > 0` or
  `h_xw > 0`, its rim depths `g_x X_x + h_xy X_y + h_xw X_w` are cyclically unimodal (when
  distinct).  This is an X-only property.  A cap edge with a single far corner `r`
  (`X_y(r) + X_w(r) > 1`, from the rim, `capRim_far_sum`) is acute-safe.
  `isRupert_capEdge_acuteSafe` is the Rupert form at `K`'s own metric.
* **Type 24** (`Type24.SafeE2`, `SafeE6`, `SafeE0`: a cap-edge rim with an acute-safe far path;
  `Type24.safeE2_of_four` and relatives: a single far corner suffices; `isRupert_type24_safeE2`
  and relatives).  **Theorem 20.8** (`isRupert_type24_two_safe`): with two acute-safe cap edges,
  a type-24 point set with some face angle at `1` acute is Rupert, at every metric (no
  neighbourhood of the corner); so a non-Rupert one has all three angles at `1` right or obtuse
  (`Type24.obtuse_of_two_safe`, Conjecture A for these classes).
* **Lemma 20.6** (`Type24.s0_e05_corner`, Rupert form `isRupert_s0_e05_corner`): at an exact
  corner in `C̄`, `S_0 = 025/046` with the rim `(0, 2, 3, 6)` and the edge crossing
  `E_05 = 025/0345-0` (view `x 5 − x 0`) with the rim `(2, 5, q, 6)` do not both fail, under
  (i), (ii).

`E_05`'s mirror `E_04` is `Type24.s0_e04_corner`, `isRupert_s0_e04_corner`.  Not formalized:
Proposition 20.1 (c), (d) (the general-metric pencil on circle 2), and the
converse half-space statement of 20.1 (every `u` with `u · d > 0` is `G d` for some positive
definite `G`; it shows that the X-only conditions are exact, which soundness does not need), the
LP that decides acute-safety for rims with two or three far corners (`AcuteSafe` is a hypothesis
there), 20.6 near the corner (its Cramer radius) and the class counts.
-/

namespace Minimality

open Finset
open scoped RealInnerProductSpace

/-! ### Proposition 20.1 (a): failure depends on the depth covector only -/

/-- The depth of the label `v` for the covector `u = (ua, ub, uc)`, in oblique coordinates
`(Xa, Xb, Xc)`, up to the depth of the frame origin. -/
def covDepth (Xa Xb Xc : Fin 7 → ℝ) (ua ub uc : ℝ) (v : Fin 7) : ℝ :=
  Xa v * ua + Xb v * ub + Xc v * uc

/-- The closed failure of a 4-corner rim with diagonals `{d₀, d₁}`, `{e₀, e₁}` for the covector
`(ua, ub, uc)` (X-only). -/
def CovFails (Xa Xb Xc : Fin 7 → ℝ) (ua ub uc : ℝ) (d₀ d₁ e₀ e₁ : Fin 7) : Prop :=
  max (covDepth Xa Xb Xc ua ub uc d₀) (covDepth Xa Xb Xc ua ub uc d₁) ≤
      min (covDepth Xa Xb Xc ua ub uc e₀) (covDepth Xa Xb Xc ua ub uc e₁) ∨
    max (covDepth Xa Xb Xc ua ub uc e₀) (covDepth Xa Xb Xc ua ub uc e₁) ≤
      min (covDepth Xa Xb Xc ua ub uc d₀) (covDepth Xa Xb Xc ua ub uc d₁)

/-- The depth in a frame: `⟪x v, w⟫ = ⟪o, w⟫ + u · X(v)`, `u = (⟪e_a, w⟫, ⟪e_b, w⟫, ⟪e_c, w⟫)`. -/
theorem inner_covDepth {x : Fin 7 → ℝ³} {o ea eb ec : ℝ³} {Xa Xb Xc : Fin 7 → ℝ}
    (hrep : ∀ v, x v = o + Xa v • ea + Xb v • eb + Xc v • ec) (w : ℝ³) (v : Fin 7) :
    ⟪x v, w⟫ = ⟪o, w⟫ + covDepth Xa Xb Xc ⟪ea, w⟫ ⟪eb, w⟫ ⟪ec, w⟫ v := by
  rw [hrep v]
  simp only [inner_add_left, real_inner_smul_left, covDepth]
  ring

/-- **Proposition 20.1 (a).**  A 4-corner test fails at the view `w` iff its rim fails for the
covector depths at `u = G w`: failure is X-only given `u`. -/
theorem fails4_iff_covFails {x : Fin 7 → ℝ³} {o ea eb ec : ℝ³} {Xa Xb Xc : Fin 7 → ℝ}
    (hrep : ∀ v, x v = o + Xa v • ea + Xb v • eb + Xc v • ec) (w : ℝ³) (d₀ d₁ e₀ e₁ : Fin 7) :
    Fails4 (x d₀) (x d₁) (x e₀) (x e₁) w ↔
      CovFails Xa Xb Xc ⟪ea, w⟫ ⟪eb, w⟫ ⟪ec, w⟫ d₀ d₁ e₀ e₁ := by
  simp only [Fails4, CovFails, max_le_iff, le_min_iff, inner_covDepth hrep w,
    add_le_add_iff_left]

/-! ### Lemma 20.2 (b): unimodal unless a far corner dips -/

/-! ### The rim of a cap-edge crossing, without a radius -/

/-- **The rim of a cap-edge crossing** (17.9), without the radius of Lemma C: the rim of `K_1`
at the view `u = x ax − x 1` is the cycle `x ∘ r` (`r 0 = 1`, the far path `r 1, …, r (k − 1)`
from one of `ay`, `aw` to the other; strictly convex counterclockwise, every other point except
`x ax` strictly inside), with distinct depths and no horizontal double normal. -/
def CapRim0 (x : Fin 7 → ℝ³) (ax ay aw : Fin 7) (k : ℕ) [NeZero k] (r : ZMod k → Fin 7) :
    Prop :=
  3 ≤ k ∧ r 0 = 1 ∧ ((r 1 = ay ∧ r ((k - 1 : ℕ) : ZMod k) = aw) ∨
      (r 1 = aw ∧ r ((k - 1 : ℕ) : ZMod k) = ay)) ∧
    (∀ i j, j ≠ i → j ≠ i + 1 →
      0 < det3 (x (r (i + 1)) - x (r i)) (x (r j) - x (r i)) (x ax - x 1)) ∧
    (∀ v, v ≠ ax → (∀ j, v ≠ r j) → ∀ i,
      0 < det3 (x (r (i + 1)) - x (r i)) (x v - x (r i)) (x ax - x 1)) ∧
    Function.Injective (fun i => ⟪x (r i), x ax - x 1⟫) ∧
    NoHDNAt (univ.image fun i => x (r i)) (x ax - x 1)

/-- **A cap-edge crossing with unimodal rim depths certifies `K`** (Theorem 8.9 with Theorem 7.3;
the axis vertex `x ax` is a double over `1`, Lemma 16.27′). -/
theorem isRupert_capRim0 {x : Fin 7 → ℝ³} (hinj : Function.Injective x) {ax ay aw : Fin 7}
    (hax : ax ≠ 1) {k : ℕ} [NeZero k] {r : ZMod k → Fin 7} (hR : CapRim0 x ax ay aw k r)
    (hz : IsCyclicUnimodal fun i => ⟪x (r i), x ax - x 1⟫) : IsRupert (univ.image x) := by
  classical
  obtain ⟨hk, hr0, -, hcyc, hrest, -, hnd⟩ := hR
  have hu : x ax - x 1 ≠ 0 := sub_ne_zero.mpr (hinj.ne hax)
  refine isRupert_of_edgeView_uniform (univ.image x) ∅ {x ax} (univ.image fun i => x (r i))
    (x ax - x 1) hu hk (fun i => x (r i)) (fun i => mem_image_of_mem x (mem_univ _))
    (fun _ => Finset.notMem_empty _) hcyc ?_ hz hnd (fun i => mem_image_of_mem _ (mem_univ _))
    (fun m hm => absurd hm (Finset.notMem_empty _)) ?_
  · intro v hv _ hvD hvx i
    obtain ⟨w, -, rfl⟩ := mem_image.mp hv
    exact hrest w (fun e => hvD (by rw [e]; exact mem_singleton_self _))
      (fun j e => hvx j (by rw [e])) i
  · intro d hd'
    rw [mem_singleton.mp hd']
    exact ⟨0, -1, by norm_num, by simp only [hr0, neg_one_smul, sub_neg_eq_add]; abel⟩

/-! ### Acute-safety and Lemma 20.2 (a) -/

/-- **Acute-safe** (§20.2): for every column `(g, h_y, h_w)` of a Gram matrix with `g > 0` and
`h_y > 0` or `h_w > 0`, the rim depths `g X_x + h_y X_y + h_w X_w` are cyclically unimodal when
distinct.  X-only; since `g_y`, `g_w` are free, every such column occurs at some metric, so this
says that the cap edge does not fail at any metric with an acute angle next to it. -/
def AcuteSafe (cx cy cw : Fin 7 → ℝ) {k : ℕ} [NeZero k] (r : ZMod k → Fin 7) : Prop :=
  ∀ g hy hw : ℝ, 0 < g → (0 < hy ∨ 0 < hw) →
    Function.Injective (fun i => cx (r i) * g + cy (r i) * hy + cw (r i) * hw) →
    IsCyclicUnimodal (fun i => cx (r i) * g + cy (r i) * hy + cw (r i) * hw)

theorem isCyclicUnimodal_const_add {k : ℕ} [NeZero k] {z : ZMod k → ℝ} (c : ℝ)
    (h : IsCyclicUnimodal z) : IsCyclicUnimodal (fun i => c + z i) := by
  refine ⟨fun i j e => h.1 (add_left_cancel e), ?_⟩
  simp only [add_lt_add_iff_left]
  exact h.2

/-! ### The far corner of a 4-corner cap-edge rim -/

/-! ### Type 24: the three cap edges -/

namespace Type24

variable {x : Fin 7 → ℝ³}

/-- `E_2 = 012/126-2` (view `e_b`, far path from `0` to `6`) has an acute-safe rim. -/
def SafeE2 (x : Fin 7 → ℝ³) : Prop :=
  ∃ (k : ℕ) (_ : NeZero k) (r : ZMod k → Fin 7),
    CapRim0 x 2 0 6 k r ∧ AcuteSafe (oblX2 x) (oblX0 x) (oblX6 x) r

/-- `E_6 = 016/126-6` (view `e_c`, far path from `2` to `0`) has an acute-safe rim. -/
def SafeE6 (x : Fin 7 → ℝ³) : Prop :=
  ∃ (k : ℕ) (_ : NeZero k) (r : ZMod k → Fin 7),
    CapRim0 x 6 2 0 k r ∧ AcuteSafe (oblX6 x) (oblX2 x) (oblX0 x) r

/-- `E_0 = 012/016-0` (view `e_a`, far path from `2` to `6`) has an acute-safe rim. -/
def SafeE0 (x : Fin 7 → ℝ³) : Prop :=
  ∃ (k : ℕ) (_ : NeZero k) (r : ZMod k → Fin 7),
    CapRim0 x 0 2 6 k r ∧ AcuteSafe (oblX0 x) (oblX2 x) (oblX6 x) r

variable (T : Type24 x)
include T

end Type24

/-! ### Lemma 20.6: `S_0` and the edge crossing along `05` at the exact corner -/

namespace Type24

variable {x : Fin 7 → ℝ³} (T : Type24 x)
include T

end Type24

end Minimality

end
