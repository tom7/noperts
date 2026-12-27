module

public import MathlibSubset
public import Minimality.CornerEQCert

@[expose] public section

set_option autoImplicit false

/-!
# Directions in the closure of a cell cone

`cellSet Y y` is the open cone of the directions from which the points `Y` have the outline `y`.  A direction on its boundary is in the closure if one more
direction makes every vanishing determinant positive (`mem_closure_cellSet_dir`); so is one whose vanishing normals lie in the cone of two vectors
(`mem_closure_cellSet_wedge`), and `M u - w` for every large `M` (`cell_ev`).
-/

namespace Minimality.WedgeClosure

open scoped Topology Matrix
open Finset Filter Minimality Minimality.RimCell

private lemma det3_add_smul (a b u v : Fin 3 → ℝ) (ε : ℝ) :
    (Matrix.of ![a, b, u + ε • v]).det =
      (Matrix.of ![a, b, u]).det + ε * (Matrix.of ![a, b, v]).det := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Closure of a cell cone by perturbing along a direction `d` that is strictly positive on every
vanishing cell determinant of `ρ`. -/
theorem mem_closure_cellSet_dir {k : ℕ} [NeZero k] {Y : Finset (Fin 3 → ℝ)}
    {y : ZMod k → Fin 3 → ℝ} {ρ d : Fin 3 → ℝ}
    (h : ∀ i : ZMod k, ∀ v ∈ Y, v ≠ y i → v ≠ y (i + 1) →
      0 < (Matrix.of ![y (i + 1) - y i, v - y i, ρ]).det ∨
      ((Matrix.of ![y (i + 1) - y i, v - y i, ρ]).det = 0 ∧
        0 < (Matrix.of ![y (i + 1) - y i, v - y i, d]).det)) :
    (∃ q₀, q₀ ∈ cellSet Y y) ∧ ρ ∈ closure (cellSet Y y) := by
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ρ + ε • d ∈ cellSet Y y := by
    have hfin : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ i : ZMod k, ∀ v ∈ Y,
        v ≠ y i → v ≠ y (i + 1) → 0 < (Matrix.of ![y (i + 1) - y i, v - y i, ρ + ε • d]).det := by
      rw [Filter.eventually_all]; intro i
      rw [Filter.eventually_all_finset]; intro v hv
      by_cases h1 : v ≠ y i ∧ v ≠ y (i + 1)
      · rcases h i v hv h1.1 h1.2 with hp | ⟨hz, hd⟩
        · have hcont : Continuous fun ε : ℝ =>
              (Matrix.of ![y (i + 1) - y i, v - y i, ρ + ε • d]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            fun_prop
          have hlt : ∀ᶠ ε : ℝ in 𝓝 0, 0 < (Matrix.of ![y (i + 1) - y i, v - y i, ρ + ε • d]).det :=
            hcont.continuousAt.eventually (lt_mem_nhds (by simpa using hp))
          have := Filter.Eventually.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ))) hlt
          filter_upwards [this] with ε hε _ _ using hε
        · filter_upwards [self_mem_nhdsWithin] with ε hε _ _
          rw [det3_add_smul, hz, zero_add]; exact mul_pos hε hd
      · exact Filter.Eventually.of_forall fun ε a b => absurd ⟨a, b⟩ h1
    filter_upwards [hfin] with ε hε i v hv hvi hvi1 using hε i v hv hvi hvi1
  obtain ⟨ε, hq⟩ := hev.exists
  refine ⟨⟨_, hq⟩, Minimality.CornerEQ.mem_closure_cellSet hq fun i v hv h1 h2 => ?_⟩
  rcases h i v hv h1 h2 with hp | ⟨hz, _⟩
  · exact hp.le
  · exact hz.ge

/-- The cross product. -/
def cr3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]
/-- The inner product. -/
def dotp (u v : Fin 3 → ℝ) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

lemma det_eq_dot (u w d : Fin 3 → ℝ) :
    (Matrix.of ![u, w, d]).det = dotp (cr3 u w) d := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, cr3, dotp]; ring

/-- Wedge direction: `n = α a + β b` (α, β ≥ 0, α + β > 0), `0 < det[a,b,ρ]` gives
`0 < n . (b x ρ + ρ x a)`. -/
private theorem wedge_dir_pos {a b ρ n : Fin 3 → ℝ} (hab : 0 < (Matrix.of ![a, b, ρ]).det)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : 0 < α + β) (hn : n = α • a + β • b) :
    0 < dotp n (cr3 b ρ + cr3 ρ a) := by
  have key : dotp n (cr3 b ρ + cr3 ρ a) = (α + β) * (Matrix.of ![a, b, ρ]).det := by
    subst hn
    simp only [dotp, cr3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [key]; exact mul_pos hαβ hab

/-- Closure of a cell cone when every vanishing cell normal lies in the cone of `a`, `b`. -/
theorem mem_closure_cellSet_wedge {k : ℕ} [NeZero k] {Y : Finset (Fin 3 → ℝ)}
    {y : ZMod k → Fin 3 → ℝ} {ρ a b : Fin 3 → ℝ} (hab : 0 < (Matrix.of ![a, b, ρ]).det)
    (h : ∀ i : ZMod k, ∀ v ∈ Y, v ≠ y i → v ≠ y (i + 1) →
      0 < (Matrix.of ![y (i + 1) - y i, v - y i, ρ]).det ∨
      ((Matrix.of ![y (i + 1) - y i, v - y i, ρ]).det = 0 ∧
        ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 < α + β ∧
          cr3 (y (i + 1) - y i) (v - y i) = α • a + β • b)) :
    (∃ q₀, q₀ ∈ cellSet Y y) ∧ ρ ∈ closure (cellSet Y y) := by
  refine mem_closure_cellSet_dir (d := cr3 b ρ + cr3 ρ a) ?_
  intro i v hv h1 h2
  rcases h i v hv h1 h2 with hp | ⟨hz, α, β, hα, hβ, hαβ, hn⟩
  · exact Or.inl hp
  · refine Or.inr ⟨hz, ?_⟩
    rw [det_eq_dot]
    exact wedge_dir_pos hab hα hβ hαβ hn

/-- One row of a cell cone at the direction `M u - w` for large `M`, with `d` as the tilt where both `u` and `w` vanish. -/
def RowOK (a b v u w d : Fin 3 → ℝ) : Prop :=
  0 < (Matrix.of ![b - a, v - a, u]).det ∨
  ((Matrix.of ![b - a, v - a, u]).det = 0 ∧ 0 < -(Matrix.of ![b - a, v - a, w]).det) ∨
  ((Matrix.of ![b - a, v - a, u]).det = 0 ∧ (Matrix.of ![b - a, v - a, w]).det = 0 ∧
    0 < (Matrix.of ![b - a, v - a, d]).det)

private theorem det3_lin (a b u w : Fin 3 → ℝ) (M : ℝ) :
    (Matrix.of ![a, b, M • u - w]).det =
      M * (Matrix.of ![a, b, u]).det - (Matrix.of ![a, b, w]).det := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- `M u - w` lies in the closure of the cell cone for every large `M`. -/
theorem cell_ev {k : ℕ} [NeZero k] {Y : Finset (Fin 3 → ℝ)} {y : ZMod k → Fin 3 → ℝ}
    {u w d : Fin 3 → ℝ}
    (h : ∀ i : ZMod k, ∀ v ∈ Y, v ≠ y i → v ≠ y (i + 1) → RowOK (y i) (y (i + 1)) v u w d) :
    ∀ᶠ M : ℝ in atTop, (∃ q₀, q₀ ∈ cellSet Y y) ∧ (M • u - w) ∈ closure (cellSet Y y) := by
  have hev : ∀ᶠ M : ℝ in atTop, ∀ i : ZMod k, ∀ v ∈ Y, v ≠ y i → v ≠ y (i + 1) →
      0 < (Matrix.of ![y (i + 1) - y i, v - y i, M • u - w]).det ∨
      ((Matrix.of ![y (i + 1) - y i, v - y i, M • u - w]).det = 0 ∧
        0 < (Matrix.of ![y (i + 1) - y i, v - y i, d]).det) := by
    rw [Filter.eventually_all]; intro i
    rw [Filter.eventually_all_finset]; intro v hv
    by_cases h1 : v ≠ y i ∧ v ≠ y (i + 1)
    · rcases h i v hv h1.1 h1.2 with hp | ⟨h0, hn⟩ | ⟨h0, h5, hd⟩
      · filter_upwards [Filter.eventually_gt_atTop
          ((Matrix.of ![y (i + 1) - y i, v - y i, w]).det /
            (Matrix.of ![y (i + 1) - y i, v - y i, u]).det)] with M hM _ _
        left; rw [det3_lin]; have := (div_lt_iff₀ hp).mp hM; linarith
      · refine Filter.Eventually.of_forall fun M _ _ => ?_
        left; rw [det3_lin, h0]; linarith
      · refine Filter.Eventually.of_forall fun M _ _ => ?_
        right; rw [det3_lin, h0, h5]; exact ⟨by ring, hd⟩
    · exact Filter.Eventually.of_forall fun M a b => absurd ⟨a, b⟩ h1
  filter_upwards [hev] with M hM
  exact mem_closure_cellSet_dir hM

end Minimality.WedgeClosure
