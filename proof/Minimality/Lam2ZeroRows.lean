module

public import Minimality.LamZeroRows
public import Minimality.TailLam2Neg

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Minimality.Lam2ZeroRows

open scoped Matrix
open Finset Filter Minimality Minimality.CornerEQ Minimality.TailRowsE
  Minimality.TailRow2346 Minimality.T24.ResidueRows Minimality.RimCell
  Minimality.T24.Sym Minimality.TailLam2Neg Minimality.LamZeroRows

/-- Transport `Facts Y s t` along `pi24` + `sg` to `Facts (fun j => Y (pi24 j) ∘ sg) t s`. -/
lemma facts_pi24 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    Facts (fun j => Y (pi24 j) ∘ sg) t s := by
  have e : ∀ j, (Y (pi24 j) ∘ sg) = ![Y (pi24 j) 0, Y (pi24 j) 2, Y (pi24 j) 1] := by
    intro j; funext c; fin_cases c <;> simp [sg, Equiv.swap_apply_def]
  refine
    { hY0 := by funext c; fin_cases c <;> simp [pi24, sg, Equiv.swap_apply_def, H.hY0]
      hY1 := by funext c; fin_cases c <;> simp [pi24, sg, Equiv.swap_apply_def, H.hY1]
      hY2 := by funext c; fin_cases c <;> simp [pi24, sg, Equiv.swap_apply_def, H.hY6]
      hY6 := by funext c; fin_cases c <;> simp [pi24, sg, Equiv.swap_apply_def, H.hY2]
      hx3 := ?_
      hs := H.ht
      ht := H.hs
      hst := by linarith [H.hst]
      p30 := H.p30
      p31 := H.p32
      p32 := H.p31
      p40 := H.p50
      p41 := H.p52
      p42 := H.p51
      p50 := H.p40
      p51 := H.p42
      p52 := H.p41
      a1 := ?_, a2 := ?_, a6 := ?_,
      b1 := ?_, b2 := ?_, b3 := ?_, b5 := ?_,
      c1 := ?_, c3 := ?_, c4 := ?_, c6 := ?_,
      d0 := ?_, d1 := ?_, d4 := ?_, d5 := ?_,
      e0 := ?_, e1 := ?_, e2 := ?_, e5 := ?_,
      f0 := ?_, f1 := ?_, f4 := ?_, f6 := ?_ }
  · funext c
    have hx := congrFun H.hx3 (sg c)
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
      pi24] at hx ⊢
    fin_cases c <;> simp [sg, Equiv.swap_apply_def] at hx ⊢ <;> linarith
  all_goals
    simp only [Function.comp_apply, pi24, sg, Equiv.swap_apply_def, Matrix.det_fin_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]
  · convert H.a1 using 1; simp [Matrix.det_fin_three]; ring
  · convert H.a6 using 1; simp [Matrix.det_fin_three]; ring
  · convert H.a2 using 1; simp [Matrix.det_fin_three]; ring
  · convert H.c1 using 1; simp [Matrix.det_fin_three]; ring
  · convert H.c6 using 1; simp [Matrix.det_fin_three]; ring
  · convert H.c3 using 1; simp [Matrix.det_fin_three]; ring
  · convert H.c4 using 1; simp [Matrix.det_fin_three]; ring
  · convert H.b1 using 1; simp [Matrix.det_fin_three]; ring
  · convert H.b3 using 1; simp [Matrix.det_fin_three]; ring
  · convert H.b5 using 1; simp [Matrix.det_fin_three]; ring
  · convert H.b2 using 1; simp [Matrix.det_fin_three]; ring
  · convert H.d0 using 1; simp [Matrix.det_fin_three]; ring
  · convert H.d1 using 1; simp [Matrix.det_fin_three]; ring
  · convert H.d5 using 1; simp [Matrix.det_fin_three]; ring
  · convert H.d4 using 1; simp [Matrix.det_fin_three]; ring
  · convert H.f0 using 1; simp [Matrix.det_fin_three]; ring
  · convert H.f1 using 1; simp [Matrix.det_fin_three]; ring
  · convert H.f6 using 1; simp [Matrix.det_fin_three]; ring
  · convert H.f4 using 1; simp [Matrix.det_fin_three]; ring
  · convert H.e0 using 1; simp [Matrix.det_fin_three]; ring
  · convert H.e1 using 1; simp [Matrix.det_fin_three]; ring
  · convert H.e5 using 1; simp [Matrix.det_fin_three]; ring
  · convert H.e2 using 1; simp [Matrix.det_fin_three]; ring

private lemma zc4 : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide

/-- Linear equivalence `v ↦ v ∘ sg` on `Fin 3 → ℝ`. -/
private def sgEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := v ∘ sg
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := v ∘ sg
  left_inv v := by funext c; simp [sg]
  right_inv v := by funext c; simp [sg]

private lemma sgEquiv_cont : Continuous (sgEquiv : (Fin 3 → ℝ) → (Fin 3 → ℝ)) :=
  continuous_pi fun c => continuous_apply (sg c)

/-- `4`-cycle `(0, 5, 3, 6)` in `Y'`'s frame. -/
private def y0536 (Y : Fin 7 → Fin 3 → ℝ) : ZMod 4 → Fin 3 → ℝ := ![Y 0, Y 5, Y 3, Y 6]

/-- Mirrored 4-cycle `(0, 2, 3, 4)` in `x`'s own frame. -/
def y0234 (Y : Fin 7 → Fin 3 → ℝ) : ZMod 4 → Fin 3 → ℝ := ![Y 0, Y 2, Y 3, Y 4]

/-- Mirrored ray `rho2 := ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]` in `x`'s own frame. -/
def rho2 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]

private lemma cellSet_pi24_sg {Y : Fin 7 → Fin 3 → ℝ} (q : Fin 3 → ℝ)
    (hq : q ∈ cellSet (Finset.univ.image (fun j => Y (pi24 j) ∘ sg))
      (y0536 (fun j => Y (pi24 j) ∘ sg))) :
    sgEquiv q ∈ cellSet (Finset.univ.image Y) (y0234 Y) := by
  intro i v hv hvi hvi1
  rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
  let w' := pi24 w
  have hw : Y w = Y (pi24 w') := by fin_cases w <;> rfl
  have hw_mem : (Y (pi24 w') ∘ sg) ∈ Finset.univ.image (fun j => Y (pi24 j) ∘ sg) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ w')
  have hpi : ∀ a b : Fin 3 → ℝ,
      (Matrix.of ![a, b, sgEquiv q]).det = -(Matrix.of ![a ∘ sg, b ∘ sg, q]).det := by
    intro a b
    simp [sgEquiv, Matrix.det_fin_three, sg, Equiv.swap_apply_def]
    ring
  have det_edge : ∀ a b : Fin 3 → ℝ,
      (Matrix.of ![b - a, Y w - a, sgEquiv q]).det =
        (Matrix.of ![a ∘ sg - b ∘ sg, Y (pi24 w') ∘ sg - b ∘ sg, q]).det := by
    intro a b
    rw [hpi]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Function.comp_apply, hw]
    ring
  rcases zc4 i with rfl | rfl | rfl | rfl
  · have e0 : y0234 Y 0 = Y 0 := rfl
    have e1 : y0234 Y (0 + 1) = Y 2 := rfl
    have f0 : y0536 (fun j => Y (pi24 j) ∘ sg) 3 = Y 2 ∘ sg := rfl
    have f1 : y0536 (fun j => Y (pi24 j) ∘ sg) (3 + 1) = Y 0 ∘ sg := rfl
    have hq3 := hq 3 (Y (pi24 w') ∘ sg) hw_mem
      (by intro h; apply hvi1; rw [e1]; funext c; have hc := congrFun h (sg c); rw [f0] at hc; simpa [hw, sg] using hc)
      (by intro h; apply hvi; rw [e0]; funext c; have hc := congrFun h (sg c); rw [f1] at hc; simpa [hw, sg] using hc)
    rw [e0, e1, det_edge]; rw [f0, f1] at hq3; exact hq3
  · have e0 : y0234 Y 1 = Y 2 := rfl
    have e1 : y0234 Y (1 + 1) = Y 3 := rfl
    have f0 : y0536 (fun j => Y (pi24 j) ∘ sg) 2 = Y 3 ∘ sg := rfl
    have f1 : y0536 (fun j => Y (pi24 j) ∘ sg) (2 + 1) = Y 2 ∘ sg := rfl
    have hq2 := hq 2 (Y (pi24 w') ∘ sg) hw_mem
      (by intro h; apply hvi1; rw [e1]; funext c; have hc := congrFun h (sg c); rw [f0] at hc; simpa [hw, sg] using hc)
      (by intro h; apply hvi; rw [e0]; funext c; have hc := congrFun h (sg c); rw [f1] at hc; simpa [hw, sg] using hc)
    rw [e0, e1, det_edge]; rw [f0, f1] at hq2; exact hq2
  · have e0 : y0234 Y 2 = Y 3 := rfl
    have e1 : y0234 Y (2 + 1) = Y 4 := rfl
    have f0 : y0536 (fun j => Y (pi24 j) ∘ sg) 1 = Y 4 ∘ sg := rfl
    have f1 : y0536 (fun j => Y (pi24 j) ∘ sg) (1 + 1) = Y 3 ∘ sg := rfl
    have hq1 := hq 1 (Y (pi24 w') ∘ sg) hw_mem
      (by intro h; apply hvi1; rw [e1]; funext c; have hc := congrFun h (sg c); rw [f0] at hc; simpa [hw, sg] using hc)
      (by intro h; apply hvi; rw [e0]; funext c; have hc := congrFun h (sg c); rw [f1] at hc; simpa [hw, sg] using hc)
    rw [e0, e1, det_edge]; rw [f0, f1] at hq1; exact hq1
  · have e0 : y0234 Y 3 = Y 4 := rfl
    have e1 : y0234 Y (3 + 1) = Y 0 := rfl
    have f0 : y0536 (fun j => Y (pi24 j) ∘ sg) 0 = Y 0 ∘ sg := rfl
    have f1 : y0536 (fun j => Y (pi24 j) ∘ sg) (0 + 1) = Y 4 ∘ sg := rfl
    have hq0 := hq 0 (Y (pi24 w') ∘ sg) hw_mem
      (by intro h; apply hvi1; rw [e1]; funext c; have hc := congrFun h (sg c); rw [f0] at hc; simpa [hw, sg] using hc)
      (by intro h; apply hvi; rw [e0]; funext c; have hc := congrFun h (sg c); rw [f1] at hc; simpa [hw, sg] using hc)
    rw [e0, e1, det_edge]; rw [f0, f1] at hq0; exact hq0

private lemma convSet_pi24_sg {Y : Fin 7 → Fin 3 → ℝ} (q : Fin 3 → ℝ)
    (hq : q ∈ convSet (y0536 (fun j => Y (pi24 j) ∘ sg))) :
    sgEquiv q ∈ convSet (y0234 Y) := by
  intro i
  have det_eq : ∀ a b c : Fin 3 → ℝ,
      (Matrix.of ![b - a, c - a, sgEquiv q]).det =
        (Matrix.of ![b ∘ sg - c ∘ sg, a ∘ sg - c ∘ sg, q]).det := by
    intro a b c
    simp [sgEquiv, Matrix.det_fin_three, sg, Equiv.swap_apply_def]
    ring
  rcases zc4 i with rfl | rfl | rfl | rfl
  · have hq2 := hq 2
    have e0 : y0234 Y 0 = Y 0 := rfl
    have e1 : y0234 Y (0 + 1) = Y 2 := rfl
    have e2 : y0234 Y (0 + 2) = Y 3 := rfl
    have f0 : y0536 (fun j => Y (pi24 j) ∘ sg) 2 = Y 3 ∘ sg := rfl
    have f1 : y0536 (fun j => Y (pi24 j) ∘ sg) (2 + 1) = Y 2 ∘ sg := rfl
    have f2 : y0536 (fun j => Y (pi24 j) ∘ sg) (2 + 2) = Y 0 ∘ sg := rfl
    dsimp [omega] at hq2 ⊢; rw [e0, e1, e2, det_eq]; rw [f0, f1, f2] at hq2; exact hq2
  · have hq1 := hq 1
    have e0 : y0234 Y 1 = Y 2 := rfl
    have e1 : y0234 Y (1 + 1) = Y 3 := rfl
    have e2 : y0234 Y (1 + 2) = Y 4 := rfl
    have f0 : y0536 (fun j => Y (pi24 j) ∘ sg) 1 = Y 4 ∘ sg := rfl
    have f1 : y0536 (fun j => Y (pi24 j) ∘ sg) (1 + 1) = Y 3 ∘ sg := rfl
    have f2 : y0536 (fun j => Y (pi24 j) ∘ sg) (1 + 2) = Y 2 ∘ sg := rfl
    dsimp [omega] at hq1 ⊢; rw [e0, e1, e2, det_eq]; rw [f0, f1, f2] at hq1; exact hq1
  · have hq0 := hq 0
    have e0 : y0234 Y 2 = Y 3 := rfl
    have e1 : y0234 Y (2 + 1) = Y 4 := rfl
    have e2 : y0234 Y (2 + 2) = Y 0 := rfl
    have f0 : y0536 (fun j => Y (pi24 j) ∘ sg) 0 = Y 0 ∘ sg := rfl
    have f1 : y0536 (fun j => Y (pi24 j) ∘ sg) (0 + 1) = Y 4 ∘ sg := rfl
    have f2 : y0536 (fun j => Y (pi24 j) ∘ sg) (0 + 2) = Y 3 ∘ sg := rfl
    dsimp [omega] at hq0 ⊢; rw [e0, e1, e2, det_eq]; rw [f0, f1, f2] at hq0; exact hq0
  · have hq3 := hq 3
    have e0 : y0234 Y 3 = Y 4 := rfl
    have e1 : y0234 Y (3 + 1) = Y 0 := rfl
    have e2 : y0234 Y (3 + 2) = Y 2 := rfl
    have f0 : y0536 (fun j => Y (pi24 j) ∘ sg) 3 = Y 2 ∘ sg := rfl
    have f1 : y0536 (fun j => Y (pi24 j) ∘ sg) (3 + 1) = Y 0 ∘ sg := rfl
    have f2 : y0536 (fun j => Y (pi24 j) ∘ sg) (3 + 2) = Y 4 ∘ sg := rfl
    dsimp [omega] at hq3 ⊢; rw [e0, e1, e2, det_eq]; rw [f0, f1, f2] at hq3; exact hq3

private lemma lam2_ge_core {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hw : 0 < Y 3 1 + Y 3 2 - 1) (hr1 : 1 < Y 3 2)
    (hXi2 : 0 < (Matrix.of ![Y 6 - Y 0, Y 4 - Y 0, rho2 Y]).det)
    (hLam2 : 0 ≤ (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, rho2 Y]).det)
    (hOm12 : 0 < (Matrix.of ![Y 1 - Y 4, Y 3 - Y 4, rho2 Y]).det) :
    Function.Injective (y0234 Y) ∧ (∀ i : ZMod 4, y0234 Y i ∈ Finset.univ.image Y) ∧
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y0234 Y)) ∧
    rho2 Y ∈ closure (cellSet (Finset.univ.image Y) (y0234 Y)) ∧
    (Y 0 - Y 2) ∈ closure (convSet (y0234 Y)) ∧
    (Y 0 - Y 4) ∈ closure (convSet (y0234 Y)) ∧
    (Y 3 - Y 2) ∈ closure (convSet (y0234 Y)) := by
  let Y' : Fin 7 → Fin 3 → ℝ := fun j => Y (pi24 j) ∘ sg
  have H' := facts_pi24 H
  have hw' : 0 < Y' 3 1 + Y' 3 2 - 1 := by
    simpa [Y', pi24, sg, Equiv.swap_apply_def, add_comm] using hw
  have hq1' : 1 < Y' 3 1 := by simpa [Y', pi24, sg, Equiv.swap_apply_def] using hr1
  have hXi' : 0 < (Matrix.of ![Y' 5 - Y' 0, Y' 2 - Y' 0, ![Y' 3 0, 0, Y' 3 1 + Y' 3 2 - 1]]).det := by
    convert hXi2 using 1
    simp [Y', rho2, pi24, sg, Equiv.swap_apply_def, Matrix.det_fin_three]; ring
  have hLam' : 0 ≤ (Matrix.of ![Y' 5 - Y' 0, Y' 4 - Y' 0, ![Y' 3 0, 0, Y' 3 1 + Y' 3 2 - 1]]).det := by
    convert hLam2 using 1
    simp [Y', rho2, pi24, sg, Equiv.swap_apply_def, Matrix.det_fin_three]; ring
  have hOm1' : 0 < (Matrix.of ![Y' 3 - Y' 5, Y' 1 - Y' 5, ![Y' 3 0, 0, Y' 3 1 + Y' 3 2 - 1]]).det := by
    convert hOm12 using 1
    simp [Y', rho2, pi24, sg, Equiv.swap_apply_def, Matrix.det_fin_three]; ring
  obtain ⟨hy'_inj, hy'_mem, ⟨q₀', hq₀'⟩, hρ'⟩ :=
    rho1_mem_closure_cellSet_ge H' hw' hq1' hXi' hLam' hOm1'
  have hy_inj : Function.Injective (y0234 Y) := by
    have hne := ne_all H
    intro i j hij
    rcases zc4 i with rfl | rfl | rfl | rfl <;> rcases zc4 j with rfl | rfl | rfl | rfl <;>
      first | rfl | (dsimp [y0234] at hij; exact absurd hij (hne _ _ (by decide)))
  have hy_mem : ∀ i : ZMod 4, y0234 Y i ∈ Finset.univ.image Y := by
    intro i
    rcases zc4 i with rfl | rfl | rfl | rfl <;> exact Finset.mem_image_of_mem Y (Finset.mem_univ _)
  have hσ02' := Minimality.PStarPivot.sigma06_mem_closure_convSet H' rfl rfl rfl rfl hy'_inj hy'_mem hq₀'
  have hσ32' := Minimality.PStarPivot36.sigma36_mem_closure_convSet H' rfl rfl rfl rfl hy'_inj hy'_mem hq₀'
  have tr_conv : ∀ v' v : Fin 3 → ℝ, sgEquiv v' = v →
      v' ∈ closure (convSet (y0536 Y')) →
      v ∈ closure (convSet (y0234 Y)) := by
    intro v' v hv hmem
    rw [← hv]
    have h1 := image_closure_subset_closure_image sgEquiv_cont
      (Set.mem_image_of_mem (sgEquiv : (Fin 3 → ℝ) → (Fin 3 → ℝ)) hmem)
    exact closure_mono (by rintro _ ⟨q, hq, rfl⟩; exact convSet_pi24_sg q hq) h1
  have hρ_mem : rho2 Y ∈ closure (cellSet (Finset.univ.image Y) (y0234 Y)) := by
    have heq : sgEquiv ![Y' 3 0, 0, Y' 3 1 + Y' 3 2 - 1] = rho2 Y := by
      funext c; fin_cases c <;> simp [sgEquiv, Y', rho2, pi24, sg, Equiv.swap_apply_def] <;> ring
    rw [← heq]
    have h1 := image_closure_subset_closure_image sgEquiv_cont
      (Set.mem_image_of_mem (sgEquiv : (Fin 3 → ℝ) → (Fin 3 → ℝ)) hρ')
    exact closure_mono (by rintro _ ⟨q, hq, rfl⟩; exact cellSet_pi24_sg q hq) h1
  have hq₀ : sgEquiv q₀' ∈ cellSet (Finset.univ.image Y) (y0234 Y) := cellSet_pi24_sg q₀' hq₀'
  have hσ04 : (Y 0 - Y 4) ∈ closure (convSet (y0234 Y)) := by
    have h3 : ∀ k : Fin 3, Y 3 k = Y 0 k + s * (Y 4 k - Y 0 k) + t * (Y 5 k - Y 0 k) := by
      intro k
      have hk := congrFun H.hx3 k
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
      linarith
    have h30 := h3 0; have h31 := h3 1; have h32 := h3 2
    refine Minimality.CornerEQ.mem_closure_convSet
      (cellSet_subset_convSet (by norm_num) hy_inj hy_mem hq₀) fun i => ?_
    rcases zc4 i with rfl | rfl | rfl | rfl
    · have e0 : y0234 Y (0 + 1) = Y 2 := rfl
      have e1 : y0234 Y (0 + 2) = Y 3 := rfl
      have e2 : y0234 Y 0 = Y 0 := rfl
      have heq : (Matrix.of ![Y 2 - Y 0, Y 3 - Y 0, Y 0 - Y 4]).det =
          -t * (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 4 - Y 0]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h30, h31, h32]
        ring
      dsimp [omega]; rw [e0, e1, e2, heq]
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr H.ht.le) H.c4.le
    · have e0 : y0234 Y (1 + 1) = Y 3 := rfl
      have e1 : y0234 Y (1 + 2) = Y 4 := rfl
      have e2 : y0234 Y 1 = Y 2 := rfl
      have heq : (Matrix.of ![Y 3 - Y 2, Y 4 - Y 2, Y 0 - Y 4]).det =
          -t * (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 4 - Y 0]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h30, h31, h32]
        ring
      dsimp [omega]; rw [e0, e1, e2, heq]
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr H.ht.le) H.c4.le
    · have e0 : y0234 Y (2 + 1) = Y 4 := rfl
      have e1 : y0234 Y (2 + 2) = Y 0 := rfl
      have e2 : y0234 Y 2 = Y 3 := rfl
      have heq : (Matrix.of ![Y 4 - Y 3, Y 0 - Y 3, Y 0 - Y 4]).det = 0 := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      dsimp [omega]; rw [e0, e1, e2, heq]
    · have e0 : y0234 Y (3 + 1) = Y 0 := rfl
      have e1 : y0234 Y (3 + 2) = Y 2 := rfl
      have e2 : y0234 Y 3 = Y 4 := rfl
      have heq : (Matrix.of ![Y 0 - Y 4, Y 2 - Y 4, Y 0 - Y 4]).det = 0 := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring
      dsimp [omega]; rw [e0, e1, e2, heq]
  refine ⟨hy_inj, hy_mem, ⟨sgEquiv q₀', hq₀⟩, hρ_mem, ?_, hσ04, ?_⟩
  · exact tr_conv (Y' 0 - Y' 6) (Y 0 - Y 2)
      (by funext c; fin_cases c <;> simp [sgEquiv, Y', pi24, sg, Equiv.swap_apply_def]) hσ02'
  · exact tr_conv (Y' 3 - Y' 6) (Y 3 - Y 2)
      (by funext c; fin_cases c <;> simp [sgEquiv, Y', pi24, sg, Equiv.swap_apply_def]) hσ32'

/-- `rho2` cell-cone closure on `y0234 Y = ![Y 0, Y 2, Y 3, Y 4]` at `Lam_2 ≥ 0`. -/
lemma rho2_mem_closure_cellSet_ge {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hw : 0 < Y 3 1 + Y 3 2 - 1) (hr1 : 1 < Y 3 2)
    (hXi2 : 0 < (Matrix.of ![Y 6 - Y 0, Y 4 - Y 0, rho2 Y]).det)
    (hLam2 : 0 ≤ (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, rho2 Y]).det)
    (hOm12 : 0 < (Matrix.of ![Y 1 - Y 4, Y 3 - Y 4, rho2 Y]).det) :
    Function.Injective (y0234 Y) ∧ (∀ i : ZMod 4, y0234 Y i ∈ Finset.univ.image Y) ∧
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y0234 Y)) ∧
    rho2 Y ∈ closure (cellSet (Finset.univ.image Y) (y0234 Y)) := by
  obtain ⟨h1, h2, h3, h4, _⟩ := lam2_ge_core H hw hr1 hXi2 hLam2 hOm12
  exact ⟨h1, h2, h3, h4⟩

/-- Mirrored `pstar_ge` at `Lam_2 ≥ 0`: `ρ = rho2 Y`, `σ = Y 0 - Y 2`, cycle `(0, 2, 3, 4)`. -/
theorem pstar_lam2_ge_of_not_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hw : 0 < Y 3 1 + Y 3 2 - 1) (hr1 : 1 < Y 3 2)
    (hXi2 : 0 < (Matrix.of ![Y 6 - Y 0, Y 4 - Y 0, rho2 Y]).det)
    (hLam2 : 0 ≤ (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, rho2 Y]).det)
    (hOm12 : 0 < (Matrix.of ![Y 1 - Y 4, Y 3 - Y 4, rho2 Y]).det)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 0 - Y 2)) ⬝ᵥ rho2 Y := by
  obtain ⟨hy_inj, hy_mem, _, hρ, hσ, _, _⟩ := lam2_ge_core H hw hr1 hXi2 hLam2 hOm12
  by_contra hlt; push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 4) E hE (y0234 Y)
    hy_inj (Finset.univ.image Y) hy_mem hρ hσ hlt)

/-- Mirrored `r2_ge` at `Lam_2 ≥ 0`: `ρ = rho2 Y`, `σ = Y 0 - Y 4`, cycle `(0, 2, 3, 4)`. -/
theorem r2_lam2_ge_of_not_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hw : 0 < Y 3 1 + Y 3 2 - 1) (hr1 : 1 < Y 3 2)
    (hXi2 : 0 < (Matrix.of ![Y 6 - Y 0, Y 4 - Y 0, rho2 Y]).det)
    (hLam2 : 0 ≤ (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, rho2 Y]).det)
    (hOm12 : 0 < (Matrix.of ![Y 1 - Y 4, Y 3 - Y 4, rho2 Y]).det)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 0 - Y 4)) ⬝ᵥ rho2 Y := by
  obtain ⟨hy_inj, hy_mem, _, hρ, _, hσ, _⟩ := lam2_ge_core H hw hr1 hXi2 hLam2 hOm12
  by_contra hlt; push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 4) E hE (y0234 Y)
    hy_inj (Finset.univ.image Y) hy_mem hρ hσ hlt)

/-- Mirrored `pstar36_ge` at `Lam_2 ≥ 0`: `ρ = rho2 Y`, `σ = Y 3 - Y 2`, cycle `(0, 2, 3, 4)`. -/
theorem pstar32_lam2_ge_of_not_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hw : 0 < Y 3 1 + Y 3 2 - 1) (hr1 : 1 < Y 3 2)
    (hXi2 : 0 < (Matrix.of ![Y 6 - Y 0, Y 4 - Y 0, rho2 Y]).det)
    (hLam2 : 0 ≤ (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, rho2 Y]).det)
    (hOm12 : 0 < (Matrix.of ![Y 1 - Y 4, Y 3 - Y 4, rho2 Y]).det)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 3 - Y 2)) ⬝ᵥ rho2 Y := by
  obtain ⟨hy_inj, hy_mem, _, hρ, _, _, hσ⟩ := lam2_ge_core H hw hr1 hXi2 hLam2 hOm12
  by_contra hlt; push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 4) E hE (y0234 Y)
    hy_inj (Finset.univ.image Y) hy_mem hρ hσ hlt)

/-! ## Exact witness on `Lam_2 = 0` (`HT176`'s `Y_lam2_0`) -/

noncomputable def Y_lam2_0 : Fin 7 → Fin 3 → ℝ := fun j => YH176 (pi24 j) ∘ sg

lemma facts_lam2_0 : Facts Y_lam2_0 tH176 sH176 := facts_pi24 facts_H176

lemma hyps_lam2_0 :
    0 < Y_lam2_0 3 1 + Y_lam2_0 3 2 - 1 ∧ 1 < Y_lam2_0 3 2 ∧
    0 < (Matrix.of ![Y_lam2_0 6 - Y_lam2_0 0, Y_lam2_0 4 - Y_lam2_0 0, rho2 Y_lam2_0]).det ∧
    (Matrix.of ![Y_lam2_0 5 - Y_lam2_0 0, Y_lam2_0 4 - Y_lam2_0 0, rho2 Y_lam2_0]).det = 0 ∧
    0 < (Matrix.of ![Y_lam2_0 1 - Y_lam2_0 4, Y_lam2_0 3 - Y_lam2_0 4, rho2 Y_lam2_0]).det := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [Y_lam2_0, YH176, rho2, pi24, sg, Equiv.swap_apply_def, Matrix.det_fin_three] <;> norm_num

example : Function.Injective (y0234 Y_lam2_0) ∧
    (∀ i : ZMod 4, y0234 Y_lam2_0 i ∈ Finset.univ.image Y_lam2_0) ∧
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y_lam2_0) (y0234 Y_lam2_0)) ∧
    rho2 Y_lam2_0 ∈ closure (cellSet (Finset.univ.image Y_lam2_0) (y0234 Y_lam2_0)) := by
  obtain ⟨a, b, c, d, e⟩ := hyps_lam2_0
  exact rho2_mem_closure_cellSet_ge facts_lam2_0 a b c d.ge e

end Minimality.Lam2ZeroRows
