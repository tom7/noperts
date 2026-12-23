module

public import Duopyramid.DuopyramidSparse

/-! A finite sufficient condition for each fixed outer view. -/

@[expose] public section
namespace TriangularDuopyramid.Nuclear

open scoped RealInnerProductSpace Matrix
open Sparse
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Rot" => Matrix (Fin 4) (Fin 4) ℝ
abbrev Rows := Fin 6 × Fin 6 → ℝ
abbrev Columns := Fin 3 → Scores

noncomputable def applyRows (y : Scores) : Rows →ₗ[ℝ] Scores where
  toFun w i := ∑ j, w (i,j) * y j
  map_add' := by intro a b; ext i; simp [add_mul, Finset.sum_add_distrib]
  map_smul' := by intro a b; ext i; simp [Finset.mul_sum, mul_assoc]

noncomputable def difference : Scores →ₗ[ℝ] ℝ where
  toFun x := x 0+x 1+x 2-(x 3+x 4+x 5)
  map_add' := by intro a b; simp; ring
  map_smul' := by intro a b; simp; ring

noncomputable def constraints (Y : Columns) : Rows →ₗ[ℝ] Scores × (Fin 3 → ℝ) :=
  (applyRows (fun _ => 1)).prod
    (LinearMap.pi fun k => difference.comp (applyRows (Y k)))

noncomputable def pairing (Y U : Columns) (d : Fin 3 → ℝ) : Rows →ₗ[ℝ] ℝ where
  toFun w := ∑ k, d k * ∑ i, U k i * applyRows (Y k) w i
  map_add' := by intro a b; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro a b
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

def Probe (U : Columns) : Prop :=
  (∀ k, Balanced (U k)) ∧
  ∀ k l, ∑ i, U k i * U l i = if k = l then 6 else 0

/-- For orthonormal screen axes and nonnegative weights, the maximum
over probes is the weighted nuclear norm times √6. -/
def Certificate (Y : Columns) (d : Fin 3 → ℝ) : Prop :=
  ∀ w : Rows, (∀ i, 0 ≤ w i) → constraints Y w = (1,0) →
    (support w).card ≤ 9 → Function.Injective (restricted (constraints Y) (support w)) →
    ∀ U, Probe U → pairing Y U d w ≤ 6 * ∑ k, d k

theorem extend {Y : Columns} {d : Fin 3 → ℝ} (cert : Certificate Y d)
    (w : Rows) (hw : ∀ i, 0 ≤ w i) (he : constraints Y w = (1,0))
    (U : Columns) (hu : Probe U) : pairing Y U d w ≤ 6 * ∑ k, d k := by
  have mass (v : Rows) (hv : constraints Y v = 0) : ∑ i, v i = 0 := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_eq_zero
    intro i _
    simpa [constraints,applyRows] using congrFun (congrArg Prod.fst hv) i
  obtain ⟨v,hv,eq,le,card,ind⟩ := thin (constraints Y) (pairing Y U d) mass w hw
  exact le.trans (cert v hv (eq.trans he) (by simpa [Module.finrank_prod] using card) ind U hu)

theorem bound {R : Rot} (hr : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (x : Fin 3 → E3) (ortho : ∀ k l, ⟪x k,x l⟫ = if k = l then 1 else 0)
    (d : Fin 3 → ℝ) (pos : 0 < ∑ k, d k)
    (cert : Certificate (fun k => scoresOf R (x k)) d)
    {s : ℝ} {t : E3} {p : Fin 6 → E3} (hc : Configuration R s t p) : s ≤ 1 := by
  by_contra! hs
  have sp : 0 < s := by linarith
  obtain ⟨P,st,expands,bal⟩ := matrix_of_configuration hr hc
  let w : Rows := fun ij => P ij.1 ij.2
  let Y : Columns := fun k => scoresOf R (x k)
  let X (a : E3) := shift (P *ᵥ scoresOf R a) ⟪a,t⟫
  let U : Columns := fun k i => X (x k) i / s
  have en (a : E3) : energy (X a) = s^2*(6*⟪a,a⟫) := by
    obtain ⟨_,b,hb,e⟩ := expands _ ⟨a,rfl⟩
    have eq : b = ⟪a,t⟫ := by
      have j := (bal a).1
      have i := hb.1
      unfold shift at i j
      linarith only [i,j]
    rw [eq] at e
    exact e.trans (by rw [show energy (scoresOf R a) = 6*⟪a,a⟫ from shadow_frame R hr a])
  have he : constraints Y w = (1,0) := by
    apply Prod.ext
    · funext i
      simpa [constraints,applyRows,w] using st.2 i
    · funext k
      change difference (P *ᵥ scoresOf R (x k)) = 0
      obtain ⟨a,b⟩ := bal (x k)
      unfold shift at a b
      simp only [difference,LinearMap.coe_mk,AddHom.coe_mk]
      linarith only [a,b]
  have hp : Probe U := by
    constructor
    · intro k
      obtain ⟨a,b⟩ := bal (x k)
      unfold U X Balanced
      rw [← add_div,← add_div,← add_div,← add_div,a,b]
      simp
    intro k l
    have add (a b : E3) (i) : X (a+b) i = X a i + X b i := by
      simp [X,shift,Matrix.mulVec_add,inner_add_left]; ring
    have h := en (x k+x l)
    simp only [energy,add,add_sq,Finset.sum_add_distrib, mul_assoc,← Finset.mul_sum,
      inner_add_left,inner_add_right,ortho] at h
    have e : ∑ i, X (x k) i * X (x l) i = s^2 * (if k=l then 6 else 0) := by
      have a := en (x k)
      have b := en (x l)
      simp only [energy,ortho,ite_true] at a b
      by_cases eq : k=l
      · subst l; simpa [sq] using a
      · simp [eq,Ne.symm eq] at h ⊢
        linarith only [h,a,b]
    simp only [U,div_mul_div_comm,← Finset.sum_div,e,← sq]
    field_simp
  have le := extend cert w (fun i => st.1 _ _) he U hp
  have row (k : Fin 3) : ∑ i, U k i * applyRows (Y k) w i = 6*s := by
    have eq (i) : applyRows (Y k) w i = s * U k i + ⟪x k,t⟫ := by
      change (P *ᵥ scoresOf R (x k)) i = s * (((P *ᵥ scoresOf R (x k)) i - ⟪x k,t⟫)/s) + _
      rw [mul_div_cancel₀ _ sp.ne']; ring
    have sum : ∑ i, U k i = 0 := by rw [Fin.sum_univ_six,(hp.1 k).1,zero_add,(hp.1 k).2]
    simp only [eq,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,sum,zero_mul,add_zero,
      mul_left_comm (U k _) s,← Finset.mul_sum,hp.2,ite_true]
    ring
  change (∑ k, d k * ∑ i, U k i * applyRows (Y k) w i) ≤ _ at le
  simp only [row,← Finset.sum_mul] at le
  linarith only [le,mul_pos pos (sub_pos.mpr hs)]

end TriangularDuopyramid.Nuclear
