module

public import Minimality.TailLamNeg
public import Minimality.Sym24Transport

@[expose] public section

set_option linter.unusedSimpArgs false

namespace Minimality.TailLam2Neg

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.Z0 Minimality.T24.Sym
  Minimality.TailFlipFacet Minimality.Frame Minimality.TailLamNeg Minimality.RimCell

private theorem nb_sig : ∀ t s : Fin 9, s ∈ nb t ↔ sig24 s ∈ nb (sig24 t) := by decide

private theorem facetCellF_sym {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (h : FacetCellF (sym24 F)) :
    FacetCellF F := by
  obtain ⟨t, u, hu, hn⟩ := h
  refine ⟨sig24 t, u, by simpa using hu, fun s hs => ?_⟩
  have := hn (sig24 s) (by have := (nb_sig (sig24 t) s).1 hs; simpa using this)
  simpa using this

/-- the permutation of frame coordinates `(1 2)` -/
def sg : Equiv.Perm (Fin 3) := Equiv.swap 1 2

theorem frameY_pi24 {x : Fin 7 → ℝ³} (hdet : (frameE x 1 0 2 6).det ≠ 0) (i : Fin 7) :
    frameY (x ∘ pi24) 1 0 2 6 i = frameY x 1 0 2 6 (pi24 i) ∘ sg := by
  have hE : frameE (x ∘ pi24) 1 0 2 6 = (frameE x 1 0 2 6).submatrix id sg := by
    ext a c
    fin_cases a <;> fin_cases c <;>
      simp [frameE, sg, pi24, Equiv.swap_apply_def, Function.comp]
  have hdet' : (frameE (x ∘ pi24) 1 0 2 6).det ≠ 0 := by
    rw [hE, Matrix.det_permute']
    simpa [sg] using hdet
  have hu : IsUnit (frameE (x ∘ pi24) 1 0 2 6).det := isUnit_iff_ne_zero.2 hdet'
  have hw : WithLp.ofLp ((x ∘ pi24) i - (x ∘ pi24) 1) = WithLp.ofLp (x (pi24 i) - x 1) := by
    simp [pi24]
  have hY : frameE (x ∘ pi24) 1 0 2 6 *ᵥ (frameY x 1 0 2 6 (pi24 i) ∘ sg)
      = WithLp.ofLp (x (pi24 i) - x 1) := by
    rw [hE]
    have h := Matrix.submatrix_mulVec_equiv (frameE x 1 0 2 6)
      (frameY x 1 0 2 6 (pi24 i) ∘ sg) id sg
    have hs : (frameY x 1 0 2 6 (pi24 i) ∘ sg) ∘ (sg : Equiv.Perm (Fin 3)).symm
        = frameY x 1 0 2 6 (pi24 i) := by
      funext c; simp [sg]
    rw [h, hs, Function.comp_id]
    have hu0 : IsUnit (frameE x 1 0 2 6).det := isUnit_iff_ne_zero.2 hdet
    unfold frameY
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu0, Matrix.one_mulVec]
  show (frameE (x ∘ pi24) 1 0 2 6)⁻¹ *ᵥ WithLp.ofLp ((x ∘ pi24) i - (x ∘ pi24) 1) = _
  rw [hw]
  have h2 : (frameE (x ∘ pi24) 1 0 2 6)⁻¹ *ᵥ (frameE (x ∘ pi24) 1 0 2 6 *ᵥ
      (frameY x 1 0 2 6 (pi24 i) ∘ sg)) = frameY x 1 0 2 6 (pi24 i) ∘ sg := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  rw [hY] at h2
  exact h2

private theorem aD_pi24 (Y : Fin 7 → Fin 3 → ℝ) (i : Fin 7) :
    aD (fun j => Y (pi24 j) ∘ sg) i = aD Y (pi24 i) := by
  have e : ∀ j, (Y (pi24 j) ∘ sg) = ![Y (pi24 j) 0, Y (pi24 j) 2, Y (pi24 j) 1] := by
    intro j; funext c; fin_cases c <;> simp [sg, Equiv.swap_apply_def]
  simp only [aD, e]
  have h4 : pi24 4 = 5 := rfl
  have h5 : pi24 5 = 4 := rfl
  have h0 : pi24 0 = 0 := rfl
  rw [h4, h5, h0]
  fin_cases i <;>
    simp [Matrix.det_fin_three, pi24] <;> ring

/-- explicit form: `Lam_2 = (1 - r) a2 + r a6`, with `r = Y 3 2` in the frame of `x`. -/
private theorem lamD_pi24 {x : Fin 7 → ℝ³} (hdet : (frameE x 1 0 2 6).det ≠ 0) :
    LamD (frameY (x ∘ pi24) 1 0 2 6)
      = (1 - frameY x 1 0 2 6 3 2) * aD (frameY x 1 0 2 6) 2
        + frameY x 1 0 2 6 3 2 * aD (frameY x 1 0 2 6) 6 := by
  have hf : frameY (x ∘ pi24) 1 0 2 6 = fun j => frameY x 1 0 2 6 (pi24 j) ∘ sg :=
    funext (frameY_pi24 hdet)
  rw [LamD, hf, aD_pi24, aD_pi24]
  have h3 : (fun j => frameY x 1 0 2 6 (pi24 j) ∘ sg) 3 1 = frameY x 1 0 2 6 3 2 := by
    simp [pi24, sg, Equiv.swap_apply_def]
  rw [h3]
  have : pi24 2 = 6 := rfl
  have h6 : pi24 6 = 2 := rfl
  rw [this, h6]; ring

private theorem tail_lam2_neg_rupert_frame {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hLam2 : LamD (frameY (x ∘ pi24) 1 0 2 6) < 0)
    (hno : ¬ FacetCellF F)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det) :
    IsLocallyRupert ((Finset.univ.image (frameY (x ∘ pi24) 1 0 2 6)).image (emb E)) :=
  tail_lam_neg_rupert (sym24 F) (s := t) (t := s) ht hs
    (by simpa [pi24, add_comm] using hx3) hLam2 (fun h => hno (facetCellF_sym F h)) E hE

theorem tail_lam2_neg_rupert {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hdet : (frameE x 1 0 2 6).det ≠ 0)
    (hLam2 : (1 - frameY x 1 0 2 6 3 2) * aD (frameY x 1 0 2 6) 2
        + frameY x 1 0 2 6 3 2 * aD (frameY x 1 0 2 6) 6 < 0)
    (hno : ¬ FacetCellF F) :
    IsLocallyRupert (univ.image x) := by
  apply isLocallyRupert_of_comp_pi24
  have hdet' : (frameE (x ∘ pi24) 1 0 2 6).det ≠ 0 := by
    have : frameE (x ∘ pi24) 1 0 2 6 = (frameE x 1 0 2 6).submatrix id sg := by
      ext a c
      fin_cases a <;> fin_cases c <;>
        simp [frameE, sg, pi24, Equiv.swap_apply_def, Function.comp]
    rw [this, Matrix.det_permute']
    simpa [sg] using hdet
  refine isLocallyRupert_of_frame _ 1 0 2 6 hdet' fun E hE _ => ?_
  exact tail_lam2_neg_rupert_frame F hs ht hx3 (by rw [lamD_pi24 hdet]; exact hLam2) hno E hE

/-- `tail_lam_neg_rupert` in the same conclusion shape. -/
theorem tail_lam_neg_rupert' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hdet : (frameE x 1 0 2 6).det ≠ 0)
    (hLam : LamD (frameY x 1 0 2 6) < 0)
    (hno : ¬ FacetCellF F) :
    IsLocallyRupert (univ.image x) :=
  isLocallyRupert_of_frame _ 1 0 2 6 hdet fun E hE _ => tail_lam_neg_rupert F hs ht hx3 hLam hno E hE

end Minimality.TailLam2Neg
