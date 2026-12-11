module

public import Minimality.TailK1aClose
public import Minimality.TailK1aZ16C00
public import Minimality.TailK1aZ16C11
public import Minimality.TailK1aZ16C22
public import Minimality.TailK1aZ16C01
public import Minimality.TailK1aZ16C02
public import Minimality.TailK1aZ16C12

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.TailK1aZ16
open scoped Matrix
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.T24.SAT
  Minimality.T24 Minimality.Frame Minimality.CoverOB1 Minimality.T24.ResidueRows
  Minimality.SeamRoute2 Minimality.MidG0SeamS Minimality.EdgeTieBridge Minimality.EdgeViewLink
  Minimality.TailK2Facts Minimality.SeamGeView32 Minimality.EdgeTieBridge.SeamInst
  Minimality.TailK1Facts Minimality.TailSplit Minimality.T24.TailCerts Minimality.T24.M4
  Minimality.TailK1aClose
open Minimality.TailK2Close (Yf Gm Gm_symm Gm_pd Delta_ne60)

theorem Z16Id_add {A B : Matrix (Fin 3) (Fin 3) ℝ} {P3 P4 P5 : Fin 3 → ℝ} {s t : ℝ}
    (hA : Z16Id A P3 P4 P5 s t) (hB : Z16Id B P3 P4 P5 s t) : Z16Id (A + B) P3 P4 P5 s t := by
  unfold Z16Id R3Af R3Qf E1f at *
  simp only [Matrix.add_mulVec, add_dotProduct]
  linear_combination hA + hB

theorem Z16Id_smul {A : Matrix (Fin 3) (Fin 3) ℝ} {P3 P4 P5 : Fin 3 → ℝ} {s t : ℝ} (k : ℝ)
    (hA : Z16Id A P3 P4 P5 s t) : Z16Id (k • A) P3 P4 P5 s t := by
  unfold Z16Id R3Af R3Qf E1f at *
  simp only [Matrix.smul_mulVec, smul_dotProduct, smul_eq_mul]
  linear_combination k * hA

theorem z16Id_holds (G : Matrix (Fin 3) (Fin 3) ℝ) (hGs : Gᵀ = G) {P3 P4 P5 : Fin 3 → ℝ} {s t : ℝ}
    (hx : Hx3 P3 P4 P5 s t) : Z16Id G P3 P4 P5 s t := by
  have h4 : P4 = ![P4 0, P4 1, P4 2] := by ext i; fin_cases i <;> rfl
  have h5 : P5 = ![P5 0, P5 1, P5 2] := by ext i; fin_cases i <;> rfl
  have h3 : P3 = P3v (P4 0) (P4 1) (P4 2) (P5 0) (P5 1) (P5 2) s t := by
    have e0' := congrFun hx 0
    have e1' := congrFun hx 1
    have e2' := congrFun hx 2
    simp [e0, Matrix.vecHead, Matrix.vecTail] at e0' e1' e2'
    ext i; fin_cases i
    · simp [P3v]; linarith
    · simp [P3v]; linarith
    · simp [P3v]; linarith
  have g10 : G 1 0 = G 0 1 := by simpa using (congrFun (congrFun hGs 0) 1)
  have g20 : G 2 0 = G 0 2 := by simpa using (congrFun (congrFun hGs 0) 2)
  have g21 : G 2 1 = G 1 2 := by simpa using (congrFun (congrFun hGs 1) 2)
  have hG : G = G 0 0 • !![1,0,0;0,0,0;0,0,0] + G 1 1 • !![0,0,0;0,1,0;0,0,0]
      + G 2 2 • !![0,0,0;0,0,0;0,0,1] + G 0 1 • !![0,1,0;1,0,0;0,0,0]
      + G 0 2 • !![0,0,1;0,0,0;1,0,0] + G 1 2 • !![0,0,0;0,0,1;0,1,0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [g10, g20, g21]
  rw [h3, h4, h5, hG]
  refine Z16Id_add (Z16Id_add (Z16Id_add (Z16Id_add (Z16Id_add ?_ ?_) ?_) ?_) ?_) ?_ <;>
    exact Z16Id_smul _ (by first | exact c00 .. | exact c11 .. | exact c22 .. | exact c01 .. | exact c02 .. | exact c12 ..)


/-- `isRupert_tailK1a` without the named identity hypothesis. -/
theorem isRupert_tailK1a' {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (L : K1aLits (Yf x) s t) : IsRupert (Finset.univ.image x) :=
  isRupert_tailK1a C L (z16Id_holds (Gm x) (Gm_symm x) (facts_hxx C.facts))

end Minimality.TailK1aZ16
