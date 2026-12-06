module

public import Minimality.Type24CoverLeaves
public import Minimality.Type24CoverCell

/-!
# Type24CoverK836

The first closed per-shape OB1 cover theorem: at the (rounded, exact rational) type-24 core shape
`k00836_r0.02_1_F0mmmb_0_D1000`, every solid `x` whose corner frame at vertex 1 (edges to 0, 2, 6) has the
frame coordinates `Yd`, with nonpositive off-diagonal frame Gram entries (OB1), is Rupert.  Pieces: the
generic `Minimality.CoverOB1.ob1_frame_cover`, the instance leaf `edgeLeaf_04625_62_5p_at05m3m1p`, ten
pivot rows (`pivLeaf_poly`), four Farkas certificates (data: nopert229 out/ob1-cover/CovK836.lean).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

open scoped RealInnerProductSpace
open Finset Minimality Minimality.RimCell Minimality.Frame Minimality.CornerEQ Minimality.CoverOB1 Minimality.CoverCell
  Minimality.Split Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT

namespace Minimality.CoverOB1.K836

/-- frame coordinates `frameY x 1 0 2 6 i` of the shape -/
noncomputable def Yd : Fin 7 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0],
  ![969/1000, 119/125, 971/1000], ![951/1000, 13/250, 983/1000],
  ![31759/31250, 123067/125000, 13441/250000], ![0, 0, 1]]

theorem zc4 (i : ZMod 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
theorem zc5 (i : ZMod 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by revert i; decide
theorem zc6 (i : ZMod 6) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by revert i; decide

def cA : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 5]
theorem cA_inj : Function.Injective cA := by decide
def qA : Fin 3 → ℝ := ![-23439602276906, 24373880067218, -23806075741843]
def cB : ZMod 4 → Fin 7 := ![0, 2, 6, 4]
theorem cB_inj : Function.Injective cB := by decide
def qB : Fin 3 → ℝ := ![50567513796, 89211551462, 3755993363]
def cC : ZMod 4 → Fin 7 := ![0, 5, 2, 6]
theorem cC_inj : Function.Injective cC := by decide
def qC : Fin 3 → ℝ := ![320739, 25064, 611449]
def cD : ZMod 6 → Fin 7 := ![1, 2, 5, 3, 4, 6]
theorem cD_inj : Function.Injective cD := by decide
def qD : Fin 3 → ℝ := ![61483359907, -72643549692, -62101758645]

def Rho : Fin 10 → Fin 3 → ℝ := ![![-969, 48, -971], ![-969, 48, -971], ![969, 923, 0], ![255473943, 217915809, 25430372], ![255473943, 217915809, 25430372], ![255473943, 217915809, 25430372], ![4072, 246134, 13441], ![477717, 49192, 405847], ![49, -52, -983], ![1, 0, -1]]
def Sig : Fin 10 → Fin 3 → ℝ := ![![4072, 246134, 13441], ![0, 246134, 13441], ![-49, 52, 983], ![0, 1, -1], ![-1, 2, -1], ![-1, 1, 0], ![951, 52, -17], ![-1, 0, 1], ![470287272, -2536721966, 24879291], ![0, -1, 0]]
noncomputable def Cm (t : Fin 10) : Fin 3 → Fin 3 → ℝ := pivC (Rho t) (Sig t)

noncomputable def Mrow : Fin 4 → Fin 3 → Fin 3 → ℝ :=
  ![symOuter (Yd 5 - Yd 0) (Yd 5 - Yd 0), symOuter (Yd 2 - Yd 5) (Yd 5 - Yd 0),
    symOuter (Yd 5 - Yd 4) (Yd 5 - Yd 0), symOuter (Yd 5 - Yd 6) (Yd 5 - Yd 0)]

section frame
variable {x : Fin 7 → ℝ³}

/-- the frame determinant is nonzero as soon as the frame coordinates are the data -/
theorem det_ne (hY : ∀ i, frameY x 1 0 2 6 i = Yd i) : (frameE x 1 0 2 6).det ≠ 0 := by
  intro h
  have h0 := hY 0
  have : (frameE x 1 0 2 6)⁻¹ = 0 := by
    rw [Matrix.nonsing_inv_apply_not_isUnit _ (by rw [isUnit_iff_ne_zero, not_not]; exact h)]
  rw [frameY, this, Matrix.zero_mulVec] at h0
  have h1 := congrFun h0 0
  norm_num [Yd] at h1

theorem sub_emb (hE : (frameE x 1 0 2 6).det ≠ 0) (hY : ∀ i, frameY x 1 0 2 6 i = Yd i) (i j : Fin 7) :
    x i - x j = emb (frameE x 1 0 2 6) (Yd i - Yd j) := by
  rw [← hY i, ← hY j]
  rw [frame_eq x 1 0 2 6 hE i, frame_eq x 1 0 2 6 hE j]
  simp only [emb, Matrix.mulVec_sub, WithLp.toLp_sub]
  abel

theorem det3_Yd (hE : (frameE x 1 0 2 6).det ≠ 0) (hY : ∀ i, frameY x 1 0 2 6 i = Yd i)
    (a b c d e f : Fin 7) :
    Minimality.det3 (x a - x b) (x c - x d) (x e - x f) =
      (frameE x 1 0 2 6).det * (Matrix.of ![Yd a - Yd b, Yd c - Yd d, Yd e - Yd f]).det := by
  rw [sub_emb hE hY a b, sub_emb hE hY c d, sub_emb hE hY e f, det3_emb]

/-- affine expansion of a facet function in the frame coordinates -/
theorem aff (F : S0xFac 9 s0x_S24 x) (hE : (frameE x 1 0 2 6).det ≠ 0)
    (hY : ∀ i, frameY x 1 0 2 6 i = Yd i) (t : Fin 9) (i : Fin 7) :
    F.f t (x i) = F.f t (x 1) + Yd i 0 * (F.f t (x 0) - F.f t (x 1)) +
      Yd i 1 * (F.f t (x 2) - F.f t (x 1)) + Yd i 2 * (F.f t (x 6) - F.f t (x 1)) := by
  have e1 : x i - x 1 = (Yd i 0) • (x 0 - x 1) + (Yd i 1) • (x 2 - x 1) + (Yd i 2) • (x 6 - x 1) := by
    have := sub_emb hE hY i 1
    rw [this]
    have h1 : Yd 1 = 0 := by ext c; fin_cases c <;> simp [Yd]
    ext c
    simp [emb, h1, Matrix.mulVec, dotProduct, Fin.sum_univ_three, frameE]
    ring
  have key : F.f t (x i) - F.f t (x 1) = ⟪F.N t, x i - x 1⟫ := (F.hN t _ _).symm ▸ rfl
  have k0 : F.f t (x 0) - F.f t (x 1) = ⟪F.N t, x 0 - x 1⟫ := (F.hN t _ _).symm ▸ rfl
  have k2 : F.f t (x 2) - F.f t (x 1) = ⟪F.N t, x 2 - x 1⟫ := (F.hN t _ _).symm ▸ rfl
  have k6 : F.f t (x 6) - F.f t (x 1) = ⟪F.N t, x 6 - x 1⟫ := (F.hN t _ _).symm ▸ rfl
  rw [e1] at key
  simp only [inner_add_right, inner_smul_right] at key
  rw [← k0, ← k2, ← k6] at key
  linarith

theorem fz (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (i : Fin 7) (h : i ∈ s0x_S24 t) : F.f t (x i) = 0 :=
  F.zero t i h
theorem fn (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (i : Fin 7) (h : i ∉ s0x_S24 t) : F.f t (x i) < 0 :=
  F.neg t i h

/-! ### The leaf signs at the shape -/

theorem sgn5 (F : S0xFac 9 s0x_S24 x) (hE : (frameE x 1 0 2 6).det ≠ 0)
    (hY : ∀ i, frameY x 1 0 2 6 i = Yd i) : 0 > ⟪F.N 5, x 5 - x 0⟫ := by
  rw [F.inner_sub]
  have a5 := aff F hE hY 5 5
  have z1 := fz F 5 1 (by decide); have z2 := fz F 5 2 (by decide); have z6 := fz F 5 6 (by decide)
  have n0 := fn F 5 0 (by decide)
  norm_num [Yd] at a5
  linarith

theorem sgn7 (F : S0xFac 9 s0x_S24 x) (hE : (frameE x 1 0 2 6).det ≠ 0)
    (hY : ∀ i, frameY x 1 0 2 6 i = Yd i) : 0 < ⟪F.N 7, x 5 - x 0⟫ := by
  rw [F.inner_sub]
  have a5 := aff F hE hY 7 5
  have a3 := aff F hE hY 7 3
  have z2 := fz F 7 2 (by decide); have z6 := fz F 7 6 (by decide); have z3 := fz F 7 3 (by decide)
  have n0 := fn F 7 0 (by decide); have n1 := fn F 7 1 (by decide)
  norm_num [Yd] at a5 a3
  linarith

theorem sgn8 (F : S0xFac 9 s0x_S24 x) (hE : (frameE x 1 0 2 6).det ≠ 0)
    (hY : ∀ i, frameY x 1 0 2 6 i = Yd i) : 0 < ⟪F.N 8, x 5 - x 0⟫ := by
  rw [F.inner_sub]
  have a5 := aff F hE hY 8 5
  have a3 := aff F hE hY 8 3
  have a4 := aff F hE hY 8 4
  have z3 := fz F 8 3 (by decide); have z4 := fz F 8 4 (by decide); have z6 := fz F 8 6 (by decide)
  have n0 := fn F 8 0 (by decide); have n1 := fn F 8 1 (by decide); have n2 := fn F 8 2 (by decide)
  norm_num [Yd] at a5 a3 a4
  linarith

theorem sgnR (hE : (frameE x 1 0 2 6).det ≠ 0) (hY : ∀ i, frameY x 1 0 2 6 i = Yd i) :
    (0 > Minimality.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * Minimality.det3 (x 4 - x 0) (x 2 - x 6) (x 5 - x 0)) ∧
    (0 > Minimality.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * Minimality.det3 (x 6 - x 4) (x 2 - x 6) (x 5 - x 0)) ∧
    (0 < Minimality.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * Minimality.det3 (x 5 - x 2) (x 2 - x 6) (x 5 - x 0)) ∧
    (0 > Minimality.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * Minimality.det3 (x 0 - x 5) (x 2 - x 6) (x 3 - x 0)) := by
  have hd2 : 0 < (frameE x 1 0 2 6).det ^ 2 := by positivity
  have h0 : Minimality.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = (frameE x 1 0 2 6).det := by
    rw [det3_Yd hE hY]; norm_num [Yd, Matrix.det_fin_three]
  rw [h0]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [det3_Yd hE hY] <;> generalize (frameE x 1 0 2 6).det = d at hd2 ⊢ <;>
    norm_num [Yd, Matrix.det_fin_three] <;> nlinarith [hd2]

end frame

/-! ### Pivot leaves -/

section piv
variable {x : Fin 7 → ℝ³} (hinj : Function.Injective x) (hE : (frameE x 1 0 2 6).det ≠ 0)
  (hY : frameY x 1 0 2 6 = Yd)

include hinj hE hY
theorem piv0 (h : 0 < pairG (frameGram x 1 0 2 6) (Cm 0)) : IsRupert (univ.image x) :=
  pivLeaf_poly x 1 0 2 6 hE hinj (k := 5) (by norm_num) cA cA_inj (Rho 0) (Sig 0) qA qA
    (by rw [hY]; (intro i w h1 h2; rcases zc5 i with rfl | rfl | rfl | rfl | rfl <;> fin_cases w <;> first | exact absurd rfl h1 | exact absurd rfl h2 | norm_num [Matrix.det_fin_three, Yd, Rho, Sig, cA, cB, cC, cD, qA, qB, qC, qD])) (by rw [hY]; (intro i w h1 h2; rcases zc5 i with rfl | rfl | rfl | rfl | rfl <;> fin_cases w <;> first | exact absurd rfl h1 | exact absurd rfl h2 | norm_num [Matrix.det_fin_three, Yd, Rho, Sig, cA, cB, cC, cD, qA, qB, qC, qD])) (by rw [hY]; (intro i; rcases zc5 i with rfl | rfl | rfl | rfl | rfl <;> norm_num [omega, Matrix.det_fin_three, Yd, Rho, Sig, cA, cB, cC, cD, qA, qB, qC, qD])) (by rw [hY]; (intro i; rcases zc5 i with rfl | rfl | rfl | rfl | rfl <;> norm_num [omega, Matrix.det_fin_three, Yd, Rho, Sig, cA, cB, cC, cD, qA, qB, qC, qD])) h
theorem piv1 (h : 0 < pairG (frameGram x 1 0 2 6) (Cm 1)) : IsRupert (univ.image x) :=
  pivLeaf_poly x 1 0 2 6 hE hinj (k := 5) (by norm_num) cA cA_inj (Rho 1) (Sig 1) qA qA
    (by rw [hY]; (intro i w h1 h2; rcases zc5 i with rfl | rfl | rfl | rfl | rfl <;> fin_cases w <;> first | exact absurd rfl h1 | exact absurd rfl h2 | norm_num [Matrix.det_fin_three, Yd, Rho, Sig, cA, cB, cC, cD, qA, qB, qC, qD])) (by rw [hY]; (intro i w h1 h2; rcases zc5 i with rfl | rfl | rfl | rfl | rfl <;> fin_cases w <;> first | exact absurd rfl h1 | exact absurd rfl h2 | norm_num [Matrix.det_fin_three, Yd, Rho, Sig, cA, cB, cC, cD, qA, qB, qC, qD])) (by rw [hY]; (intro i; rcases zc5 i with rfl | rfl | rfl | rfl | rfl <;> norm_num [omega, Matrix.det_fin_three, Yd, Rho, Sig, cA, cB, cC, cD, qA, qB, qC, qD])) (by rw [hY]; (intro i; rcases zc5 i with rfl | rfl | rfl | rfl | rfl <;> norm_num [omega, Matrix.det_fin_three, Yd, Rho, Sig, cA, cB, cC, cD, qA, qB, qC, qD])) h
theorem piv2 (h : 0 < pairG (frameGram x 1 0 2 6) (Cm 2)) : IsRupert (univ.image x) :=
  pivLeaf_poly x 1 0 2 6 hE hinj (k := 4) (by norm_num) cB cB_inj (Rho 2) (Sig 2) qB qB
    (by rw [hY]; (intro i w h1 h2; rcases zc4 i with rfl | rfl | rfl | rfl <;> fin_cases w <;> first | exact absurd rfl h1 | exact absurd rfl h2 | norm_num [Matrix.det_fin_three, Yd, Rho, Sig, cA, cB, cC, cD, qA, qB, qC, qD])) (by rw [hY]; (intro i w h1 h2; rcases zc4 i with rfl | rfl | rfl | rfl <;> fin_cases w <;> first | exact absurd rfl h1 | exact absurd rfl h2 | norm_num [Matrix.det_fin_three, Yd, Rho, Sig, cA, cB, cC, cD, qA, qB, qC, qD])) (by rw [hY]; (intro i; rcases zc4 i with rfl | rfl | rfl | rfl <;> norm_num [omega, Matrix.det_fin_three, Yd, Rho, Sig, cA, cB, cC, cD, qA, qB, qC, qD])) (by rw [hY]; (intro i; rcases zc4 i with rfl | rfl | rfl | rfl <;> norm_num [omega, Matrix.det_fin_three, Yd, Rho, Sig, cA, cB, cC, cD, qA, qB, qC, qD])) h
theorem piv3 (h : 0 < pairG (frameGram x 1 0 2 6) (Cm 3)) : IsRupert (univ.image x) :=
  pivLeaf_poly x 1 0 2 6 hE hinj (k := 4) (by norm_num) cB cB_inj (Rho 3) (Sig 3) qB qB
    (by rw [hY]; (intro i w h1 h2; rcases zc4 i with rfl | rfl | rfl | rfl <;> fin_cases w <;> first | exact absurd rfl h1 | exact absurd rfl h2 | norm_num [Matrix.det_fin_three, Yd, Rho, Sig, cA, cB, cC, cD, qA, qB, qC, qD])) (by rw [hY]; (intro i w h1 h2; rcases zc4 i with rfl | rfl | rfl | rfl <;> fin_cases w <;> first | exact absurd rfl h1 | exact absurd rfl h2 | norm_num [Matrix.det_fin_three, Yd, Rho, Sig, cA, cB, cC, cD, qA, qB, qC, qD])) (by rw [hY]; (intro i; rcases zc4 i with rfl | rfl | rfl | rfl <;> norm_num [omega, Matrix.det_fin_three, Yd, Rho, Sig, cA, cB, cC, cD, qA, qB, qC, qD])) (by rw [hY]; (intro i; rcases zc4 i with rfl | rfl | rfl | rfl <;> norm_num [omega, Matrix.det_fin_three, Yd, Rho, Sig, cA, cB, cC, cD, qA, qB, qC, qD])) h
theorem piv4 (h : 0 < pairG (frameGram x 1 0 2 6) (Cm 4)) : IsRupert (univ.image x) :=
  pivLeaf_poly x 1 0 2 6 hE hinj (k := 4) (by norm_num) cB cB_inj (Rho 4) (Sig 4) qB qB
    (by rw [hY]; (intro i w h1 h2; rcases zc4 i with rfl | rfl | rfl | rfl <;> fin_cases w <;> first | exact absurd rfl h1 | exact absurd rfl h2 | norm_num [Matrix.det_fin_three, Yd, Rho, Sig, cA, cB, cC, cD, qA, qB, qC, qD])) (by rw [hY]; (intro i w h1 h2; rcases zc4 i with rfl | rfl | rfl | rfl <;> fin_cases w <;> first | exact absurd rfl h1 | exact absurd rfl h2 | norm_num [Matrix.det_fin_three, Yd, Rho, Sig, cA, cB, cC, cD, qA, qB, qC, qD])) (by rw [hY]; (intro i; rcases zc4 i with rfl | rfl | rfl | rfl <;> norm_num [omega, Matrix.det_fin_three, Yd, Rho, Sig, cA, cB, cC, cD, qA, qB, qC, qD])) (by rw [hY]; (intro i; rcases zc4 i with rfl | rfl | rfl | rfl <;> norm_num [omega, Matrix.det_fin_three, Yd, Rho, Sig, cA, cB, cC, cD, qA, qB, qC, qD])) h
theorem piv5 (h : 0 < pairG (frameGram x 1 0 2 6) (Cm 5)) : IsRupert (univ.image x) :=
  pivLeaf_poly x 1 0 2 6 hE hinj (k := 4) (by norm_num) cB cB_inj (Rho 5) (Sig 5) qB qB
    (by rw [hY]; (intro i w h1 h2; rcases zc4 i with rfl | rfl | rfl | rfl <;> fin_cases w <;> first | exact absurd rfl h1 | exact absurd rfl h2 | norm_num [Matrix.det_fin_three, Yd, Rho, Sig, cA, cB, cC, cD, qA, qB, qC, qD])) (by rw [hY]; (intro i w h1 h2; rcases zc4 i with rfl | rfl | rfl | rfl <;> fin_cases w <;> first | exact absurd rfl h1 | exact absurd rfl h2 | norm_num [Matrix.det_fin_three, Yd, Rho, Sig, cA, cB, cC, cD, qA, qB, qC, qD])) (by rw [hY]; (intro i; rcases zc4 i with rfl | rfl | rfl | rfl <;> norm_num [omega, Matrix.det_fin_three, Yd, Rho, Sig, cA, cB, cC, cD, qA, qB, qC, qD])) (by rw [hY]; (intro i; rcases zc4 i with rfl | rfl | rfl | rfl <;> norm_num [omega, Matrix.det_fin_three, Yd, Rho, Sig, cA, cB, cC, cD, qA, qB, qC, qD])) h
theorem piv6 (h : 0 < pairG (frameGram x 1 0 2 6) (Cm 6)) : IsRupert (univ.image x) :=
  pivLeaf_poly x 1 0 2 6 hE hinj (k := 4) (by norm_num) cB cB_inj (Rho 6) (Sig 6) qB qB
    (by rw [hY]; (intro i w h1 h2; rcases zc4 i with rfl | rfl | rfl | rfl <;> fin_cases w <;> first | exact absurd rfl h1 | exact absurd rfl h2 | norm_num [Matrix.det_fin_three, Yd, Rho, Sig, cA, cB, cC, cD, qA, qB, qC, qD])) (by rw [hY]; (intro i w h1 h2; rcases zc4 i with rfl | rfl | rfl | rfl <;> fin_cases w <;> first | exact absurd rfl h1 | exact absurd rfl h2 | norm_num [Matrix.det_fin_three, Yd, Rho, Sig, cA, cB, cC, cD, qA, qB, qC, qD])) (by rw [hY]; (intro i; rcases zc4 i with rfl | rfl | rfl | rfl <;> norm_num [omega, Matrix.det_fin_three, Yd, Rho, Sig, cA, cB, cC, cD, qA, qB, qC, qD])) (by rw [hY]; (intro i; rcases zc4 i with rfl | rfl | rfl | rfl <;> norm_num [omega, Matrix.det_fin_three, Yd, Rho, Sig, cA, cB, cC, cD, qA, qB, qC, qD])) h
theorem piv7 (h : 0 < pairG (frameGram x 1 0 2 6) (Cm 7)) : IsRupert (univ.image x) :=
  pivLeaf_poly x 1 0 2 6 hE hinj (k := 4) (by norm_num) cC cC_inj (Rho 7) (Sig 7) qC qC
    (by rw [hY]; (intro i w h1 h2; rcases zc4 i with rfl | rfl | rfl | rfl <;> fin_cases w <;> first | exact absurd rfl h1 | exact absurd rfl h2 | norm_num [Matrix.det_fin_three, Yd, Rho, Sig, cA, cB, cC, cD, qA, qB, qC, qD])) (by rw [hY]; (intro i w h1 h2; rcases zc4 i with rfl | rfl | rfl | rfl <;> fin_cases w <;> first | exact absurd rfl h1 | exact absurd rfl h2 | norm_num [Matrix.det_fin_three, Yd, Rho, Sig, cA, cB, cC, cD, qA, qB, qC, qD])) (by rw [hY]; (intro i; rcases zc4 i with rfl | rfl | rfl | rfl <;> norm_num [omega, Matrix.det_fin_three, Yd, Rho, Sig, cA, cB, cC, cD, qA, qB, qC, qD])) (by rw [hY]; (intro i; rcases zc4 i with rfl | rfl | rfl | rfl <;> norm_num [omega, Matrix.det_fin_three, Yd, Rho, Sig, cA, cB, cC, cD, qA, qB, qC, qD])) h
theorem piv8 (h : 0 < pairG (frameGram x 1 0 2 6) (Cm 8)) : IsRupert (univ.image x) :=
  pivLeaf_poly x 1 0 2 6 hE hinj (k := 6) (by norm_num) cD cD_inj (Rho 8) (Sig 8) qD qD
    (by rw [hY]; (intro i w h1 h2; rcases zc6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases w <;> first | exact absurd rfl h1 | exact absurd rfl h2 | norm_num [Matrix.det_fin_three, Yd, Rho, Sig, cA, cB, cC, cD, qA, qB, qC, qD])) (by rw [hY]; (intro i w h1 h2; rcases zc6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases w <;> first | exact absurd rfl h1 | exact absurd rfl h2 | norm_num [Matrix.det_fin_three, Yd, Rho, Sig, cA, cB, cC, cD, qA, qB, qC, qD])) (by rw [hY]; (intro i; rcases zc6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [omega, Matrix.det_fin_three, Yd, Rho, Sig, cA, cB, cC, cD, qA, qB, qC, qD])) (by rw [hY]; (intro i; rcases zc6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [omega, Matrix.det_fin_three, Yd, Rho, Sig, cA, cB, cC, cD, qA, qB, qC, qD])) h
theorem piv9 (h : 0 < pairG (frameGram x 1 0 2 6) (Cm 9)) : IsRupert (univ.image x) :=
  pivLeaf_poly x 1 0 2 6 hE hinj (k := 6) (by norm_num) cD cD_inj (Rho 9) (Sig 9) qD qD
    (by rw [hY]; (intro i w h1 h2; rcases zc6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases w <;> first | exact absurd rfl h1 | exact absurd rfl h2 | norm_num [Matrix.det_fin_three, Yd, Rho, Sig, cA, cB, cC, cD, qA, qB, qC, qD])) (by rw [hY]; (intro i w h1 h2; rcases zc6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases w <;> first | exact absurd rfl h1 | exact absurd rfl h2 | norm_num [Matrix.det_fin_three, Yd, Rho, Sig, cA, cB, cC, cD, qA, qB, qC, qD])) (by rw [hY]; (intro i; rcases zc6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [omega, Matrix.det_fin_three, Yd, Rho, Sig, cA, cB, cC, cD, qA, qB, qC, qD])) (by rw [hY]; (intro i; rcases zc6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [omega, Matrix.det_fin_three, Yd, Rho, Sig, cA, cB, cC, cD, qA, qB, qC, qD])) h
end piv

/-! ### Certificates -/

theorem cert0 : DualOK (fun a b => ∑ t : Fin 10, (![0, 367/1000000000000, 29/250000000, 13/40000000000, 197/5000000000000, 0, 0, 0, 1/39062500000000, 0] : Fin 10 → ℝ) t * Cm t a b +
    ∑ _j : Unit, (3/25 : ℝ) * Mrow 0 a b) := by
  apply dualOK_of_sq
  · intro a; fin_cases a <;> norm_num [Fin.sum_univ_succ, Cm, Rho, Sig, pivC, Mrow, symOuter, Yd]
  · exact ⟨0, by norm_num [Fin.sum_univ_succ, Cm, Rho, Sig, pivC, Mrow, symOuter, Yd]⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp at hab <;>
      (first | (left; norm_num [Fin.sum_univ_succ, Cm, Rho, Sig, pivC, Mrow, symOuter, Yd]; done) | (right; norm_num [Fin.sum_univ_succ, Cm, Rho, Sig, pivC, Mrow, symOuter, Yd]; done))

theorem cert1 : DualOK (fun a b => ∑ t : Fin 10, (![263/500000000000, 0, 0, 0, 0, 0, 0, 123/10000000000, 0, 101/1000] : Fin 10 → ℝ) t * Cm t a b +
    ∑ _j : Unit, (223/500 : ℝ) * Mrow 1 a b) := by
  apply dualOK_of_sq
  · intro a; fin_cases a <;> norm_num [Fin.sum_univ_succ, Cm, Rho, Sig, pivC, Mrow, symOuter, Yd]
  · exact ⟨0, by norm_num [Fin.sum_univ_succ, Cm, Rho, Sig, pivC, Mrow, symOuter, Yd]⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp at hab <;>
      (first | (left; norm_num [Fin.sum_univ_succ, Cm, Rho, Sig, pivC, Mrow, symOuter, Yd]; done) | (right; norm_num [Fin.sum_univ_succ, Cm, Rho, Sig, pivC, Mrow, symOuter, Yd]; done))

theorem cert2 : DualOK (fun a b => ∑ t : Fin 10, (![781/1000000000000, 0, 7/200000000, 0, 87/2500000000000, 0, 399/500000000000, 0, 229/5000000000000000, 0] : Fin 10 → ℝ) t * Cm t a b +
    ∑ _j : Unit, (113/2000 : ℝ) * Mrow 2 a b) := by
  apply dualOK_of_sq
  · intro a; fin_cases a <;> norm_num [Fin.sum_univ_succ, Cm, Rho, Sig, pivC, Mrow, symOuter, Yd]
  · exact ⟨0, by norm_num [Fin.sum_univ_succ, Cm, Rho, Sig, pivC, Mrow, symOuter, Yd]⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp at hab <;>
      (first | (left; norm_num [Fin.sum_univ_succ, Cm, Rho, Sig, pivC, Mrow, symOuter, Yd]; done) | (right; norm_num [Fin.sum_univ_succ, Cm, Rho, Sig, pivC, Mrow, symOuter, Yd]; done))

theorem cert3 : DualOK (fun a b => ∑ t : Fin 10, (![23/31250000000, 0, 253/10000000000, 0, 0, 21/625000000000, 971/1000000000000, 0, 461/10000000000000000, 0] : Fin 10 → ℝ) t * Cm t a b +
    ∑ _j : Unit, (229/5000 : ℝ) * Mrow 3 a b) := by
  apply dualOK_of_sq
  · intro a; fin_cases a <;> norm_num [Fin.sum_univ_succ, Cm, Rho, Sig, pivC, Mrow, symOuter, Yd]
  · exact ⟨0, by norm_num [Fin.sum_univ_succ, Cm, Rho, Sig, pivC, Mrow, symOuter, Yd]⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp at hab <;>
      (first | (left; norm_num [Fin.sum_univ_succ, Cm, Rho, Sig, pivC, Mrow, symOuter, Yd]; done) | (right; norm_num [Fin.sum_univ_succ, Cm, Rho, Sig, pivC, Mrow, symOuter, Yd]; done))

/-! ### The theorem -/

/-- **Closed per-shape theorem (type 24, OB1 core shape k00836).**  A solid `x` of type-24 facet structure
whose corner frame at vertex 1 with edges to 0, 2, 6 has frame coordinates `Yd` (the rounded shape) and
nonpositive off-diagonal frame Gram entries (an OB1 metric) is Rupert. -/
theorem k836_rupert {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hY : ∀ i, frameY x 1 0 2 6 i = Yd i)
    (hGo : ∀ a b : Fin 3, a ≠ b → frameGram x 1 0 2 6 a b ≤ 0) : IsRupert (univ.image x) := by
  have hE := det_ne hY
  have hinj := EdgeViewLink.inj_of_fac24 F
  have hYf : frameY x 1 0 2 6 = Yd := funext hY
  have hleaf : ∀ _j : Unit, (∀ o : Fin 4, 0 < pairG (frameGram x 1 0 2 6) (Mrow o)) → IsRupert (univ.image x) := by
    intro _ h
    obtain ⟨hR0, hR1, hR3, hR4⟩ := sgnR hE hY
    have hrows : rows_04625_62_5p_at05m3m1p x 1 0 2 6 = Mrow := by
      funext o; fin_cases o <;> simp [rows_04625_62_5p_at05m3m1p, Mrow, hYf]
    exact edgeLeaf_04625_62_5p_at05m3m1p F 1 0 2 6 hE (sgn5 F hE hY) (sgn7 F hE hY) (sgn8 F hE hY)
      hR0 hR1 hR3 hR4 (by rw [hrows]; exact h)
  refine ob1_frame_cover (IsRupert (univ.image x)) x 1 0 2 6 hE hGo (ν := Empty) (fun i => i.elim)
    (fun i => i.elim) (ι := Fin 10) Cm ?_ (κ := Unit) (fun _ => Fin 4) (fun _ o => Mrow o) hleaf ?_
  · intro t
    fin_cases t
    · exact piv0 hinj hE hYf
    · exact piv1 hinj hE hYf
    · exact piv2 hinj hE hYf
    · exact piv3 hinj hE hYf
    · exact piv4 hinj hE hYf
    · exact piv5 hinj hE hYf
    · exact piv6 hinj hE hYf
    · exact piv7 hinj hE hYf
    · exact piv8 hinj hE hYf
    · exact piv9 hinj hE hYf
  · intro e
    obtain ⟨o, rfl⟩ : ∃ o : Fin 4, e = fun _ => o := ⟨e (), funext fun _ => rfl⟩
    fin_cases o
    · exact ⟨![0, 367/1000000000000, 29/250000000, 13/40000000000, 197/5000000000000, 0, 0, 0, 1/39062500000000, 0], fun _ => 3/25, fun i => i.elim, fun t => by fin_cases t <;> norm_num,
        fun _ => by norm_num, fun i => i.elim, by simpa using cert0⟩
    · exact ⟨![263/500000000000, 0, 0, 0, 0, 0, 0, 123/10000000000, 0, 101/1000], fun _ => 223/500, fun i => i.elim, fun t => by fin_cases t <;> norm_num,
        fun _ => by norm_num, fun i => i.elim, by simpa using cert1⟩
    · exact ⟨![781/1000000000000, 0, 7/200000000, 0, 87/2500000000000, 0, 399/500000000000, 0, 229/5000000000000000, 0], fun _ => 113/2000, fun i => i.elim, fun t => by fin_cases t <;> norm_num,
        fun _ => by norm_num, fun i => i.elim, by simpa using cert2⟩
    · exact ⟨![23/31250000000, 0, 253/10000000000, 0, 0, 21/625000000000, 971/1000000000000, 0, 461/10000000000000000, 0], fun _ => 229/5000, fun i => i.elim, fun t => by fin_cases t <;> norm_num,
        fun _ => by norm_num, fun i => i.elim, by simpa using cert3⟩

/-! ### The hypotheses are jointly satisfiable -/

section sat

noncomputable def x0 : Fin 7 → ℝ³ := fun i => WithLp.toLp 2 (Yd i)

noncomputable def NN : Fin 9 → Fin 3 → ℝ := ![![0, 0, -1], ![0, -1, 0], ![(13441/250000), (13441/250000), (-125103/125000)], ![(221331/250000), (-8553/500000), (11259/250000)], ![(13/250), (-467/500), (13/250)], ![-1, 0, 0], ![(1554359/125000000), (233679583/250000000), (4224651/125000000)], ![(-923/1000), (969/1000), (969/1000)], ![(3669/250000), (5553/500000), (213741/250000)]]
noncomputable def CC : Fin 9 → ℝ := ![0, 0, (13441/250000), (221331/250000), (13/250), 0, (233679583/250000000), (969/1000), (213741/250000)]

noncomputable def F0 : S0xFac 9 s0x_S24 x0 where
  f t y := ⟪WithLp.toLp 2 (NN t), y⟫ - CC t
  N t := WithLp.toLp 2 (NN t)
  hN t y z := by rw [inner_sub_right]; ring
  zero t i hi := by
    fin_cases t <;> fin_cases i <;> first | (exfalso; revert hi; decide) |
      (simp [x0, NN, CC, Yd, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)
  neg t i hi := by
    fin_cases t <;> fin_cases i <;> first | (exfalso; revert hi; decide) |
      (simp [x0, NN, CC, Yd, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)

theorem frameE_x0 : frameE x0 1 0 2 6 = 1 := by
  ext i c; fin_cases i <;> fin_cases c <;> simp [frameE, x0, Yd]

/-- the hypotheses of `k836_rupert` hold for the standard-basis solid `x0` (Gram matrix = identity) -/
theorem k836_hyps : (∀ i, frameY x0 1 0 2 6 i = Yd i) ∧
    (∀ a b : Fin 3, a ≠ b → frameGram x0 1 0 2 6 a b ≤ 0) := by
  refine ⟨fun i => ?_, fun a b hab => ?_⟩
  · rw [frameY, frameE_x0]
    ext c; fin_cases i <;> fin_cases c <;> simp [x0, Yd]
  · fin_cases a <;> fin_cases b <;> simp at hab <;>
      simp [frameGram, x0, Yd, PiLp.inner_apply, Fin.sum_univ_three]

end sat

end Minimality.CoverOB1.K836
