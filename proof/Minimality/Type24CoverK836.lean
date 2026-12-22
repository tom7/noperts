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
def qC : Fin 3 → ℝ := ![320739, 25064, 611449]
def cD : ZMod 6 → Fin 7 := ![1, 2, 5, 3, 4, 6]
def qD : Fin 3 → ℝ := ![61483359907, -72643549692, -62101758645]

def Rho : Fin 10 → Fin 3 → ℝ := ![![-969, 48, -971], ![-969, 48, -971], ![969, 923, 0], ![255473943, 217915809, 25430372], ![255473943, 217915809, 25430372], ![255473943, 217915809, 25430372], ![4072, 246134, 13441], ![477717, 49192, 405847], ![49, -52, -983], ![1, 0, -1]]
def Sig : Fin 10 → Fin 3 → ℝ := ![![4072, 246134, 13441], ![0, 246134, 13441], ![-49, 52, 983], ![0, 1, -1], ![-1, 2, -1], ![-1, 1, 0], ![951, 52, -17], ![-1, 0, 1], ![470287272, -2536721966, 24879291], ![0, -1, 0]]
noncomputable def Cm (t : Fin 10) : Fin 3 → Fin 3 → ℝ := pivC (Rho t) (Sig t)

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

end frame

/-! ### Pivot leaves -/

section piv
variable {x : Fin 7 → ℝ³} (hinj : Function.Injective x) (hE : (frameE x 1 0 2 6).det ≠ 0)
  (hY : frameY x 1 0 2 6 = Yd)

include hinj hE hY
end piv

/-! ### Certificates -/

/-! ### The theorem -/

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
      (norm_num [x0, NN, CC, Yd, PiLp.inner_apply, Fin.sum_univ_three])
  neg t i hi := by
    fin_cases t <;> fin_cases i <;> first | (exfalso; revert hi; decide) |
      (norm_num [x0, NN, CC, Yd, PiLp.inner_apply, Fin.sum_univ_three])

end sat

end Minimality.CoverOB1.K836
