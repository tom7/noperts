module

public import Minimality.Type24OffOB1Res43
public import Minimality.CornerSlide

/-!
# Type24OffOB1Res44

K0 cut by the Corner Slide Lemma at the right-angle vertex x4 (corner_euclid, c = 4): in the K0 frame (x0 - x4, x3 - x4, x6 - x4 pairwise orthogonal, K0Orth3, from K0Ch64 + the right angle + hdec: k0Orth3_of_frame) its hypotheses are metric-free sign conditions on frame coordinates.  Three role assignments (J, M, g) = (6, 3, x0 - x4), (0, 6, x3 - x4), (6, 0, x3 - x4) (K0CornA/B/C, k0corner_A/B/C), and the mirror x o pi24 (isRupert_of_comp_pi24): K0CornerOK x -> IsRupert (k0cornerOK_rupert).  Open statement All44: the K0 piece restricted to not K0CornerOK x (sampled: the corner closes 95.6 % of the G1 hole metrics, 38 % of R4).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-- Corner Slide hypotheses (hD, hQ, hNj, hOm of `corner_euclid`) at the corner `x 4`, edges `x J - x 4`, `x M - x 4`,
depth direction `g`, literally. -/
def K0CCond (x : Fin 7 → ℝ³) (J M : Fin 7) (g : ℝ³) : Prop :=
  (∀ i, i ≠ 4 → i ≠ J → i ≠ M → 0 < ⟪x i - x 4, g⟫) ∧
  (∀ i, 0 ≤ ⟪x i - x 4, x J - x 4⟫ ∧ 0 ≤ ⟪x i - x 4, x M - x 4⟫) ∧
  (∀ i, i ≠ J → ⟪x i - x 4, x J - x 4⟫ < ⟪x J - x 4, x J - x 4⟫) ∧
  (∃ q, ⟪x M - x 4, x M - x 4⟫ < ⟪x q - x 4, x M - x 4⟫)

/-- Role assignments (J, M, g) = (x6, x3, x0 - x4), (x0, x6, x3 - x4), (x6, x0, x3 - x4). -/
def K0CornA (x : Fin 7 → ℝ³) : Prop := K0CCond x 6 3 (x 0 - x 4)
def K0CornB (x : Fin 7 → ℝ³) : Prop := K0CCond x 0 6 (x 3 - x 4)
def K0CornC (x : Fin 7 → ℝ³) : Prop := K0CCond x 6 0 (x 3 - x 4)

/-- The three axes at `x 4` are pairwise orthogonal. -/
def K0Orth3 (x : Fin 7 → ℝ³) : Prop :=
  ⟪x 0 - x 4, x 3 - x 4⟫ = 0 ∧ ⟪x 0 - x 4, x 6 - x 4⟫ = 0 ∧ ⟪x 3 - x 4, x 6 - x 4⟫ = 0

theorem k0Orth3_of_frame {s t : ℝ} (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) : K0Orth3 x := by
  obtain ⟨h1, h2⟩ := hc
  have o06 : ⟪x 0 - x 4, x 6 - x 4⟫ = 0 := by
    rw [real_inner_comm]
    have : x 4 - x 0 = -(x 0 - x 4) := by abel
    rw [this, inner_neg_right] at h1
    linarith
  refine ⟨hRA, o06, ?_⟩
  have e : x 3 - x 4 = (x 3 - x 0) + (x 0 - x 4) := by abel
  rw [real_inner_comm, e, inner_add_right, hd, inner_add_right, inner_smul_right, inner_smul_right]
  rw [real_inner_comm] at o06
  have h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0 := h1
  rw [h4, h2, o06]; ring

/-- Generic corner step. -/
theorem k0corner_core (x : Fin 7 → ℝ³) (J M : Fin 7) (g : ℝ³) (hJ : J ≠ 4) (i0 : Fin 7) (hi0 : i0 ≠ 4 ∧ i0 ≠ J ∧ i0 ≠ M)
    (hef : ⟪x J - x 4, x M - x 4⟫ = 0) (heg : ⟪x J - x 4, g⟫ = 0) (hfg : ⟪x M - x 4, g⟫ = 0)
    (h : K0CCond x J M g) : IsRupert (univ.image x) := by
  obtain ⟨hD, hQ, hNj, q, hq⟩ := h
  refine Minimality.Split.Corner.corner_euclid x 4 J M _ _ g rfl rfl ?_ ?_ ?_ hef heg hfg hD hQ hNj ⟨q, hq⟩
  · intro he
    have := hNj 4 (Ne.symm hJ)
    simp [he] at this
  · intro hf
    simp [hf] at hq
  · intro hg
    have := hD i0 hi0.1 hi0.2.1 hi0.2.2
    simp [hg] at this

theorem k0corner_A (h3 : K0Orth3 x) (h : K0CornA x) : IsRupert (univ.image x) :=
  k0corner_core x 6 3 (x 0 - x 4) (by decide) 1 (by decide)
    ((real_inner_comm _ _).trans h3.2.2) ((real_inner_comm _ _).trans h3.2.1)
    ((real_inner_comm _ _).trans h3.1) h

theorem k0corner_B (h3 : K0Orth3 x) (h : K0CornB x) : IsRupert (univ.image x) :=
  k0corner_core x 0 6 (x 3 - x 4) (by decide) 1 (by decide)
    h3.2.1 h3.1 ((real_inner_comm _ _).trans h3.2.2) h

theorem k0corner_C (h3 : K0Orth3 x) (h : K0CornC x) : IsRupert (univ.image x) :=
  k0corner_core x 6 0 (x 3 - x 4) (by decide) 1 (by decide)
    ((real_inner_comm _ _).trans h3.2.1) ((real_inner_comm _ _).trans h3.2.2) h3.1 h

/-- One orientation: frame orthogonality and one of the three role assignments. -/
def K0CornerOne (x : Fin 7 → ℝ³) : Prop := K0Orth3 x ∧ (K0CornA x ∨ K0CornB x ∨ K0CornC x)

theorem k0cornerOne_rupert (h : K0CornerOne x) : IsRupert (univ.image x) := by
  obtain ⟨h3, h | h | h⟩ := h
  · exact k0corner_A h3 h
  · exact k0corner_B h3 h
  · exact k0corner_C h3 h

/-- The Corner Slide Lemma applies in the K0 frame of chord 64, or of chord 52 (the `pi24` mirror). -/
def K0CornerOK (x : Fin 7 → ℝ³) : Prop := K0CornerOne x ∨ K0CornerOne (x ∘ Sym.pi24)

theorem k0cornerOK_rupert (h : K0CornerOK x) : IsRupert (univ.image x) := by
  rcases h with h | h
  · exact k0cornerOne_rupert h
  · exact isRupert_of_comp_pi24 (k0cornerOne_rupert h)

/-! ### Open statement All44 -/

def Q45ResSTG44 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop := K0RestRA7 F s t ∧ ¬ K0CornerOK x

def Q45ResWG44 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ 1 < s + t ∧ x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) ∧ Q45ResSTG44 F s t

theorem q45ResSTG44_of_43 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (q : Q45ResSTG43 F s t) :
    IsRupert (univ.image x) ∨ Q45ResSTG44 F s t := by
  by_cases h : K0CornerOK x
  · exact Or.inl (k0cornerOK_rupert h)
  · exact Or.inr ⟨q, h⟩

theorem resW_dispatch_all44 {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x)
    (hR : Q45ResWAll28 F) : IsRupert (univ.image x) ∨ Q45ResWG44 F := by
  rcases resW_dispatch_all43 h hO hR with hr | ⟨s, t, hs, ht, hst, hd, hp⟩
  · exact Or.inl hr
  · rcases q45ResSTG44_of_43 hp with r | g
    · exact Or.inl r
    · exact Or.inr ⟨s, t, hs, ht, hst, hd, g⟩

def OpenSpecialAll44 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), Hole24 x F →
  ¬ H24K.SAT.OB1 x → Q45ResWAll28 F → Q45ResWG44 F → IsRupert (univ.image x)

theorem open24Rupert_of_split_All44 (h1 : OpenOB1) (h2 : OpenSpecialAll44) : Open24Rupert := by
  intro x fs hh hH
  by_cases hO : H24K.SAT.OB1 x
  · exact (h1 x _ hO (holeFull_of_hole24 hH)).elim
  rcases all28_or_rupert_of_hole hH hO with r | hr
  · exact r
  rcases resW_dispatch_all44 hH hO hr with r | g
  · exact r
  exact h2 x _ hH hO hr g

/-- Satisfiability: x4 = 0, x6 = e1, x3 = e2, x0 = e3 (role A) with four more points. -/
theorem k0cornA_sat : ∃ x : Fin 7 → ℝ³, K0Orth3 x ∧ K0CornA x := by
  refine ⟨![!₂[0, 0, 1], !₂[1/2, 1/2, 1], !₂[1/2, 1/4, 1], !₂[0, 1, 0], !₂[0, 0, 0], !₂[1/4, 2, 1],
    !₂[1, 0, 0]], ?_, ?_⟩
  · simp [K0Orth3, EuclideanSpace.inner_eq_star_dotProduct]
  · refine ⟨?_, ?_, ?_, ⟨5, ?_⟩⟩
    · intro i h4 h6 h3
      fin_cases i <;> simp_all [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three, EuclideanSpace.norm_sq_eq] <;> norm_num
    · intro i
      fin_cases i <;> simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three]
    · intro i hi
      fin_cases i <;> simp_all [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three, EuclideanSpace.norm_sq_eq] <;> norm_num
    · simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three, EuclideanSpace.norm_sq_eq]

end Minimality.T24.OSpec
