module
public import Minimality.FaceChordFac
public import Minimality.Sym24Transport
public import Minimality.SlideDS
public import Minimality.RimFromSigns
public import Minimality.Q45Signs

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Sym
open Minimality.RimFromSigns Minimality.T24.Q45

namespace Minimality.T24.Mer

/-! ### Small facts about `mer` -/

/-! ### Generic rim engine -/

/-- Decidable combinatorial certificate of a rim `r` on the face circle of facet `T` with chord
`r a → r (a + 1)` (an edge of `T` and of facet `tn a`): every other edge `i` is the ridge of facets
`tn i` (negative at the view) and `tp i` (positive); `sp i` contains `r i` but not `r (i + 1)`
(for `cross u (x (r (i + 1)) - x (r i)) ≠ 0`); every vertex other than the edge's endpoints that is
off `T` or on the rim is off edge `i` (off one of its two facets; off `T` for the chord). -/
abbrev RimCert {k : ℕ} [NeZero k] (T : Fin 9) (r : ZMod k → Fin 7) (a : ZMod k)
    (tn tp sp : ZMod k → Fin 9) : Prop :=
  Function.Injective r ∧
  (∀ i, i ≠ a → r i ∈ s0x_S24 (tn i) ∧ r (i + 1) ∈ s0x_S24 (tn i) ∧
      r i ∈ s0x_S24 (tp i) ∧ r (i + 1) ∈ s0x_S24 (tp i)) ∧
  (r a ∈ s0x_S24 T ∧ r (a + 1) ∈ s0x_S24 T ∧ r a ∈ s0x_S24 (tn a) ∧ r (a + 1) ∈ s0x_S24 (tn a)) ∧
  (∀ i, r i ∈ s0x_S24 (sp i) ∧ r (i + 1) ∉ s0x_S24 (sp i)) ∧
  (∀ i (y : Fin 7), y ≠ r i → y ≠ r (i + 1) → (y ∉ s0x_S24 T ∨ ∃ j, y = r j) →
    if i = a then y ∉ s0x_S24 T else (y ∉ s0x_S24 (tn i) ∨ y ∉ s0x_S24 (tp i)))

set_option synthInstance.maxSize 1024 in
instance {k : ℕ} [NeZero k] (T : Fin 9) (r : ZMod k → Fin 7) (a : ZMod k) (tn tp sp : ZMod k → Fin 9) :
    Decidable (RimCert T r a tn tp sp) := by
  unfold RimCert; infer_instance

/-- **Rim engine.**  At any view `u` on the face circle of `T`, the rim-edge facet signs, the chord
partner sign, `hmid`, the depth conditions and a Lemma-H far vertex give `FaceChordView F T`. -/
theorem faceChordView_of_rimCert {k : ℕ} [NeZero k] (hk : 3 ≤ k) {x : Fin 7 → ℝ³}
    (F : S0xFac 9 s0x_S24 x) (T : Fin 9) (u : ℝ³) (r : ZMod k → Fin 7) (a : ZMod k)
    (tn tp sp : ZMod k → Fin 9) (hcert : RimCert T r a tn tp sp)
    (hnu : ⟪F.N T, u⟫ = 0)
    (hsg : ∀ i, i ≠ a → ⟪F.N (tn i), u⟫ < 0 ∧ 0 < ⟪F.N (tp i), u⟫)
    (hca : ⟪F.N (tn a), u⟫ ≠ 0)
    (hmid : ∀ q ∈ s0x_S24 T, (∀ j, q ≠ r j) → ∃ s δ : ℝ, 0 < s ∧ s < 1 ∧ δ ≠ 0 ∧
      x q = x (r a) + s • (x (r (a + 1)) - x (r a)) + δ • u)
    (hinj : Function.Injective fun i => ⟪x (r i), u⟫)
    (hz : UniOrSep (fun i => x (r i)) u)
    (hfar : ∃ w, r w ∉ s0x_S24 T ∧
      (∀ m, m ≠ w → r m ∉ s0x_S24 T → F.f T (x (r w)) < F.f T (x (r m))) ∧
      (⟪F.N T, cross (x (r (a + 1)) - x (r a)) (x (r w) - x (r a))⟫ ≠ 0 ∨
        ⟪x (r w) - x (r a), x (r (a + 1)) - x (r a)⟫ < 0 ∨
        ⟪x (r w) - x (r (a + 1)), x (r a) - x (r (a + 1))⟫ < 0)) :
    FaceChordView F T := by
  rcases hcert with ⟨hr_inj, h_ridge, h_chord, h_sp, h_off⟩
  have h_edge : ∀ i : ZMod k, ∃ σ : ℝ, σ ≠ 0 ∧
      ∀ y : Fin 7, y ≠ r i → y ≠ r (i + 1) → (y ∉ s0x_S24 T ∨ ∃ j, y = r j) →
        0 < σ * det3 (x (r (i + 1)) - x (r i)) (x y - x (r i)) u := by
    intro i
    by_cases hia : i = a
    · subst hia
      have hcr : cross u (x (r (i + 1)) - x (r i)) ≠ 0 :=
        cross_ne_zero_of_facet_sign F (tn i) (r i) (r (i + 1))
          h_chord.2.2.1 h_chord.2.2.2 hca (sp i) (h_sp i).1 (h_sp i).2
      obtain ⟨σ, hσ_ne, hσ⟩ :=
        det3_sign_edgeOn F T (r i) (r (i + 1)) h_chord.1 h_chord.2.1 u hnu hcr
      refine ⟨σ, hσ_ne, fun y hy1 hy2 hyT => hσ y ?_⟩
      have := h_off i y hy1 hy2 hyT
      simpa using this
    · have hri := h_ridge i hia
      have hcr : cross u (x (r (i + 1)) - x (r i)) ≠ 0 :=
        cross_ne_zero_of_facet_sign F (tn i) (r i) (r (i + 1))
          hri.1 hri.2.1 (hsg i hia).1.ne (sp i) (h_sp i).1 (h_sp i).2
      obtain ⟨σ, hσ_ne, hσ⟩ :=
        det3_sign_ridge F (tn i) (tp i) (r i) (r (i + 1))
          ⟨hri.1, hri.2.2.1⟩ ⟨hri.2.1, hri.2.2.2⟩ u (hsg i hia) hcr
      refine ⟨σ, hσ_ne, fun y hy1 hy2 hyT => hσ y ?_⟩
      have := h_off i y hy1 hy2 hyT
      simpa [hia] using this
  choose σ hσ_ne hσ using h_edge
  have : Fact (1 < k) := ⟨by omega⟩
  have h1_ne : (1 : ZMod k) ≠ 0 := by
    intro h0
    have : (1 : ZMod k).val = (0 : ZMod k).val := congrArg ZMod.val h0
    rw [ZMod.val_one, ZMod.val_zero] at this
    exact one_ne_zero this
  have h2_ne : (2 : ZMod k) ≠ 0 := by
    intro h0
    have hval : ((2 : ℕ) : ZMod k).val = 0 := by simpa using congrArg ZMod.val h0
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hval
    omega
  have hlink : ∀ i : ZMod k, 0 < σ i * σ (i + 1) := by
    intro i
    have hne20 : r (i + 2) ≠ r i := fun heq => h2_ne (by
      have := hr_inj heq
      linear_combination this)
    have hne21 : r (i + 2) ≠ r (i + 1) := fun heq => h1_ne (by
      have := hr_inj heq
      linear_combination this)
    have hne01 : r i ≠ r (i + 1) := fun heq => h1_ne (by
      have := hr_inj heq
      linear_combination -this)
    have hne02 : r i ≠ r (i + 2) := hne20.symm
    have h1 := hσ i (r (i + 2)) hne20 hne21 (Or.inr ⟨i + 2, rfl⟩)
    have h2 := hσ (i + 1) (r i) hne01 (by rw [add_assoc, show (1 : ZMod k) + 1 = 2 by ring]; exact hne02) (Or.inr ⟨i, rfl⟩)
    have hcyc_tri : det3 (x (r (i + 1)) - x (r i)) (x (r (i + 2)) - x (r i)) u =
        det3 (x (r (i + 2)) - x (r (i + 1))) (x (r i) - x (r (i + 1))) u := by
      simpa [add_assoc] using det3_cycle_triangle (x (r i)) (x (r (i + 1))) (x (r (i + 2))) u
    rw [hcyc_tri] at h1
    rw [show i + 1 + 1 = i + 2 by ring] at h2
    exact sign_prod h1 h2
  have hchain : ∀ n : ℕ, 0 < σ 0 * σ (n : ZMod k) := by
    intro n
    induction n with
    | zero => simpa using mul_self_pos.mpr (hσ_ne 0)
    | succ n ih =>
      rw [Nat.cast_succ]
      exact sign_transfer ih (hlink (n : ZMod k))
  have h0_all : ∀ i : ZMod k, 0 < σ 0 * σ i := fun i => by
    have := hchain i.val
    simpa [ZMod.natCast_zmod_val] using this
  obtain ⟨w, hwS, hwfar, hwoff⟩ := hfar
  refine ⟨u, k, inferInstance, r, a, w, σ 0, hnu, hk, h_chord.1, h_chord.2.1, hσ_ne 0,
    ?_, ?_, hmid, hinj, hz, hwS, hwfar, hwoff⟩
  · intro i j hji hji1
    have hne1 : r j ≠ r i := fun heq => hji (hr_inj heq)
    have hne2 : r j ≠ r (i + 1) := fun heq => hji1 (hr_inj heq)
    exact sign_transfer (h0_all i) (hσ i (r j) hne1 hne2 (Or.inr ⟨j, rfl⟩))
  · intro q hqS hqr i
    exact sign_transfer (h0_all i) (hσ i q (hqr i) (hqr (i + 1)) (Or.inl hqS))

/-! ### Chord middles -/

/-! ### 4-rim level-chord engine -/

/-! ### Rim and edge tables for C1-C5 -/

/-! ### Meridian cases C2-C5 and mirrors -/

end Minimality.T24.Mer
