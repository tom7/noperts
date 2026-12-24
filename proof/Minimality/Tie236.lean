module

public import Minimality.U36g
public import Minimality.Wire60
public import Minimality.B17S5

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.T24.Kenobi Minimality.B17 Minimality.LCCell Minimality.TailK2Close Minimality.T24.Corner
open Minimality.H24K.SAT (OB1)

namespace Minimality.Tie236

variable {x : Fin 7 → ℝ³}

/-! ## abstract layer: keys `(depth rank, level-2 flag, level-3 bit)` -/

def lexLtN (a b : ℕ × ℕ × ℕ) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.2.2 < b.2.2)))

/-- depth class of a rim vertex: `2, 6 -> 0 (P)`, `0 -> 1 (O)`, `4 -> 2 (R)`, `5 -> 3 (S)`. -/
def clsF (v : Fin 7) : Fin 4 := if v = 2 ∨ v = 6 then 0 else if v = 0 then 1 else if v = 4 then 2 else 3
/-- level-2 flag: `0` on facet 7 (vertices `2, 6`), `1` off it. -/
def flF (v : Fin 7) : ℕ := if v = 2 ∨ v = 6 then 0 else 1
/-- level-3 bit separating `2` from `6`. -/
def slF (σ : Fin 2) (v : Fin 7) : ℕ := if v = 2 then σ.val else if v = 6 then 1 - σ.val else 0

def keyF (g : Fin 4 → Fin 4) (σ : Fin 2) (v : Fin 7) : ℕ × ℕ × ℕ := ((g (clsF v)).val, flF v, slF σ v)

def prsC (k : ℕ) [NeZero k] (c : ZMod k → Fin 7) (K : Fin 7 → ℕ × ℕ × ℕ) : List (ℕ × ℕ) :=
  (((List.range k).flatMap fun i => (List.range k).map fun j => (i, j))).filter
    fun p => lexLtN (K (c (p.1 : ZMod k))) (K (c (p.2 : ZMod k)))

def c5 : ZMod 5 → Fin 7 := ![2, 6, 4, 0, 5]
def c4a : ZMod 4 → Fin 7 := ![2, 6, 0, 5]
def c4b : ZMod 4 → Fin 7 := ![2, 6, 4, 0]

theorem c5_inj : Function.Injective c5 := by decide
theorem c4a_inj : Function.Injective c4a := by decide
theorem c4b_inj : Function.Injective c4b := by decide

/-- the rim vertices -/
def InRim (u : Fin 7) : Prop := u = 2 ∨ u = 6 ∨ u = 0 ∨ u = 4 ∨ u = 5
instance : DecidablePred InRim := fun u => by unfold InRim; infer_instance

def AltA (g : Fin 4 → Fin 4) : Prop := (max (g 2) (g 3) < min (g 0) (g 1)) ∨ (max (g 0) (g 1) < min (g 2) (g 3))
def I3A (g : Fin 4 → Fin 4) : Prop := g 1 ≤ g 0 → g 2 < g 0 ∧ g 3 < g 0
def I4A (g : Fin 4 → Fin 4) : Prop := g 0 < g 1 → min (g 2) (g 3) < g 1
def ExcA (g : Fin 4 → Fin 4) : Prop := g 1 < g 0 ∧ g 2 ≤ g 1 ∧ g 3 ≤ g 1 ∧ (g 2 = g 1 ∨ g 3 = g 1)

instance (g : Fin 4 → Fin 4) : Decidable (AltA g) := by unfold AltA; infer_instance
instance (g : Fin 4 → Fin 4) : Decidable (I3A g) := by unfold I3A; infer_instance
instance (g : Fin 4 → Fin 4) : Decidable (I4A g) := by unfold I4A; infer_instance
instance (g : Fin 4 → Fin 4) : Decidable (ExcA g) := by unfold ExcA; infer_instance

private theorem good5 : ∀ g : Fin 4 → Fin 4, ¬ AltA g → I3A g → I4A g → ¬ ExcA g →
    pairsRU 5 (prsC 5 c5 (keyF g 0)) = true ∨ pairsRU 5 (prsC 5 c5 (keyF g 1)) = true := by
  decide +kernel

private theorem good4a : ∀ g : Fin 4 → Fin 4,
    pairsRU 4 (prsC 4 c4a (keyF g 0)) = true ∨ pairsRU 4 (prsC 4 c4a (keyF g 1)) = true := by
  decide +kernel

private theorem good4b : ∀ g : Fin 4 → Fin 4,
    pairsRU 4 (prsC 4 c4b (keyF g 0)) = true ∨ pairsRU 4 (prsC 4 c4b (keyF g 1)) = true := by
  decide +kernel

/-- ranks of four reals -/
private theorem rank_exists (D : Fin 4 → ℝ) : ∃ g : Fin 4 → Fin 4, ∀ i j, D i < D j ↔ g i < g j := by
  classical
  have hc : ∀ i : Fin 4, (Finset.univ.filter fun j => D j < D i).card < 4 := by
    intro i
    have : (Finset.univ.filter fun j => D j < D i) ⊆ Finset.univ.erase i := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      rintro rfl; exact lt_irrefl _ hj
    calc _ ≤ (Finset.univ.erase i).card := Finset.card_le_card this
      _ = 3 := by simp
      _ < 4 := by norm_num
  refine ⟨fun i => ⟨(Finset.univ.filter fun j => D j < D i).card, hc i⟩, fun i j => ?_⟩
  simp only [Fin.mk_lt_mk]
  constructor
  · intro h
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hk.trans h
    · intro he
      have : i ∈ (Finset.univ.filter fun k => D k < D j) := by simp [h]
      rw [← he] at this
      simp at this
  · intro h
    by_contra hn
    push Not at hn
    have : (Finset.univ.filter fun k => D k < D j) ⊆ (Finset.univ.filter fun k => D k < D i) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact lt_of_lt_of_le hk hn
    exact absurd (Finset.card_le_card this) (not_le.2 h)

/-! ## the view data and soundness of the keys -/

/-- the semantic facts of the view triple `(b, d, e)`. -/
structure ViewData (x : Fin 7 → ℝ³) (b d e : ℝ³) (g : Fin 4 → Fin 4) (σ : Fin 2) : Prop where
  tie26 : ⟪x 2, b⟫ = ⟪x 6, b⟫
  l2eq : ⟪x 2, d⟫ = ⟪x 6, d⟫
  l2lt : ∀ w : Fin 7, (w = 0 ∨ w = 4 ∨ w = 5) → ⟪x 2, d⟫ < ⟪x w, d⟫
  l3a : σ = 0 → ⟪x 2, e⟫ < ⟪x 6, e⟫
  l3b : σ = 1 → ⟪x 6, e⟫ < ⟪x 2, e⟫
  rank : ∀ i j : Fin 4, ![⟪x 2, b⟫, ⟪x 0, b⟫, ⟪x 4, b⟫, ⟪x 5, b⟫] i < ![⟪x 2, b⟫, ⟪x 0, b⟫, ⟪x 4, b⟫, ⟪x 5, b⟫] j ↔ g i < g j

private theorem ViewData.dep {b d e : ℝ³} {g : Fin 4 → Fin 4} {σ : Fin 2} (H : ViewData x b d e g σ) (u : Fin 7)
    (hu : InRim u) : ⟪x u, b⟫ = ![⟪x 2, b⟫, ⟪x 0, b⟫, ⟪x 4, b⟫, ⟪x 5, b⟫] (clsF u) := by
  rcases hu with rfl | rfl | rfl | rfl | rfl
  · rw [show clsF 2 = 0 by decide]; rfl
  · rw [show clsF 6 = 0 by decide]; exact H.tie26.symm
  · rw [show clsF 0 = 1 by decide]; rfl
  · rw [show clsF 4 = 2 by decide]; rfl
  · rw [show clsF 5 = 3 by decide]; rfl

private theorem decl_a : ∀ u v : Fin 7, flF u < flF v → (u = 2 ∨ u = 6) ∧ (v = 0 ∨ v = 4 ∨ v = 5 ∨ v = 1 ∨ v = 3) := by
  decide

private theorem decl_b : ∀ (σ : Fin 2) (u v : Fin 7), InRim u → InRim v → flF u = flF v → slF σ u < slF σ v →
    (σ = 0 ∧ u = 2 ∧ v = 6) ∨ (σ = 1 ∧ u = 6 ∧ v = 2) := by
  decide

theorem sound {b d e : ℝ³} {g : Fin 4 → Fin 4} {σ : Fin 2} (H : ViewData x b d e g σ) (u v : Fin 7)
    (hu : InRim u) (hv : InRim v) (h : lexLtN (keyF g σ u) (keyF g σ v) = true) : LL x b d e u v := by
  unfold lexLtN keyF at h
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h
  have hru := H.dep u hu
  have hrv := H.dep v hv
  rcases h with h | ⟨h0, h | ⟨h1, h2⟩⟩
  · -- depth strict
    have := (H.rank (clsF u) (clsF v)).2 (Fin.lt_def.2 h)
    exact ll_of_lt (by rw [hru, hrv]; exact this)
  · -- level 2
    have h0' : g (clsF u) = g (clsF v) := Fin.ext h0
    obtain ⟨hu2, hv2⟩ := decl_a u v h
    have hle : ⟪x u, b⟫ ≤ ⟪x v, b⟫ := by
      rw [hru, hrv]
      by_contra hn
      push Not at hn
      have := (H.rank (clsF v) (clsF u)).1 hn
      rw [h0'] at this
      exact lt_irrefl _ this
    have hvw : v = 0 ∨ v = 4 ∨ v = 5 := by
      rcases hv2 with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact absurd hv (by subst h; decide)
      · exact absurd hv (by subst h; decide)
    have hl : ⟪x u, d⟫ < ⟪x v, d⟫ := by
      rcases hu2 with rfl | rfl
      · exact H.l2lt v hvw
      · rw [← H.l2eq]; exact H.l2lt v hvw
    exact ll_of_le_tie hle hl
  · -- level 3
    have h0' : g (clsF u) = g (clsF v) := Fin.ext h0
    have hf : flF u = flF v := h1
    have hd := decl_b σ u v hu hv hf h2
    have htie : ⟪x 2, b⟫ = ⟪x 6, b⟫ := H.tie26
    have hl2 := H.l2eq
    rcases hd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact Or.inr ⟨by simpa [sub_eq_zero] using htie.symm, Or.inr ⟨by simpa [sub_eq_zero] using hl2.symm,
        by simpa using H.l3a rfl⟩⟩
    · exact Or.inr ⟨by simpa [sub_eq_zero] using htie, Or.inr ⟨by simpa [sub_eq_zero] using hl2,
        by simpa using H.l3b rfl⟩⟩

/-! ## the generic closer on a rim -/

theorem core_close {k : ℕ} [NeZero k] (F : S0xFac 9 s0x_S24 x) (c : ZMod k → Fin 7) (hk : 4 ≤ k)
    (hinj : Function.Injective c) (hrim : ∀ i, InRim (c i)) (U Dn : Finset (Fin 9))
    (hcyc : S0xCycUD s0x_S24 c U Dn) (b d e : ℝ³) (g : Fin 4 → Fin 4) (σ : Fin 2)
    (H : ViewData x b d e g σ)
    (hU : ∀ t ∈ U, LexPos3 ⟪F.N t, b⟫ ⟪F.N t, d⟫ ⟪F.N t, e⟫)
    (hD : ∀ t ∈ Dn, LexPos3 (-⟪F.N t, b⟫) (-⟪F.N t, d⟫) (-⟪F.N t, e⟫))
    (hok : pairsRU k (prsC k c (keyF g σ)) = true) : Gen.LexAny F := by
  refine gen_closer F c hk hinj U Dn hcyc b d e hU hD (prsC k c (keyF g σ)) (fun p hp => ?_) hok
  unfold prsC at hp
  rw [List.mem_filter] at hp
  exact sound H _ _ (hrim _) (hrim _) hp.2

/-! ## geometry at `V236` -/

noncomputable abbrev Vv (x : Fin 7 → ℝ³) : ℝ³ := footVec (x 2) (x 6) (x 3)

/-- the level-3 vector: `σ = 0` puts `2` below `6`. -/
def eσ (x : Fin 7 → ℝ³) (σ : Fin 2) : ℝ³ := if σ = 0 then x 6 - x 2 else x 2 - x 6

theorem n7_V (F : S0xFac 9 s0x_S24 x) : ⟪F.N 7, Vv x⟫ = 0 := by
  rw [U36f.inner_V236, F.zero 7 2 (by decide), F.zero 7 3 (by decide), F.zero 7 6 (by decide)]
  ring

private theorem l2_gt (F : S0xFac 9 s0x_S24 x) (w : Fin 7) (hw : w ∉ s0x_S24 7) :
    ⟪x 2, -F.N 7⟫ < ⟪x w, -F.N 7⟫ := by
  have h := F.inner_sub 7 w 2
  rw [F.zero 7 2 (by decide), inner_sub_right] at h
  have h2 := F.neg 7 w hw
  rw [inner_neg_right, inner_neg_right, real_inner_comm (F.N 7) (x 2), real_inner_comm (F.N 7) (x w)]
  linarith

theorem l2_eq (F : S0xFac 9 s0x_S24 x) : ⟪x 2, -F.N 7⟫ = ⟪x 6, -F.N 7⟫ := by
  have h := F.inner_sub 7 6 2
  rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide), inner_sub_right] at h
  rw [inner_neg_right, inner_neg_right, real_inner_comm (F.N 7) (x 2), real_inner_comm (F.N 7) (x 6)]
  linarith

theorem n7_pos (F : S0xFac 9 s0x_S24 x) : 0 < -⟪F.N 7, -F.N 7⟫ := by
  have h := l2_gt F 0 (by decide)
  have h2 := F.inner_sub 7 0 2
  rw [F.zero 7 2 (by decide)] at h2
  have h3 := F.neg 7 0 (by decide)
  have hne : F.N 7 ≠ 0 := by
    intro h0
    rw [h0, inner_zero_left] at h2
    linarith
  rw [inner_neg_right, neg_neg]
  exact real_inner_self_pos.2 hne

private theorem viewV (F : S0xFac 9 s0x_S24 x) (σ : Fin 2) (g : Fin 4 → Fin 4)
    (hg : ∀ i j : Fin 4, ![⟪x 2, Vv x⟫, ⟪x 0, Vv x⟫, ⟪x 4, Vv x⟫, ⟪x 5, Vv x⟫] i <
      ![⟪x 2, Vv x⟫, ⟪x 0, Vv x⟫, ⟪x 4, Vv x⟫, ⟪x 5, Vv x⟫] j ↔ g i < g j) :
    ViewData x (Vv x) (-F.N 7) (eσ x σ) g σ := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  have hpos : 0 < ⟪x 6 - x 2, x 6 - x 2⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  have key : ⟪x 2, x 6 - x 2⟫ < ⟪x 6, x 6 - x 2⟫ := by
    have := inner_sub_left (𝕜 := ℝ) (x 6) (x 2) (x 6 - x 2)
    linarith
  refine ⟨footVec_tie (hx.ne (by decide)), l2_eq F, ?_, ?_, ?_, hg⟩
  · intro w hw
    exact l2_gt F w (by rcases hw with rfl | rfl | rfl <;> decide)
  · intro h
    simp only [eσ, h, ite_true]
    exact key
  · intro h
    have h' : σ ≠ 0 := by rw [h]; decide
    simp only [eσ, h', ite_false]
    have := inner_sub_left (𝕜 := ℝ) (x 6) (x 2) (x 2 - x 6)
    have e2 : x 2 - x 6 = -(x 6 - x 2) := by abel
    rw [e2, inner_neg_right, inner_neg_right]
    linarith

/-! ## transfer of the real depth hypotheses to ranks -/

def I3 (x : Fin 7 → ℝ³) : Prop :=
  ⟪x 0, Vv x⟫ ≤ ⟪x 2, Vv x⟫ → ⟪x 4, Vv x⟫ < ⟪x 2, Vv x⟫ ∧ ⟪x 5, Vv x⟫ < ⟪x 2, Vv x⟫
def I4 (x : Fin 7 → ℝ³) : Prop :=
  ⟪x 2, Vv x⟫ < ⟪x 0, Vv x⟫ → min ⟪x 4, Vv x⟫ ⟪x 5, Vv x⟫ < ⟪x 0, Vv x⟫
def Exc (x : Fin 7 → ℝ³) : Prop :=
  ⟪x 0, Vv x⟫ < ⟪x 2, Vv x⟫ ∧ ⟪x 4, Vv x⟫ ≤ ⟪x 0, Vv x⟫ ∧ ⟪x 5, Vv x⟫ ≤ ⟪x 0, Vv x⟫ ∧
    (⟪x 4, Vv x⟫ = ⟪x 0, Vv x⟫ ∨ ⟪x 5, Vv x⟫ = ⟪x 0, Vv x⟫)

private theorem transfer {P O R S : ℝ} {g : Fin 4 → Fin 4} (hg : ∀ i j : Fin 4, ![P, O, R, S] i < ![P, O, R, S] j ↔ g i < g j)
    (hA : ¬ (max R S < min P O ∨ max P O < min R S))
    (h3 : O ≤ P → R < P ∧ S < P) (h4 : P < O → min R S < O)
    (hE : ¬ (O < P ∧ R ≤ O ∧ S ≤ O ∧ (R = O ∨ S = O))) :
    ¬ AltA g ∧ I3A g ∧ I4A g ∧ ¬ ExcA g := by
  have g01 : P < O ↔ g 0 < g 1 := hg 0 1
  have g10 : O < P ↔ g 1 < g 0 := hg 1 0
  have g20 : R < P ↔ g 2 < g 0 := hg 2 0
  have g30 : S < P ↔ g 3 < g 0 := hg 3 0
  have g21 : R < O ↔ g 2 < g 1 := hg 2 1
  have g31 : S < O ↔ g 3 < g 1 := hg 3 1
  have g02 : P < R ↔ g 0 < g 2 := hg 0 2
  have g03 : P < S ↔ g 0 < g 3 := hg 0 3
  have g12 : O < R ↔ g 1 < g 2 := hg 1 2
  have g13 : O < S ↔ g 1 < g 3 := hg 1 3
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (h | h)
    · apply hA; left
      simp only [max_lt_iff, lt_min_iff] at h ⊢
      obtain ⟨⟨a, b⟩, c, d⟩ := h
      exact ⟨⟨g20.2 a, g30.2 b⟩, g21.2 c, g31.2 d⟩
    · apply hA; right
      simp only [max_lt_iff, lt_min_iff] at h ⊢
      obtain ⟨⟨a, b⟩, c, d⟩ := h
      exact ⟨⟨g02.2 a, g12.2 b⟩, g03.2 c, g13.2 d⟩
  · intro h
    have hO : O ≤ P := by
      by_contra hn
      push Not at hn
      exact absurd (g01.1 hn) (not_lt.2 h)
    obtain ⟨a, b⟩ := h3 hO
    exact ⟨g20.1 a, g30.1 b⟩
  · intro h
    have := h4 (g01.2 h)
    rcases min_lt_iff.1 this with h' | h'
    · exact min_lt_iff.2 (Or.inl (g21.1 h'))
    · exact min_lt_iff.2 (Or.inr (g31.1 h'))
  · rintro ⟨a, b, c, d⟩
    apply hE
    have hR : R ≤ O := by
      by_contra hn
      push Not at hn
      exact absurd (g12.1 hn) (not_lt.2 b)
    have hS : S ≤ O := by
      by_contra hn
      push Not at hn
      exact absurd (g13.1 hn) (not_lt.2 c)
    refine ⟨g10.2 a, hR, hS, ?_⟩
    rcases d with d | d
    · left
      refine le_antisymm hR ?_
      by_contra hn
      push Not at hn
      exact absurd (g21.1 hn) (by rw [d]; exact lt_irrefl _)
    · right
      refine le_antisymm hS ?_
      by_contra hn
      push Not at hn
      exact absurd (g31.1 hn) (by rw [d]; exact lt_irrefl _)

/-! ## the closers -/

private theorem facU_of (F : S0xFac 9 s0x_S24 x) (U : Finset (Fin 9)) (b d e : ℝ³) (h : ∀ t ∈ U, 0 < ⟪F.N t, b⟫) :
    ∀ t ∈ U, LexPos3 ⟪F.N t, b⟫ ⟪F.N t, d⟫ ⟪F.N t, e⟫ := fun t ht => lp_pos (h t ht)

private theorem facD_of (F : S0xFac 9 s0x_S24 x) (Dn : Finset (Fin 9)) (b d e : ℝ³)
    (h : ∀ t ∈ Dn, t ≠ 7 → ⟪F.N t, b⟫ < 0) (h7 : -⟪F.N 7, b⟫ = 0) (h7' : 0 < -⟪F.N 7, d⟫) :
    ∀ t ∈ Dn, LexPos3 (-⟪F.N t, b⟫) (-⟪F.N t, d⟫) (-⟪F.N t, e⟫) := by
  intro t ht
  by_cases h' : t = 7
  · subst h'; exact lp_tie h7 h7'
  · exact lp_neg (h t ht h')

theorem q4_lex (F : S0xFac 9 s0x_S24 x) (hS : U36g.Sig6 F) (h2 : 0 < ⟪F.N 2, Vv x⟫) (h4 : 0 < ⟪F.N 4, Vv x⟫)
    (hA : ¬ U36g.Alt236 x) (hI3 : I3 x) (hI4 : I4 x) (hE : ¬ Exc x) : Gen.LexAny F := by
  obtain ⟨s0, s1, s5, s3, s6, s8⟩ := hS
  obtain ⟨g, hg⟩ := rank_exists ![⟪x 2, Vv x⟫, ⟪x 0, Vv x⟫, ⟪x 4, Vv x⟫, ⟪x 5, Vv x⟫]
  have hx := Minimality.H24.SAT.inj_of_fac F
  have e26 : ⟪x 2, Vv x⟫ = ⟪x 6, Vv x⟫ := footVec_tie (hx.ne (by decide))
  obtain ⟨a1, a2, a3, a4⟩ := transfer hg (by rw [e26]; exact hA) hI3 hI4 hE
  have hcyc : S0xCycUD s0x_S24 c5 {0, 1, 2, 4, 5} {3, 6, 7, 8} := by decide +kernel
  rcases good5 g a1 a2 a3 a4 with hok | hok
  · exact core_close F c5 (by norm_num) c5_inj (by decide) _ _ hcyc _ _ _ g 0 (viewV F 0 g hg)
      (facU_of F _ _ _ _ (by intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl | rfl | rfl | rfl <;> assumption))
      (facD_of F _ _ _ _ (by intro t ht h7; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl | rfl | rfl <;> first | exact absurd rfl h7 | assumption) (by rw [n7_V F]; simp) (n7_pos F)) hok
  · exact core_close F c5 (by norm_num) c5_inj (by decide) _ _ hcyc _ _ _ g 1 (viewV F 1 g hg)
      (facU_of F _ _ _ _ (by intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl | rfl | rfl | rfl <;> assumption))
      (facD_of F _ _ _ _ (by intro t ht h7; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl | rfl | rfl <;> first | exact absurd rfl h7 | assumption) (by rw [n7_V F]; simp) (n7_pos F)) hok

theorem q2_lex (F : S0xFac 9 s0x_S24 x) (hS : U36g.Sig6 F) (h2 : 0 < ⟪F.N 2, Vv x⟫) (h4 : ⟪F.N 4, Vv x⟫ < 0) :
    Gen.LexAny F := by
  obtain ⟨s0, s1, s5, s3, s6, s8⟩ := hS
  obtain ⟨g, hg⟩ := rank_exists ![⟪x 2, Vv x⟫, ⟪x 0, Vv x⟫, ⟪x 4, Vv x⟫, ⟪x 5, Vv x⟫]
  have hcyc : S0xCycUD s0x_S24 c4a {0, 1, 2, 5} {3, 4, 6, 7, 8} := by decide +kernel
  rcases good4a g with hok | hok
  · exact core_close F c4a (by norm_num) c4a_inj (by decide) _ _ hcyc _ _ _ g 0 (viewV F 0 g hg)
      (facU_of F _ _ _ _ (by intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl | rfl | rfl <;> assumption))
      (facD_of F _ _ _ _ (by intro t ht h7; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl h7 | assumption) (by rw [n7_V F]; simp) (n7_pos F)) hok
  · exact core_close F c4a (by norm_num) c4a_inj (by decide) _ _ hcyc _ _ _ g 1 (viewV F 1 g hg)
      (facU_of F _ _ _ _ (by intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl | rfl | rfl <;> assumption))
      (facD_of F _ _ _ _ (by intro t ht h7; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl h7 | assumption) (by rw [n7_V F]; simp) (n7_pos F)) hok

theorem q3_lex (F : S0xFac 9 s0x_S24 x) (hS : U36g.Sig6 F) (h2 : ⟪F.N 2, Vv x⟫ < 0) (h4 : 0 < ⟪F.N 4, Vv x⟫) :
    Gen.LexAny F := by
  obtain ⟨s0, s1, s5, s3, s6, s8⟩ := hS
  obtain ⟨g, hg⟩ := rank_exists ![⟪x 2, Vv x⟫, ⟪x 0, Vv x⟫, ⟪x 4, Vv x⟫, ⟪x 5, Vv x⟫]
  have hcyc : S0xCycUD s0x_S24 c4b {0, 1, 4, 5} {2, 3, 6, 7, 8} := by decide +kernel
  rcases good4b g with hok | hok
  · exact core_close F c4b (by norm_num) c4b_inj (by decide) _ _ hcyc _ _ _ g 0 (viewV F 0 g hg)
      (facU_of F _ _ _ _ (by intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl | rfl | rfl <;> assumption))
      (facD_of F _ _ _ _ (by intro t ht h7; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl h7 | assumption) (by rw [n7_V F]; simp) (n7_pos F)) hok
  · exact core_close F c4b (by norm_num) c4b_inj (by decide) _ _ hcyc _ _ _ g 1 (viewV F 1 g hg)
      (facU_of F _ _ _ _ (by intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl | rfl | rfl <;> assumption))
      (facD_of F _ _ _ _ (by intro t ht h7; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl h7 | assumption) (by rw [n7_V F]; simp) (n7_pos F)) hok

/-! ## the depth inequalities (3), (4) of Astra A24 sec. 2 -/

private theorem i3_core {zz O P z3 R p q r α β γ f1 f0 : ℝ}
    (hD : z3 < P) (hz3 : z3 - zz = p * (O - zz) + (q + r) * (P - zz))
    (hR : R - zz = α * (O - zz) + (β + γ) * (P - zz))
    (hp : 0 < p) (hα : 0 < α) (hs1 : 1 < α + β + γ) (hf1 : f1 < 0)
    (hf3 : 0 = f1 + p * (f0 - f1) + q * (0 - f1) + r * (0 - f1))
    (hsup : f1 + α * (f0 - f1) + β * (0 - f1) + γ * (0 - f1) < 0) (hOP : O ≤ P) : R < P := by
  have hDe : P - z3 = p * (zz - O) + (q + r - 1) * (zz - P) := by linear_combination (-1) * hz3
  have hPR : P - R = α * (zz - O) + (β + γ - 1) * (zz - P) := by linear_combination (-1) * hR
  have e : p * (f1 + α * (f0 - f1) + β * (0 - f1) + γ * (0 - f1)) =
      f1 * (p * (1 - β - γ) + α * (q + r - 1)) := by linear_combination (-α) * hf3
  have K : 0 < p * (1 - β - γ) + α * (q + r - 1) := by
    by_contra hn
    push Not at hn
    have h1 : 0 ≤ f1 * (p * (1 - β - γ) + α * (q + r - 1)) := mul_nonneg_of_nonpos_of_nonpos hf1.le hn
    have h2 : p * (f1 + α * (f0 - f1) + β * (0 - f1) + γ * (0 - f1)) < 0 := mul_neg_of_pos_of_neg hp hsup
    linarith
  have hlh : zz - P ≤ zz - O := by linarith
  have hDpos : 0 < p * (zz - O) + (q + r - 1) * (zz - P) := by rw [← hDe]; linarith
  suffices 0 < α * (zz - O) + (β + γ - 1) * (zz - P) by linarith
  rcases lt_or_ge (zz - P) 0 with hh | hh
  · -- h < 0
    have h1 : 0 < (α * (q + r - 1) - p * (β + γ - 1)) * (-(zz - P)) := mul_pos (by linarith) (by linarith)
    have h2 : 0 < p * (α * (zz - O) + (β + γ - 1) * (zz - P)) := by linarith only [mul_pos hα hDpos, h1, hα, hDpos]
    exact pos_of_mul_pos_right h2 hp.le |>.trans_le' le_rfl
  · have a1 : 0 ≤ α * ((zz - O) - (zz - P)) := mul_nonneg hα.le (by linarith)
    have a2 : 0 ≤ (α + β + γ - 1) * (zz - P) := mul_nonneg (by linarith) hh
    by_contra hn
    push Not at hn
    have b1 : α * ((zz - O) - (zz - P)) = 0 := by linarith only [a1, a2, hn]
    have b2 : (α + β + γ - 1) * (zz - P) = 0 := by linarith only [a2, a1, hn]
    have hh0 : zz - P = 0 := by
      rcases mul_eq_zero.1 b2 with h | h
      · linarith
      · exact h
    have hl : (zz - O) - (zz - P) = 0 := by
      rcases mul_eq_zero.1 b1 with h | h
      · linarith
      · exact h
    have : p * (zz - O) + (q + r - 1) * (zz - P) = 0 := by
      have : zz - O = 0 := by linarith
      rw [this, hh0]; ring
    linarith

private theorem frame_z (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    ⟪x v, Vv x⟫ - ⟪x 1, Vv x⟫ = oblX0 x v * (⟪x 0, Vv x⟫ - ⟪x 1, Vv x⟫) +
      oblX2 x v * (⟪x 2, Vv x⟫ - ⟪x 1, Vv x⟫) + oblX6 x v * (⟪x 6, Vv x⟫ - ⟪x 1, Vv x⟫) := by
  have h := congrArg (fun y => ⟪y, Vv x⟫) (Cell2LC.hrep x F v)
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left] at h
  linarith

theorem z3_lt (F : S0xFac 9 s0x_S24 x) (hS : U36g.Sig6 F) : ⟪x 3, Vv x⟫ < ⟪x 2, Vv x⟫ := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  have e26 : ⟪x 2, Vv x⟫ = ⟪x 6, Vv x⟫ := footVec_tie (hx.ne (by decide))
  have hV : Vv x ≠ 0 := by
    intro h0
    have := hS.2.2.2.1
    change ⟪F.N 3, Vv x⟫ < 0 at this
    rw [h0, inner_zero_right] at this
    exact lt_irrefl _ this
  have hp := real_inner_self_pos.2 hV
  have h1 : Vv x = (x 2 - x 3) - footLam (x 2) (x 6) (x 3) • (x 2 - x 6) := footVec_eq _ _ _
  have h2 : ⟪x 2 - x 6, Vv x⟫ = 0 := by rw [inner_sub_left]; linarith
  have h3 := congrArg (fun y => ⟪y, Vv x⟫) h1
  simp only [inner_sub_left, real_inner_smul_left, h2, mul_zero, sub_zero] at h3
  linarith

private theorem ineq3_v (F : S0xFac 9 s0x_S24 x) (hS : U36g.Sig6 F) (v : Fin 7) (hv7 : v ∉ s0x_S24 7)
    (hv3 : v ∈ s0x_S24 3) (h0 : v ∉ ({1, 2, 6} : Finset (Fin 7))) (h2 : v ∉ ({0, 1, 6} : Finset (Fin 7)))
    (h6 : v ∉ ({0, 1, 2} : Finset (Fin 7))) (hOP : ⟪x 0, Vv x⟫ ≤ ⟪x 2, Vv x⟫) :
    ⟪x v, Vv x⟫ < ⟪x 2, Vv x⟫ := by
  have T := T24.M4.type24OfFac F
  have hx := Minimality.H24.SAT.inj_of_fac F
  have e26 : ⟪x 2, Vv x⟫ = ⟪x 6, Vv x⟫ := footVec_tie (hx.ne (by decide))
  have hz3 := frame_z F 3
  have hzv := frame_z F v
  rw [← e26] at hz3 hzv
  have l7 := lcFval F 7 3
  have l7v := lcFval F 7 v
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at l7
  have hsup := F.neg 7 v hv7
  rw [l7v, F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at hsup
  have hf1 := F.neg 7 1 (by decide)
  have l3v := lcFval F 3 v
  rw [F.zero 3 v hv3, F.zero 3 0 (by decide)] at l3v
  have f31 := F.neg 3 1 (by decide)
  have f32 := F.neg 3 2 (by decide)
  have f36 := F.neg 3 6 (by decide)
  have hp : 0 < oblX0 x 3 := T.X0_pos (by decide)
  have hα : 0 < oblX0 x v := T.X0_pos h0
  have hβ : 0 < oblX2 x v := T.X2_pos h2
  have hγ : 0 < oblX6 x v := T.X6_pos h6
  have hs1 : 1 < oblX0 x v + oblX2 x v + oblX6 x v := by
    by_contra hle
    push Not at hle
    have a1 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hle) f31.le
    linarith only [mul_pos hβ (neg_pos.2 f32), mul_pos hγ (neg_pos.2 f36), l3v, a1, hβ, f32, hγ,
      f36]
  have hz3' : ⟪x 3, Vv x⟫ - ⟪x 1, Vv x⟫ = oblX0 x 3 * (⟪x 0, Vv x⟫ - ⟪x 1, Vv x⟫) +
      (oblX2 x 3 + oblX6 x 3) * (⟪x 2, Vv x⟫ - ⟪x 1, Vv x⟫) := by linear_combination hz3
  have hzv' : ⟪x v, Vv x⟫ - ⟪x 1, Vv x⟫ = oblX0 x v * (⟪x 0, Vv x⟫ - ⟪x 1, Vv x⟫) +
      (oblX2 x v + oblX6 x v) * (⟪x 2, Vv x⟫ - ⟪x 1, Vv x⟫) := by linear_combination hzv
  exact i3_core (z3_lt F hS) hz3' hzv' hp hα hs1 hf1 l7 hsup hOP

theorem i3_of (F : S0xFac 9 s0x_S24 x) (hS : U36g.Sig6 F) : I3 x := fun hOP =>
  ⟨ineq3_v F hS 4 (by decide) (by decide) (by decide) (by decide) (by decide) hOP,
   ineq3_v F hS 5 (by decide) (by decide) (by decide) (by decide) (by decide) hOP⟩

theorem i4_of (F : S0xFac 9 s0x_S24 x) (hS : U36g.Sig6 F) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) : I4 x := by
  intro hPO
  by_contra hn
  push Not at hn
  have h3 := congrArg (fun y => ⟪y, Vv x⟫) hx3
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left] at h3
  have hz := z3_lt F hS
  have hR : ⟪x 0, Vv x⟫ ≤ ⟪x 4, Vv x⟫ := le_trans hn (min_le_left _ _)
  have hS' : ⟪x 0, Vv x⟫ ≤ ⟪x 5, Vv x⟫ := le_trans hn (min_le_right _ _)
  linarith only [mul_nonneg hs.le (sub_nonneg.2 hR), mul_nonneg ht.le (sub_nonneg.2 hS'), hPO, h3,
    hz, hs, hR, ht, hS']

/-! ## both facet signs negative is impossible (Astra A24 sec. 2) -/

theorem n2_eq (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 2, Vv x⟫ = F.f 2 (x 1) * (oblX0 x 3 + (oblX2 x 3 - 1 + footLam (x 2) (x 6) (x 3)) -
      (oblX6 x 3 - footLam (x 2) (x 6) (x 3)) * omega5 x) := by
  have T := T24.M4.type24OfFac F
  have hf : 0 < oblX6 x 5 := T.X6_pos (by decide)
  have hω : omega5 x * oblX6 x 5 = oblX0 x 5 + oblX2 x 5 - 1 := by
    unfold omega5; field_simp
  have h5 := lcFval F 2 5
  rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at h5
  have h3 := lcFval F 2 3
  rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at h3
  have hf6 : F.f 2 (x 6) = F.f 2 (x 1) * (1 + omega5 x) := by
    apply mul_left_cancel₀ hf.ne'
    linear_combination (-1) * h5 - (F.f 2 (x 1)) * hω
  rw [U36f.inner_V236, F.zero 2 2 (by decide), h3, hf6]
  ring

theorem n4_eq (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 4, Vv x⟫ = F.f 4 (x 1) * (oblX0 x 3 + (oblX6 x 3 - footLam (x 2) (x 6) (x 3)) -
      (oblX2 x 3 - 1 + footLam (x 2) (x 6) (x 3)) * omega4 x) := by
  have T := T24.M4.type24OfFac F
  have hb : 0 < oblX2 x 4 := T.X2_pos (by decide)
  have hω : omega4 x * oblX2 x 4 = oblX0 x 4 + oblX6 x 4 - 1 := by
    unfold omega4; field_simp
  have h4 := lcFval F 4 4
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at h4
  have h3 := lcFval F 4 3
  rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at h3
  have hf2 : F.f 4 (x 2) = F.f 4 (x 1) * (1 + omega4 x) := by
    apply mul_left_cancel₀ hb.ne'
    linear_combination (-1) * h4 - (F.f 4 (x 1)) * hω
  rw [U36f.inner_V236, F.zero 4 6 (by decide), h3, hf2]
  ring

theorem neg_core {p m n w u v : ℝ} (hp : 0 < p) (hw : p * w = m + n)
    (hu : 0 < u) (hv : 0 < v) (hΔ : 0 ≤ w * u * v - w - u - v - 2) {B2 B4 : ℝ}
    (hB2 : B2 = p + m - n * v) (hB4 : B4 = p + n - m * u) :
    ¬ (0 ≤ B2 ∧ 0 < B4) ∧ ¬ (0 < B2 ∧ 0 ≤ B4) := by
  have key : ∀ (e1 : n * (1 + v) ≤ p * (1 + w)) (e2 : m * (1 + u) ≤ p * (1 + w)), (n * (1 + v) < p * (1 + w) ∨ m * (1 + u) < p * (1 + w)) → False := by
    intro e1 e2 hs
    have f1 : n * (1 + v) * (1 + u) ≤ p * (1 + w) * (1 + u) := mul_le_mul_of_nonneg_right e1 (by linarith)
    have f2 : m * (1 + u) * (1 + v) ≤ p * (1 + w) * (1 + v) := mul_le_mul_of_nonneg_right e2 (by linarith)
    have hs' : n * (1 + v) * (1 + u) + m * (1 + u) * (1 + v) < p * (1 + w) * (1 + u) + p * (1 + w) * (1 + v) := by
      rcases hs with h | h
      · have := mul_lt_mul_of_pos_right h (show (0:ℝ) < 1 + u by linarith); linarith
      · have := mul_lt_mul_of_pos_right h (show (0:ℝ) < 1 + v by linarith); linarith
    have e : p * (w * u * v - w - u - v - 2) = (m + n) * (1 + u) * (1 + v) - p * (1 + w) * (2 + u + v) := by
      linear_combination ((1 + u) * (1 + v)) * hw
    have : p * (w * u * v - w - u - v - 2) < 0 := by linarith only [hs', e]
    linarith only [mul_nonneg hp.le hΔ, hs', e, hp, hΔ]
  constructor
  · rintro ⟨h2, h4⟩
    refine key (by linarith only [hw, hB2, h2, hB4, h4]) (by linarith only [hw, hB2, h2, hB4, h4]) (Or.inr (by linarith only [hw, hB2, h2, hB4, h4]))
  · rintro ⟨h2, h4⟩
    refine key (by linarith only [hw, hB2, h2, hB4, h4]) (by linarith only [hw, hB2, h2, hB4, h4]) (Or.inl (by linarith only [hw, hB2, h2, hB4, h4]))

/-- On `CbarIn`: `N2 <= 0` forces `N4 >= 0`, and `N4 <= 0` forces `N2 >= 0`. -/
theorem neg_excl (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) :
    ¬ (⟪F.N 2, Vv x⟫ ≤ 0 ∧ ⟪F.N 4, Vv x⟫ < 0) ∧ ¬ (⟪F.N 2, Vv x⟫ < 0 ∧ ⟪F.N 4, Vv x⟫ ≤ 0) := by
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (by decide)
  have hw : oblX0 x 3 * omega3 x = (oblX2 x 3 - 1 + footLam (x 2) (x 6) (x 3)) +
      (oblX6 x 3 - footLam (x 2) (x 6) (x 3)) := by
    unfold omega3; field_simp; ring
  have hΔ : 0 ≤ omega3 x * omega4 x * omega5 x - omega3 x - omega4 x - omega5 x - 2 := hC.2.2.2
  obtain ⟨hw0, hu0, hv0, -⟩ := hC
  have c := neg_core (p := oblX0 x 3) (m := oblX2 x 3 - 1 + footLam (x 2) (x 6) (x 3))
    (n := oblX6 x 3 - footLam (x 2) (x 6) (x 3)) (w := omega3 x) (u := omega4 x) (v := omega5 x) hp
    hw hu0 hv0 hΔ rfl rfl
  have f2 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
  have f4 : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
  rw [n2_eq, n4_eq]
  obtain ⟨c1, c2⟩ := c
  have g2 : ∀ B : ℝ, F.f 2 (x 1) * B ≤ 0 → 0 ≤ B := fun B h => by
    by_contra hn; push Not at hn; nlinarith [mul_pos_of_neg_of_neg f2 hn]
  have g2' : ∀ B : ℝ, F.f 2 (x 1) * B < 0 → 0 < B := fun B h => by
    by_contra hn; push Not at hn; nlinarith [mul_nonneg_of_nonpos_of_nonpos f2.le hn]
  have g4 : ∀ B : ℝ, F.f 4 (x 1) * B ≤ 0 → 0 ≤ B := fun B h => by
    by_contra hn; push Not at hn; nlinarith [mul_pos_of_neg_of_neg f4 hn]
  have g4' : ∀ B : ℝ, F.f 4 (x 1) * B < 0 → 0 < B := fun B h => by
    by_contra hn; push Not at hn; nlinarith [mul_nonneg_of_nonpos_of_nonpos f4.le hn]
  exact ⟨fun ⟨a, b⟩ => c1 ⟨g2 _ a, g4' _ b⟩, fun ⟨a, b⟩ => c2 ⟨g2' _ a, g4 _ b⟩⟩

/-! ## the walls `N2 = 0` and `N4 = 0`: lex views `(V236, ±(x6 - x2), -N7)` -/

theorem n2_E (F : S0xFac 9 s0x_S24 x) : ⟪F.N 2, x 6 - x 2⟫ < 0 := by
  have h := F.inner_sub 2 6 2
  rw [F.zero 2 2 (by decide)] at h
  have := F.neg 2 6 (by decide)
  linarith

theorem n4_E (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 4, x 6 - x 2⟫ := by
  have h := F.inner_sub 4 6 2
  rw [F.zero 4 6 (by decide)] at h
  have := F.neg 4 2 (by decide)
  linarith

theorem n7_E (F : S0xFac 9 s0x_S24 x) : ⟪F.N 7, x 6 - x 2⟫ = 0 := by
  have h := F.inner_sub 7 6 2
  rw [F.zero 7 6 (by decide), F.zero 7 2 (by decide)] at h; linarith

theorem ll26 (F : S0xFac 9 s0x_S24 x) : LL x (Vv x) (x 6 - x 2) (-F.N 7) 2 6 := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  have hpos : 0 < ⟪x 6 - x 2, x 6 - x 2⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  have key : ⟪x 2, x 6 - x 2⟫ < ⟪x 6, x 6 - x 2⟫ := by
    have := inner_sub_left (𝕜 := ℝ) (x 6) (x 2) (x 6 - x 2)
    linarith
  exact ll_of_eq_lt (footVec_tie (hx.ne (by decide))) key

theorem ll62 (F : S0xFac 9 s0x_S24 x) : LL x (Vv x) (x 2 - x 6) (-F.N 7) 6 2 := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  have hpos : 0 < ⟪x 2 - x 6, x 2 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  have key : ⟪x 6, x 2 - x 6⟫ < ⟪x 2, x 2 - x 6⟫ := by
    have := inner_sub_left (𝕜 := ℝ) (x 2) (x 6) (x 2 - x 6)
    linarith
  exact ll_of_eq_lt (footVec_tie (hx.ne (by decide))).symm key

/-- **Wall `N2 = 0`, `N4 >= 0`, rim `2 - 6 - 4 - 0`, view `(V236, x6 - x2, -N7)`**. -/
private theorem wallA_close (F : S0xFac 9 s0x_S24 x) (hS : U36g.Sig6 F) (hN2 : ⟪F.N 2, Vv x⟫ = 0)
    (hN4 : 0 ≤ ⟪F.N 4, Vv x⟫)
    (h : LL x (Vv x) (x 6 - x 2) (-F.N 7) 0 2 ∨ LL x (Vv x) (x 6 - x 2) (-F.N 7) 6 4 ∨
      LL x (Vv x) (x 6 - x 2) (-F.N 7) 0 4) : Gen.LexAny F := by
  obtain ⟨s0, s1, s5, s3, s6, s8⟩ := hS
  have hcyc : S0xCycUD s0x_S24 c4b {0, 1, 4, 5} {2, 3, 6, 7, 8} := by decide +kernel
  have hU : ∀ t ∈ ({0, 1, 4, 5} : Finset (Fin 9)), LexPos3 ⟪F.N t, Vv x⟫ ⟪F.N t, x 6 - x 2⟫ ⟪F.N t, -F.N 7⟫ := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact lp_pos s0
    · exact lp_pos s1
    · exact fu_of hN4 (fun _ => n4_E F)
    · exact lp_pos s5
  have hD : ∀ t ∈ ({2, 3, 6, 7, 8} : Finset (Fin 9)),
      LexPos3 (-⟪F.N t, Vv x⟫) (-⟪F.N t, x 6 - x 2⟫) (-⟪F.N t, -F.N 7⟫) := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact fd_of hN2.le (fun _ => n2_E F)
    · exact lp_neg s3
    · exact lp_neg s6
    · exact lp_tie2 (by rw [n7_V F]; simp) (by rw [n7_E F]; simp) (n7_pos F)
    · exact lp_neg s8
  rcases h with h | h | h
  · exact gen_closer F c4b (by norm_num) c4b_inj _ _ hcyc _ _ _ hU hD [(0, 1), (3, 0)]
      (by intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
          rcases hp with rfl | rfl
          · exact ll26 F
          · exact h) (by decide)
  · exact gen_closer F c4b (by norm_num) c4b_inj _ _ hcyc _ _ _ hU hD [(0, 1), (1, 2)]
      (by intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
          rcases hp with rfl | rfl
          · exact ll26 F
          · exact h) (by decide)
  · exact gen_closer F c4b (by norm_num) c4b_inj _ _ hcyc _ _ _ hU hD [(0, 1), (3, 2)]
      (by intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
          rcases hp with rfl | rfl
          · exact ll26 F
          · exact h) (by decide)

/-- **Wall `N4 = 0`, `N2 >= 0`, rim `2 - 6 - 0 - 5`, view `(V236, x2 - x6, -N7)`**. -/
private theorem wallB_close (F : S0xFac 9 s0x_S24 x) (hS : U36g.Sig6 F) (hN4 : ⟪F.N 4, Vv x⟫ = 0)
    (hN2 : 0 ≤ ⟪F.N 2, Vv x⟫)
    (h : LL x (Vv x) (x 2 - x 6) (-F.N 7) 2 5 ∨ LL x (Vv x) (x 2 - x 6) (-F.N 7) 0 6 ∨
      LL x (Vv x) (x 2 - x 6) (-F.N 7) 0 5) : Gen.LexAny F := by
  obtain ⟨s0, s1, s5, s3, s6, s8⟩ := hS
  have hcyc : S0xCycUD s0x_S24 c4a {0, 1, 2, 5} {3, 4, 6, 7, 8} := by decide +kernel
  have n2E : 0 < ⟪F.N 2, x 2 - x 6⟫ := by
    have := n2_E F
    have e2 : x 2 - x 6 = -(x 6 - x 2) := by abel
    rw [e2, inner_neg_right]; linarith
  have n4E : ⟪F.N 4, x 2 - x 6⟫ < 0 := by
    have := n4_E F
    have e2 : x 2 - x 6 = -(x 6 - x 2) := by abel
    rw [e2, inner_neg_right]; linarith
  have n7E : ⟪F.N 7, x 2 - x 6⟫ = 0 := by
    have := n7_E F
    have e2 : x 2 - x 6 = -(x 6 - x 2) := by abel
    rw [e2, inner_neg_right]; linarith
  have hU : ∀ t ∈ ({0, 1, 2, 5} : Finset (Fin 9)), LexPos3 ⟪F.N t, Vv x⟫ ⟪F.N t, x 2 - x 6⟫ ⟪F.N t, -F.N 7⟫ := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact lp_pos s0
    · exact lp_pos s1
    · exact fu_of hN2 (fun _ => n2E)
    · exact lp_pos s5
  have hD : ∀ t ∈ ({3, 4, 6, 7, 8} : Finset (Fin 9)),
      LexPos3 (-⟪F.N t, Vv x⟫) (-⟪F.N t, x 2 - x 6⟫) (-⟪F.N t, -F.N 7⟫) := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact lp_neg s3
    · exact fd_of hN4.le (fun _ => n4E)
    · exact lp_neg s6
    · exact lp_tie2 (by rw [n7_V F]; simp) (by rw [n7E]; simp) (n7_pos F)
    · exact lp_neg s8
  rcases h with h | h | h
  · exact gen_closer F c4a (by norm_num) c4a_inj _ _ hcyc _ _ _ hU hD [(1, 0), (0, 3)]
      (by intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
          rcases hp with rfl | rfl
          · exact ll62 F
          · exact h) (by decide)
  · exact gen_closer F c4a (by norm_num) c4a_inj _ _ hcyc _ _ _ hU hD [(1, 0), (2, 1)]
      (by intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
          rcases hp with rfl | rfl
          · exact ll62 F
          · exact h) (by decide)
  · exact gen_closer F c4a (by norm_num) c4a_inj _ _ hcyc _ _ _ hU hD [(1, 0), (2, 3)]
      (by intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
          rcases hp with rfl | rfl
          · exact ll62 F
          · exact h) (by decide)

/-- **Wall `N2 = 0`, `N4 >= 0`, view `(V236, x0 - x2, x6 - x2)`** (Astra A24: `O > P`, `(x0 - x2).E < 0`):
rim `2 - 6 - 4 - 0` with `6 < 2` at level 2 and `2 < 0` by depth. -/
private theorem wallC_close (F : S0xFac 9 s0x_S24 x) (hS : U36g.Sig6 F) (hN2 : ⟪F.N 2, Vv x⟫ = 0)
    (hN4 : 0 ≤ ⟪F.N 4, Vv x⟫) (hPO : ⟪x 2, Vv x⟫ < ⟪x 0, Vv x⟫)
    (hc : ⟪x 6 - x 2, x 0 - x 2⟫ < 0) : Gen.LexAny F := by
  obtain ⟨s0, s1, s5, s3, s6, s8⟩ := hS
  have hcyc : S0xCycUD s0x_S24 c4b {0, 1, 4, 5} {2, 3, 6, 7, 8} := by decide +kernel
  have f0 : F.f 7 (x 0) < 0 := F.neg 7 0 (by decide)
  have q7 : ⟪F.N 7, x 0 - x 2⟫ < 0 := by
    have h := F.inner_sub 7 0 2
    rw [F.zero 7 2 (by decide)] at h; linarith
  have q4 : 0 < ⟪F.N 4, x 0 - x 2⟫ := by
    have h := F.inner_sub 4 0 2
    rw [F.zero 4 0 (by decide)] at h
    have := F.neg 4 2 (by decide)
    linarith
  have q2 : ⟪F.N 2, x 0 - x 2⟫ = 0 := by
    have h := F.inner_sub 2 0 2
    rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at h; linarith
  have hU : ∀ t ∈ ({0, 1, 4, 5} : Finset (Fin 9)),
      LexPos3 ⟪F.N t, Vv x⟫ ⟪F.N t, x 0 - x 2⟫ ⟪F.N t, x 6 - x 2⟫ := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact lp_pos s0
    · exact lp_pos s1
    · exact fu_of hN4 (fun _ => q4)
    · exact lp_pos s5
  have hD : ∀ t ∈ ({2, 3, 6, 7, 8} : Finset (Fin 9)),
      LexPos3 (-⟪F.N t, Vv x⟫) (-⟪F.N t, x 0 - x 2⟫) (-⟪F.N t, x 6 - x 2⟫) := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact lp_tie2 (by rw [hN2]; simp) (by rw [q2]; simp) (by linarith [n2_E F])
    · exact lp_neg s3
    · exact lp_neg s6
    · exact lp_tie (by rw [n7_V F]; simp) (by linarith)
    · exact lp_neg s8
  have hx := Minimality.H24.SAT.inj_of_fac F
  have l62 : LL x (Vv x) (x 0 - x 2) (x 6 - x 2) 6 2 :=
    ll_of_eq_lt (footVec_tie (hx.ne (by decide))).symm (by
      have := inner_sub_left (𝕜 := ℝ) (x 6) (x 2) (x 0 - x 2)
      linarith)
  exact gen_closer F c4b (by norm_num) c4b_inj _ _ hcyc _ _ _ hU hD [(1, 0), (0, 3)]
    (by intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
        rcases hp with rfl | rfl
        · exact l62
        · exact ll_of_lt hPO) (by decide)

/-- **Wall `N4 = 0`, `N2 >= 0`, view `(V236, x0 - x6, x2 - x6)`**: the mirror of `wallC_close`. -/
private theorem wallD_close (F : S0xFac 9 s0x_S24 x) (hS : U36g.Sig6 F) (hN4 : ⟪F.N 4, Vv x⟫ = 0)
    (hN2 : 0 ≤ ⟪F.N 2, Vv x⟫) (hPO : ⟪x 2, Vv x⟫ < ⟪x 0, Vv x⟫)
    (hc : ⟪x 2 - x 6, x 0 - x 6⟫ < 0) : Gen.LexAny F := by
  obtain ⟨s0, s1, s5, s3, s6, s8⟩ := hS
  have hx := Minimality.H24.SAT.inj_of_fac F
  have e26 : ⟪x 2, Vv x⟫ = ⟪x 6, Vv x⟫ := footVec_tie (hx.ne (by decide))
  have hcyc : S0xCycUD s0x_S24 c4a {0, 1, 2, 5} {3, 4, 6, 7, 8} := by decide +kernel
  have f0 : F.f 7 (x 0) < 0 := F.neg 7 0 (by decide)
  have q7 : ⟪F.N 7, x 0 - x 6⟫ < 0 := by
    have h := F.inner_sub 7 0 6
    rw [F.zero 7 6 (by decide)] at h; linarith
  have q2 : 0 < ⟪F.N 2, x 0 - x 6⟫ := by
    have h := F.inner_sub 2 0 6
    rw [F.zero 2 0 (by decide)] at h
    have := F.neg 2 6 (by decide)
    linarith
  have q4 : ⟪F.N 4, x 0 - x 6⟫ = 0 := by
    have h := F.inner_sub 4 0 6
    rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at h; linarith
  have n4E : ⟪F.N 4, x 2 - x 6⟫ < 0 := by
    have := n4_E F
    have e2 : x 2 - x 6 = -(x 6 - x 2) := by abel
    rw [e2, inner_neg_right]; linarith
  have hU : ∀ t ∈ ({0, 1, 2, 5} : Finset (Fin 9)),
      LexPos3 ⟪F.N t, Vv x⟫ ⟪F.N t, x 0 - x 6⟫ ⟪F.N t, x 2 - x 6⟫ := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact lp_pos s0
    · exact lp_pos s1
    · exact fu_of hN2 (fun _ => q2)
    · exact lp_pos s5
  have hD : ∀ t ∈ ({3, 4, 6, 7, 8} : Finset (Fin 9)),
      LexPos3 (-⟪F.N t, Vv x⟫) (-⟪F.N t, x 0 - x 6⟫) (-⟪F.N t, x 2 - x 6⟫) := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact lp_neg s3
    · exact lp_tie2 (by rw [hN4]; simp) (by rw [q4]; simp) (by linarith)
    · exact lp_neg s6
    · exact lp_tie (by rw [n7_V F]; simp) (by linarith)
    · exact lp_neg s8
  have l26 : LL x (Vv x) (x 0 - x 6) (x 2 - x 6) 2 6 :=
    ll_of_eq_lt (footVec_tie (hx.ne (by decide))) (by
      have := inner_sub_left (𝕜 := ℝ) (x 2) (x 6) (x 0 - x 6)
      linarith)
  have l60 : LL x (Vv x) (x 0 - x 6) (x 2 - x 6) 6 0 := ll_of_lt (by linarith)
  exact gen_closer F c4a (by norm_num) c4a_inj _ _ hcyc _ _ _ hU hD [(0, 1), (1, 2)]
    (by intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
        rcases hp with rfl | rfl
        · exact l26
        · exact l60) (by decide)

/-! ## the residues and the leaf -/

/-- Residue 1 (`Q4`, the exceptional depth coincidence of Astra A24 sec. 2): `N2, N4 > 0` at `V236`, the depths
of the rim do not alternate, `O < P` and `max (R, S) = O` (`O = z0, P = z2 = z6, R = z4, S = z5`). -/
def ExcW : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t → Yf x 3 1 ≤ 1 → Yf x 3 2 ≤ 1 →
    ¬ U36g.Residue236 F → 0 < ⟪F.N 2, Vv x⟫ → 0 < ⟪F.N 4, Vv x⟫ → Exc x → False

/-- Residue 2: the wall `N2 = 0` (so `N4 >= 0` by `neg_excl`) where neither view `(V, x6 - x2, -N7)`
(`wallA_close`) nor `(V, x0 - x2, x6 - x2)` (`wallC_close`) closes. -/
def WallN2Rest : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t → Yf x 3 1 ≤ 1 → Yf x 3 2 ≤ 1 →
    ¬ U36g.Residue236 F → ⟪F.N 2, Vv x⟫ = 0 → 0 ≤ ⟪F.N 4, Vv x⟫ →
    ¬ (LL x (Vv x) (x 6 - x 2) (-F.N 7) 0 2 ∨ LL x (Vv x) (x 6 - x 2) (-F.N 7) 6 4 ∨
      LL x (Vv x) (x 6 - x 2) (-F.N 7) 0 4) →
    ¬ (⟪x 2, Vv x⟫ < ⟪x 0, Vv x⟫ ∧ ⟪x 6 - x 2, x 0 - x 2⟫ < 0) → False

/-- Residue 3: the mirror wall `N4 = 0` (so `N2 >= 0`). -/
def WallN4Rest : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t → Yf x 3 1 ≤ 1 → Yf x 3 2 ≤ 1 →
    ¬ U36g.Residue236 F → ⟪F.N 4, Vv x⟫ = 0 → 0 ≤ ⟪F.N 2, Vv x⟫ →
    ¬ (LL x (Vv x) (x 2 - x 6) (-F.N 7) 2 5 ∨ LL x (Vv x) (x 2 - x 6) (-F.N 7) 0 6 ∨
      LL x (Vv x) (x 2 - x 6) (-F.N 7) 0 5) →
    ¬ (⟪x 2, Vv x⟫ < ⟪x 0, Vv x⟫ ∧ ⟪x 2 - x 6, x 0 - x 6⟫ < 0) → False

/-- The view `V236` closes every point outside `Residue236` except the three residues above. -/
theorem offRes236W_of (hE : ExcW) (hW2 : WallN2Rest) (hW4 : WallN4Rest) :
    Wire60.OffRes236W (fun _ _ => True) := by
  intro x F s t hCR _ hq hr hR
  have hO : OB1 x := hCR.1
  have hHR := Wire60.holeRows_of_qr hCR hq hr
  have hS : U36g.Sig6 F :=
    Wire60.sig6_V236_le F hO hHR (by rw [← Wire60.yq F]; exact hq) (by rw [← Wire60.yr F]; exact hr)
  have hLx : ¬ Gen.LexAny F := hCR.2.1.1.2.2.2.1
  have hC : CbarIn x := ChainTails3.cbarIn_of_coreRestDomain hCR
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  obtain ⟨nx1, nx2⟩ := neg_excl F hC
  rcases lt_trichotomy ⟪F.N 2, Vv x⟫ 0 with h2 | h2 | h2 <;>
    rcases lt_trichotomy ⟪F.N 4, Vv x⟫ 0 with h4 | h4 | h4
  · exact nx1 ⟨h2.le, h4⟩
  · exact nx2 ⟨h2, h4.le⟩
  · exact hLx (q3_lex F hS h2 h4)
  · exact nx1 ⟨h2.le, h4⟩
  · -- N2 = 0 = N4
    by_cases hh : LL x (Vv x) (x 6 - x 2) (-F.N 7) 0 2 ∨ LL x (Vv x) (x 6 - x 2) (-F.N 7) 6 4 ∨
        LL x (Vv x) (x 6 - x 2) (-F.N 7) 0 4
    · exact hLx (wallA_close F hS h2 h4.ge hh)
    by_cases hc : ⟪x 2, Vv x⟫ < ⟪x 0, Vv x⟫ ∧ ⟪x 6 - x 2, x 0 - x 2⟫ < 0
    · exact hLx (wallC_close F hS h2 h4.ge hc.1 hc.2)
    exact hW2 x F s t hCR hq hr hR h2 h4.ge hh hc
  · by_cases hh : LL x (Vv x) (x 6 - x 2) (-F.N 7) 0 2 ∨ LL x (Vv x) (x 6 - x 2) (-F.N 7) 6 4 ∨
        LL x (Vv x) (x 6 - x 2) (-F.N 7) 0 4
    · exact hLx (wallA_close F hS h2 h4.le hh)
    by_cases hc : ⟪x 2, Vv x⟫ < ⟪x 0, Vv x⟫ ∧ ⟪x 6 - x 2, x 0 - x 2⟫ < 0
    · exact hLx (wallC_close F hS h2 h4.le hc.1 hc.2)
    exact hW2 x F s t hCR hq hr hR h2 h4.le hh hc
  · exact hLx (q2_lex F hS h2 h4)
  · by_cases hh : LL x (Vv x) (x 2 - x 6) (-F.N 7) 2 5 ∨ LL x (Vv x) (x 2 - x 6) (-F.N 7) 0 6 ∨
        LL x (Vv x) (x 2 - x 6) (-F.N 7) 0 5
    · exact hLx (wallB_close F hS h4 h2.le hh)
    by_cases hc : ⟪x 2, Vv x⟫ < ⟪x 0, Vv x⟫ ∧ ⟪x 2 - x 6, x 0 - x 6⟫ < 0
    · exact hLx (wallD_close F hS h4 h2.le hc.1 hc.2)
    exact hW4 x F s t hCR hq hr hR h4 h2.le hh hc
  · exact hLx (q4_lex F hS h2 h4 (fun hA => hR ⟨h2, h4, hA⟩) (i3_of F hS) (i4_of F hS hs ht hx3)
      (fun hE' => hE x F s t hCR hq hr hR h2 h4 hE'))

/-! ## instance checks of the pure lemmas (hypotheses jointly satisfiable) -/

example : ¬ (0 ≤ (0:ℝ) ∧ 0 < (0:ℝ)) :=
  (neg_core (p := 1) (m := 1) (n := 1) (w := 2) (u := 2) (v := 2) (B2 := 0) (B4 := 0) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1

example : (-0.3 : ℝ) < 1 :=
  i3_core (zz := 0) (O := -0.5) (P := 1) (z3 := 0.5) (R := -0.3) (p := 1) (q := 0.5) (r := 0.5) (α := 1)
    (β := 0.1) (γ := 0.1) (f1 := -1) (f0 := -1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Minimality.Tie236
