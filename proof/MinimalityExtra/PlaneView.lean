module

public import MinimalityExtra
public import MinimalityExtra.LexView
public import Minimality.OctaTools
public import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Looking perpendicular to a plane

Proof of `PlaneViewIsLocallyRupert` of `MinimalityExtra.lean`. Let `d i` be the depths of the corners, read
cyclically, and let `p` be the peak and `q` the valley. Going from `p` forward to `q`, or backward to `q + 1`,
the depths below the level `c` decrease (`forward`, `backward`). So the corners at the level `c` can be ordered
such that every corner except `p`, `p + 1` has a higher neighbor (`exists_tieBreak`), and a tilt gives them
this order (`exists_tilt`).

The last part, `exists_rim`, constructs the rim of a view in general position: Every side of the shadow has a
unique next side, and walking along the sides leads back to the first one.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra

namespace PlaneView

open MinimalityExtra.LexView

/-! ### The cyclic sequence of depths -/

section Cycle

variable {k : ℕ} [NeZero k] {d : ZMod k → ℝ} {c : ℝ} {p q : ZMod k}

/-- Going forward from `p` to `q`, the depths below `c` decrease. -/
theorem forward (hp : c ≤ d p)
    (hB : ∀ i, d i < c → i ≠ q → i ≠ q + 1 → d (i - 1) < d i ∨ d (i + 1) < d i) (j : ℕ)
    (hj : j < (q - p).val) (h : d (p + (j : ZMod k)) < c) :
    d (p + ((j + 1 : ℕ) : ZMod k)) < d (p + (j : ZMod k)) := by
  have hJ := ZMod.val_lt (q - p)
  have hj0 : j ≠ 0 := by
    rintro rfl
    simp at h
    linarith
  have hv : ((j : ℕ) : ZMod k).val = j := ZMod.val_cast_of_lt (by omega)
  have h1 : p + (j : ZMod k) ≠ q := by
    intro e
    have : (q - p).val = j := by rw [← e, add_sub_cancel_left, hv]
    omega
  have h2 : p + (j : ZMod k) ≠ q + 1 := by
    intro e
    have e' : ((j - 1 : ℕ) : ZMod k) = q - p := by
      rw [Nat.cast_sub (by omega)]; push_cast; linear_combination e
    have : (q - p).val = j - 1 := by rw [← e', ZMod.val_cast_of_lt (by omega)]
    omega
  have e3 : p + (j : ZMod k) + 1 = p + ((j + 1 : ℕ) : ZMod k) := by push_cast; ring
  rcases hB _ h h1 h2 with h3 | h3
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    have e4 : p + ((l + 1 : ℕ) : ZMod k) - 1 = p + (l : ZMod k) := by push_cast; ring
    rw [Nat.succ_eq_add_one, e4] at h3
    have := forward hp hB l (by omega) (h3.trans h)
    exact absurd this (not_lt.2 h3.le)
  · rwa [e3] at h3

/-- Going backward from `p` to `q + 1`, the depths below `c` decrease. -/
theorem backward (hp : c ≤ d p)
    (hB : ∀ i, d i < c → i ≠ q → i ≠ q + 1 → d (i - 1) < d i ∨ d (i + 1) < d i) (j : ℕ)
    (hj : j + 1 + (q - p).val < k) (h : d (p - (j : ZMod k)) < c) :
    d (p - ((j + 1 : ℕ) : ZMod k)) < d (p - (j : ZMod k)) := by
  have hj0 : j ≠ 0 := by
    rintro rfl
    simp at h
    linarith
  have hq : (((q - p).val : ℕ) : ZMod k) = q - p := ZMod.natCast_zmod_val _
  have h1 : p - (j : ZMod k) ≠ q := by
    intro e
    have : ((j + (q - p).val : ℕ) : ZMod k) = 0 := by
      push_cast; rw [hq]; linear_combination -e
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 this)
    omega
  have h2 : p - (j : ZMod k) ≠ q + 1 := by
    intro e
    have : ((j + 1 + (q - p).val : ℕ) : ZMod k) = 0 := by
      push_cast; rw [hq]; linear_combination -e
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 this)
    omega
  have e3 : p - (j : ZMod k) - 1 = p - ((j + 1 : ℕ) : ZMod k) := by push_cast; ring
  rcases hB _ h h1 h2 with h3 | h3
  · rwa [e3] at h3
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    have e4 : p - ((l + 1 : ℕ) : ZMod k) + 1 = p - (l : ZMod k) := by push_cast; ring
    rw [Nat.succ_eq_add_one, e4] at h3
    have := backward hp hB l (by omega) (h3.trans h)
    exact absurd this (not_lt.2 h3.le)

/-- `a` is lower than `b`, or both are at the level `c` and `s < t`. -/
def Below (c a b s t : ℝ) : Prop := a < b ∨ a = c ∧ b = c ∧ s < t

theorem below_of {c a b s t : ℝ} (ha : a ≤ c) (h : b < c → a < b) (hst : s < t) : Below c a b s t := by
  rcases lt_trichotomy b c with hb | hb | hb
  · exact Or.inl (h hb)
  · rcases ha.lt_or_eq with ha | ha
    · exact Or.inl (hb ▸ ha)
    · exact Or.inr ⟨ha, hb, hst⟩
  · exact Or.inl (ha.trans_lt hb)

/-- Numbers `w` for the corners at the level `c`, such that no corner except `p` and `p + 1` is a
peak. -/
theorem exists_tieBreak (hp : c ≤ d p)
    (hA : ∀ i, c < d i → i ≠ p → i ≠ p + 1 → d i < d (i - 1) ∨ d i < d (i + 1))
    (hB : ∀ i, d i < c → i ≠ q → i ≠ q + 1 → d (i - 1) < d i ∨ d (i + 1) < d i) :
    ∃ w : ZMod k → ℝ, ∀ i, i ≠ p → (i = p + 1 → d i ≤ c) →
      Below c (d i) (d (i - 1)) (w i) (w (i - 1)) ∨ Below c (d i) (d (i + 1)) (w i) (w (i + 1)) := by
  refine ⟨fun i => if (i - p).val ≤ (q - p).val then -((i - p).val : ℝ) else (i - p).val - k,
    fun i hi hi1 => ?_⟩
  rcases lt_or_ge c (d i) with hc | hc
  · exact (hA i hc hi fun e => absurd (hi1 e) (not_le.2 hc)).imp Or.inl Or.inl
  obtain ⟨m, hm⟩ : ∃ m, m = (i - p).val := ⟨_, rfl⟩
  have hmk : m < k := hm ▸ ZMod.val_lt _
  have him : i = p + (m : ZMod k) := by rw [hm, ZMod.natCast_zmod_val]; ring
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hi (by simpa using him)
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  rw [Nat.succ_eq_add_one] at *
  by_cases hJ : l + 1 ≤ (q - p).val
  · left
    have e : i - 1 = p + (l : ZMod k) := by rw [him]; push_cast; ring
    have hl : (i - 1 - p).val = l := by rw [e, add_sub_cancel_left, ZMod.val_cast_of_lt (by omega)]
    refine below_of hc (fun h => ?_) ?_
    · rw [e] at h ⊢
      rw [him]
      exact forward hp hB l (by omega) h
    · simp only [← hm, hl, ite_eq_left hJ, ite_eq_left (show l ≤ (q - p).val by omega)]
      push_cast; linarith only []
  · right
    obtain ⟨t, ht⟩ : ∃ t, l + 1 + (t + 1) = k := ⟨k - l - 2, by omega⟩
    have hk0 : ((l + 1 + (t + 1) : ℕ) : ZMod k) = 0 := by rw [ht]; exact ZMod.natCast_self k
    have e0 : i = p - ((t + 1 : ℕ) : ZMod k) := by
      rw [him]; push_cast at hk0 ⊢; linear_combination hk0
    have e : i + 1 = p - (t : ZMod k) := by rw [e0]; push_cast; ring
    refine below_of hc (fun h => ?_) ?_
    · rw [e] at h ⊢
      rw [e0]
      exact backward hp hB t (by omega) h
    · simp only [← hm, ite_eq_right hJ]
      have htk : ((l : ℝ) + 1 + (t + 1)) = k := by exact_mod_cast ht
      rcases Nat.eq_zero_or_pos t with rfl | ht0
      · have : i + 1 - p = 0 := by rw [e]; simp
        simp only [this, ZMod.val_zero]
        simp
        push_cast at htk; linarith only [htk]
      · have hl : (i + 1 - p).val = l + 2 := by
          have : i + 1 - p = ((l + 2 : ℕ) : ZMod k) := by rw [him]; push_cast; ring
          rw [this, ZMod.val_cast_of_lt (by omega)]
        simp only [hl, ite_eq_right (show ¬ l + 2 ≤ (q - p).val by omega)]
        push_cast; linarith only []

end Cycle

/-! ### The tilt -/

theorem det3_eq (a b c : ℝ³) : det3 a b c = Minimality.det3 a b c := by
  rw [Minimality.det3_expand]; simp only [det3]

/-- A vector with prescribed products with `a` and `b`. -/
theorem exists_inner_eq {a b n : ℝ³} (h : Minimality.det3 a b n ≠ 0) (s t : ℝ) :
    ∃ v : ℝ³, ⟪a, v⟫ = s ∧ ⟪b, v⟫ = t := by
  refine ⟨(Minimality.det3 a b n)⁻¹ • (s • cross b n + t • cross n a), ?_, ?_⟩
  · have : ⟪a, s • cross b n + t • cross n a⟫ = s * Minimality.det3 a b n := by
      rw [Minimality.det3_expand]
      simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
    rw [inner_smul_right, this]; field_simp
  · have : ⟪b, s • cross b n + t • cross n a⟫ = t * Minimality.det3 a b n := by
      rw [Minimality.det3_expand]
      simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
    rw [inner_smul_right, this]; field_simp

/-- At most three corners of the rim are in `Z`. Then a tilt gives neighbors in `Z` any prescribed
order. -/
theorem exists_tilt {k : ℕ} [NeZero k] {r : ZMod k → ℝ³} {n : ℝ³} (hk : 3 ≤ k)
    (hr : ∀ i j, j ≠ i → j ≠ i + 1 → 0 < Minimality.det3 (r (i + 1) - r i) (r j - r i) n)
    (Z : Finset (ZMod k)) (hZ : #Z ≤ 3) (w : ZMod k → ℝ) :
    ∃ v : ℝ³, ∀ i, i ∈ Z → i + 1 ∈ Z → ⟪r (i + 1) - r i, v⟫ = w (i + 1) - w i := by
  classical
  by_cases h : ∃ i, i ∈ Z ∧ i + 1 ∈ Z
  · obtain ⟨i, hi, hi1⟩ := h
    have : Fact (1 < k) := ⟨by omega⟩
    have hne : i + 1 ≠ i := by simp
    obtain ⟨m, hm, hm1, hsub⟩ : ∃ m, m ≠ i ∧ m ≠ i + 1 ∧ Z ⊆ {i, i + 1, m} := by
      by_cases h' : ∃ m ∈ Z, m ≠ i ∧ m ≠ i + 1
      · obtain ⟨m, hmZ, hm, hm1⟩ := h'
        refine ⟨m, hm, hm1, ?_⟩
        have hs : ({i, i + 1, m} : Finset (ZMod k)) ⊆ Z := by
          intro y hy
          simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl | rfl <;> assumption
        have hc : #({i, i + 1, m} : Finset (ZMod k)) = 3 :=
          card_eq_three.2 ⟨_, _, _, hne.symm, hm.symm, hm1.symm, rfl⟩
        exact (eq_of_subset_of_card_le hs (by omega)).ge
      · push Not at h'
        obtain ⟨m, hm⟩ : ∃ m, m ∉ ({i, i + 1} : Finset (ZMod k)) := by
          by_contra hcon
          push Not at hcon
          have h1 := card_le_card (fun y _ => hcon y : (univ : Finset (ZMod k)) ⊆ _)
          rw [card_univ, ZMod.card] at h1
          have := card_le_two (a := i) (b := i + 1)
          omega
        simp only [mem_insert, mem_singleton, not_or] at hm
        refine ⟨m, hm.1, hm.2, fun y hy => ?_⟩
        simp only [mem_insert, mem_singleton]
        by_cases hyi : y = i
        · exact Or.inl hyi
        · exact Or.inr (Or.inl (h' y hy hyi))
    obtain ⟨v, h1, h2⟩ := exists_inner_eq (hr i m hm hm1).ne' (w (i + 1) - w i) (w m - w i)
    have key : ∀ y ∈ Z, ⟪r y - r i, v⟫ = w y - w i := by
      intro y hy
      have := hsub hy
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl | rfl
      · simp
      · exact h1
      · exact h2
    refine ⟨v, fun j hj hj1 => ?_⟩
    have := key _ hj
    have := key _ hj1
    simp only [inner_sub_left] at *
    linarith
  · exact ⟨0, fun i hi hi1 => absurd ⟨i, hi, hi1⟩ h⟩

theorem hasInwardMotion_of_planeView {V : Finset ℝ³} {n : ℝ³} {c : ℝ} {k : ℕ} [NeZero k]
    {r : ZMod k → ℝ³} (hk : 3 ≤ k) (hinj : Function.Injective r) (hrV : ∀ i, r i ∈ V)
    (hrim : ∀ i, ∀ v ∈ V, v ≠ r i → v ≠ r (i + 1) → 0 < Minimality.det3 (r (i + 1) - r i) (v - r i) n)
    (hZ : #{i | ⟪n, r i⟫ = c} ≤ 3)
    (hA : ∃ p, c ≤ ⟪n, r p⟫ ∧ ∀ i, c < ⟪n, r i⟫ → i ≠ p → i ≠ p + 1 →
      ⟪n, r i⟫ < ⟪n, r (i - 1)⟫ ∨ ⟪n, r i⟫ < ⟪n, r (i + 1)⟫)
    (hB : ∃ q, ∀ i, ⟪n, r i⟫ < c → i ≠ q → i ≠ q + 1 →
      ⟪n, r (i - 1)⟫ < ⟪n, r i⟫ ∨ ⟪n, r (i + 1)⟫ < ⟪n, r i⟫) :
    Minimality.HasInwardMotion V := by
  classical
  obtain ⟨p, hp, hA⟩ := hA
  obtain ⟨q, hB⟩ := hB
  have hr : ∀ i j, j ≠ i → j ≠ i + 1 → 0 < Minimality.det3 (r (i + 1) - r i) (r j - r i) n :=
    fun i j h1 h2 => hrim i _ (hrV j) (hinj.ne h1) (hinj.ne h2)
  have : Fact (1 < k) := ⟨by omega⟩
  obtain ⟨w, hw⟩ := exists_tieBreak (d := fun i => ⟪n, r i⟫) hp hA hB
  obtain ⟨v, hv⟩ := exists_tilt hk hr _ hZ w
  have hn : n ≠ 0 := by
    rintro rfl
    obtain ⟨m, hm⟩ : ∃ m, m ∉ ({p, p + 1} : Finset (ZMod k)) := by
      by_contra hcon
      push Not at hcon
      have h1 := card_le_card (fun y _ => hcon y : (univ : Finset (ZMod k)) ⊆ _)
      rw [card_univ, ZMod.card] at h1
      have := card_le_two (a := p) (b := p + 1)
      omega
    simp only [mem_insert, mem_singleton, not_or] at hm
    have := hr p m hm.1 hm.2
    simp [Minimality.det3] at this
  have hdn : ∀ i j, ⟪r j - r i, n⟫ = ⟪n, r j⟫ - ⟪n, r i⟫ := fun i j => by
    rw [inner_sub_left, real_inner_comm, real_inner_comm (r i)]
  -- the tilt orders the corners as `w` does
  have step : ∀ i, i ≠ p → (i = p + 1 → ⟪n, r i⟫ ≤ c) → ∀ v₂,
      LexPos3 ⟪r (i - 1) - r i, n⟫ ⟪r (i - 1) - r i, v⟫ ⟪r (i - 1) - r i, v₂⟫ ∨
      LexPos3 ⟪r (i + 1) - r i, n⟫ ⟪r (i + 1) - r i, v⟫ ⟪r (i + 1) - r i, v₂⟫ := by
    intro i hi hi1 v₂
    refine (hw i hi hi1).imp ?_ ?_
    · rintro (h | ⟨h1, h2, h3⟩)
      · exact Or.inl (by rw [hdn]; linarith)
      · refine Or.inr ⟨by rw [hdn]; linarith, Or.inl ?_⟩
        have := hv (i - 1) (by simpa using h2) (by simpa using h1)
        rw [sub_add_cancel] at this
        rw [inner_sub_left] at this ⊢
        linarith
    · rintro (h | ⟨h1, h2, h3⟩)
      · exact Or.inl (by rw [hdn]; linarith)
      · refine Or.inr ⟨by rw [hdn]; linarith, Or.inl ?_⟩
        rw [hv i (by simpa using h1) (by simpa using h2)]
        linarith
  have hx : 0 < ⟪r (p + 1) - r p, r (p + 1) - r p⟫ := by
    rw [real_inner_self_pos]
    exact sub_ne_zero.2 (hinj.ne (by simp))
  refine hasInwardMotion_of_lexView V n v (r (p + 1) - r p) hn hk r hrV
    (fun i j h1 h2 => Or.inl (hr i j h1 h2))
    (fun y hy h i => Or.inl (hrim i y hy (h i) (h (i + 1)))) ?_
  by_cases h1 : ⟪n, r (p + 1)⟫ ≤ c
  · exact ⟨p, fun i hi => step i hi (fun e => e ▸ h1) _⟩
  by_cases h2 : LexPos3 ⟪r (p + 1) - r p, n⟫ ⟪r (p + 1) - r p, v⟫ ⟪r (p + 1) - r p, r (p + 1) - r p⟫
  · refine ⟨p + 1, fun i hi => ?_⟩
    by_cases hip : i = p
    · subst hip; exact Or.inr h2
    · exact step i hip (fun e => absurd e hi) _
  · refine ⟨p, fun i hi => ?_⟩
    by_cases hip : i = p + 1
    · subst hip
      left
      rw [add_sub_cancel_right]
      have e : ∀ y : ℝ³, ⟪r p - r (p + 1), y⟫ = -⟪r (p + 1) - r p, y⟫ := fun y => by
        rw [← inner_neg_left, neg_sub]
      simp only [LexPos3, not_or, not_and, not_lt] at h2
      rw [e, e]
      rcases h2.1.lt_or_eq with h3 | h3
      · exact Or.inl (by linarith)
      · obtain ⟨h4, h5⟩ := h2.2 h3
        rcases h4.lt_or_eq with h4 | h4
        · exact Or.inr ⟨by linarith, Or.inl (by linarith)⟩
        · exact absurd (h5 h4) (not_le.2 hx)
    · exact step i hi (fun e => absurd e hip) _

theorem _root_.MinimalityExtra.planeViewIsLocallyRupert : PlaneViewIsLocallyRupert := by
  intro V n c k _ r hk hinj hrV hrim hZ hA hB
  simp only [det3_eq] at hrim
  exact (hasInwardMotion_of_planeView hk hinj hrV hrim hZ hA hB).isLocallyRupert

/-! ### The rim of a view in general position -/

section Rim

variable {ι : Type*} [Fintype ι] {X : ι → ℝ³} {u : ℝ³}

/-- In the shadow along `u`, the side from `X a` to `X b` has all other points on its left. -/
def IsSide (X : ι → ℝ³) (u : ℝ³) (a b : ι) : Prop :=
  a ≠ b ∧ ∀ v, v ≠ a → v ≠ b → 0 < Minimality.det3 (X b - X a) (X v - X a) u

theorem det3_rotate (a b c u : ℝ³) :
    Minimality.det3 (b - a) (c - a) u = Minimality.det3 (c - b) (a - b) u := by
  simp only [Minimality.det3_expand, PiLp.sub_apply]; ring

theorem det3_flip (a b c u : ℝ³) :
    Minimality.det3 (b - a) (c - a) u = -Minimality.det3 (a - b) (c - b) u := by
  simp only [Minimality.det3_expand, PiLp.sub_apply]; ring

omit [Fintype ι] in
theorem IsSide.head_unique {a b b' : ι} (h : IsSide X u a b) (h' : IsSide X u a b') : b = b' := by
  by_contra hb
  have h1 := h.2 b' h'.1.symm (Ne.symm hb)
  have h2 := h'.2 b h.1.symm hb
  rw [Minimality.det3_expand] at h1 h2
  linarith

omit [Fintype ι] in
theorem IsSide.tail_unique {a a' b : ι} (h : IsSide X u a b) (h' : IsSide X u a' b) : a = a' := by
  by_contra hb
  have h1 := h.2 a' (Ne.symm hb) h'.1
  have h2 := h'.2 a hb h.1
  rw [det3_rotate, Minimality.det3_expand] at h1 h2
  linarith only [h1, h2]

theorem four_term (a b c d u : ℝ³) :
    Minimality.det3 a b u * Minimality.det3 c d u =
      Minimality.det3 a d u * Minimality.det3 c b u - Minimality.det3 a c u * Minimality.det3 d b u := by
  simp only [Minimality.det3_expand]; ring

/-- Every side has a next side. -/
theorem IsSide.exists_next (hgen : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      Minimality.det3 (X b - X a) (X c - X a) u ≠ 0) {a b : ι} (h : IsSide X u a b)
    (h3 : ∃ e, e ≠ a ∧ e ≠ b) : ∃ z, IsSide X u b z := by
  classical
  obtain ⟨e, he⟩ := h3
  have pos : ∀ v, v ≠ a → v ≠ b → 0 < Minimality.det3 (X v - X b) (X a - X b) u := fun v h1 h2 => by
    rw [← det3_rotate]; exact h.2 v h1 h2
  obtain ⟨z, hz, hmin⟩ := (univ.filter fun v => v ≠ a ∧ v ≠ b).exists_min_image
    (fun v => Minimality.det3 (X e - X b) (X v - X b) u / Minimality.det3 (X v - X b) (X a - X b) u)
    ⟨e, by simpa using he⟩
  simp only [mem_filter, mem_univ, true_and] at hz hmin
  refine ⟨z, hz.2.symm, fun v hvb hvz => ?_⟩
  by_cases hva : v = a
  · subst hva; exact pos z hz.1 hz.2
  have h1 := hmin v ⟨hva, hvb⟩
  rw [div_le_div_iff₀ (pos z hz.1 hz.2) (pos v hva hvb)] at h1
  have h2 := four_term (X e - X b) (X a - X b) (X z - X b) (X v - X b) u
  refine lt_of_le_of_ne ?_ (hgen b z v hz.2.symm (Ne.symm hvb) (Ne.symm hvz)).symm
  exact nonneg_of_mul_nonneg_right (by linarith) (pos e he.1 he.2)

/-- **The rim of a view in general position.** If no three points have collinear shadows, every side of
the shadow belongs to a rim. -/
theorem exists_rim (hgen : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      Minimality.det3 (X b - X a) (X c - X a) u ≠ 0) {a b : ι} (h : IsSide X u a b)
    (h3 : 3 ≤ Fintype.card ι) :
    ∃ (k : ℕ) (_ : NeZero k) (l : ZMod k → ι), 3 ≤ k ∧ Function.Injective l ∧
      (∀ i, IsSide X u (l i) (l (i + 1))) ∧ l 0 = a := by
  classical
  have third : ∀ a b : ι, ∃ e, e ≠ a ∧ e ≠ b := by
    intro a b
    by_contra hcon
    push Not at hcon
    have h1 := card_le_card (fun y _ => by
      simp only [mem_insert, mem_singleton]
      by_cases hy : y = a
      · exact Or.inl hy
      · exact Or.inr (hcon y hy) : (univ : Finset ι) ⊆ {a, b})
    rw [card_univ] at h1
    have := card_le_two (a := a) (b := b)
    omega
  choose f hf using fun e : {e : ι × ι // IsSide X u e.1 e.2} => e.2.exists_next hgen (third _ _)
  let σ : {e : ι × ι // IsSide X u e.1 e.2} → {e : ι × ι // IsSide X u e.1 e.2} :=
    fun e => ⟨(e.1.2, f e), hf e⟩
  have hσ : Function.Injective σ := by
    intro e e' hee
    have h1 : e.1.2 = e'.1.2 := congrArg (fun z => z.1.1) hee
    have h2 := e.2
    rw [h1] at h2
    exact Subtype.ext (Prod.ext (h2.tail_unique e'.2) h1)
  have tail : ∀ e e' : {e : ι × ι // IsSide X u e.1 e.2}, e.1.1 = e'.1.1 → e = e' := by
    intro e e' h1
    have h2 := e.2
    rw [h1] at h2
    exact Subtype.ext (Prod.ext h1 (h2.head_unique e'.2))
  let e₀ : {e : ι × ι // IsSide X u e.1 e.2} := ⟨(a, b), h⟩
  have hper : 0 < Function.minimalPeriod σ e₀ :=
    Function.minimalPeriod_pos_of_mem_periodicPts (hσ.mem_periodicPts e₀)
  have hfix := Function.iterate_minimalPeriod (f := σ) (x := e₀)
  have hinj := Function.iterate_injOn_Iio_minimalPeriod (f := σ) (x := e₀)
  have hmod : ∀ m, σ^[m % Function.minimalPeriod σ e₀] e₀ = σ^[m] e₀ :=
    fun m => Function.iterate_mod_minimalPeriod_eq
  generalize Function.minimalPeriod σ e₀ = k at *
  have : NeZero k := ⟨hper.ne'⟩
  have hk1 : k ≠ 1 := by
    rintro rfl
    exact h.1 (congrArg (fun z => z.1.1) hfix).symm
  have hk2 : k ≠ 2 := by
    rintro rfl
    have h2 : f e₀ = a := congrArg (fun z => z.1.1) hfix
    have h4 : IsSide X u b a := h2 ▸ hf e₀
    obtain ⟨e, he⟩ := third a b
    have h5 := h.2 e he.1 he.2
    have h6 := h4.2 e he.2 he.1
    rw [det3_flip] at h5
    linarith
  refine ⟨k, this, fun i => (σ^[i.val] e₀).1.1, by omega, ?_, ?_, by simp [e₀]⟩
  · intro i j hij
    exact ZMod.val_injective k (hinj (ZMod.val_lt i) (ZMod.val_lt j) (tail _ _ hij))
  · intro i
    have h1 : (i + 1).val = (i.val + 1) % k := by
      rw [← ZMod.val_natCast]; push_cast; rw [ZMod.natCast_zmod_val]
    have h2 : σ^[(i + 1).val] e₀ = σ (σ^[i.val] e₀) := by
      rw [h1, hmod, Function.iterate_succ_apply']
    show IsSide X u (σ^[i.val] e₀).1.1 (σ^[(i + 1).val] e₀).1.1
    rw [h2]
    exact (σ^[i.val] e₀).2

end Rim

end PlaneView

end MinimalityExtra
