module

public import MinimalityExtra.PlaneView
public import Minimality.ManyTies

/-!
# Unimodality, read off from the sides of the shadow

Tools for `HubEdge.lean`. A view `u` is generic if no three vertices have collinear shadows and no two have
the same depth. `Rim S R` says that the vertices `R` with the sides `S` form a cycle, and `UnimodalHeights S R d` that the
depths `d` have only one peak on it. `exists_view` finds a generic view next to a given one, where all ties
are broken by two given tilts. The lemmas `Rim.unimodal_*` are the patterns with one peak that `HubEdge.lean` uses.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace HubRim

open MinimalityExtra.LexView MinimalityExtra.PlaneView

/-! ### Cycles of labels -/

/-- The labels `R` with the sides `S` form one cycle. -/
structure Rim (S : Fin 7 → Fin 7 → Prop) (R : Finset (Fin 7)) : Prop where
  next : ∀ v ∈ R, ∃ c ∈ R, S v c
  prev : ∀ v ∈ R, ∃ a ∈ R, S a v
  head : ∀ a b c, S a b → S a c → b = c
  tail : ∀ a b c, S a c → S b c → a = b
  no2 : ∀ a b, S a b → ¬ S b a
  conn : ∀ K : Finset (Fin 7), (∃ v ∈ K, v ∈ R) → (∀ a ∈ K, ∀ b, S a b → b ∈ K) → R ⊆ K

/-- At most one label of the cycle is higher than its two neighbors. -/
def UnimodalHeights (S : Fin 7 → Fin 7 → Prop) (R : Finset (Fin 7)) (d : Fin 7 → ℝ) : Prop :=
  ∃ p, ∀ v ∈ R, v ≠ p → ∀ a ∈ R, ∀ c ∈ R, S a v → S v c → d v < d a ∨ d v < d c

variable {S : Fin 7 → Fin 7 → Prop} {R : Finset (Fin 7)} {d : Fin 7 → ℝ}

theorem Rim.op (H : Rim S R) : Rim (fun a b => S b a) R where
  next := H.prev
  prev := H.next
  head a b c h h' := H.tail _ _ _ h h'
  tail a b c h h' := H.head _ _ _ h h'
  no2 a b h h' := H.no2 _ _ h h'
  conn K hK hcl := by
    obtain ⟨v, hv, hvR⟩ := hK
    by_contra hcon
    obtain ⟨w, hw, hwK⟩ := not_subset.1 hcon
    have := H.conn (R \ K) ⟨w, by simp [hw, hwK], hw⟩ (fun a ha b hab => by
      rw [Finset.mem_sdiff] at ha ⊢
      obtain ⟨c, hc, hac⟩ := H.next a ha.1
      exact ⟨H.head _ _ _ hac hab ▸ hc, fun hb => ha.2 (hcl b hb a hab)⟩)
    exact (Finset.mem_sdiff.1 (this hvR)).2 hv

theorem UnimodalHeights.op (h : UnimodalHeights (fun a b => S b a) R d) : UnimodalHeights S R d := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun v hv hvp a ha c hc h1 h2 => (hp v hv hvp c hc a ha h2 h1).symm⟩

theorem Rim.next_mem (H : Rim S R) {a b : Fin 7} (ha : a ∈ R) (h : S a b) : b ∈ R := by
  obtain ⟨c, hc, hac⟩ := H.next a ha
  exact H.head _ _ _ hac h ▸ hc

/-- Two labels that are neighbors, or not both on the cycle. -/
def Adj (S : Fin 7 → Fin 7 → Prop) (j k : Fin 7) : Prop :=
  S j k ∨ S k j ∨ (∀ s, ¬ S j s) ∨ (∀ s, ¬ S k s)

theorem Adj.on (H : Rim S R) {j k : Fin 7} (h : Adj S j k) : j ∈ R → k ∈ R → S j k ∨ S k j := by
  intro hj hk
  obtain ⟨a, -, ha⟩ := H.next j hj
  obtain ⟨b, -, hb⟩ := H.next k hk
  rcases h with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd ha (h _)
  · exact absurd hb (h _)

/-- The higher one of two neighbors `u₁`, `u₂` is the only candidate for a peak among them. -/
theorem exists_top {u₁ u₂ : Fin 7} (H : Rim S R) (pu : u₁ ∈ R → u₂ ∈ R → S u₁ u₂ ∨ S u₂ u₁)
    (hu : d u₁ ≠ d u₂) (h : u₁ ∈ R ∨ u₂ ∈ R) :
    ∃ p ∈ R, (p = u₁ ∨ p = u₂) ∧ ∀ v ∈ R, v = u₁ ∨ v = u₂ → v ≠ p → ∀ a c, S a v → S v c →
      d v < d a ∨ d v < d c := by
  by_cases h1 : u₁ ∈ R
  · by_cases h2 : u₂ ∈ R
    · have key : ∀ p q, p ∈ R → S p q ∨ S q p → d q < d p → ∀ a c, S a q → S q c →
          d q < d a ∨ d q < d c := by
        intro p q _ hpq hd a c ha hc
        rcases hpq with h | h
        · exact Or.inl (H.tail _ _ _ h ha ▸ hd)
        · exact Or.inr (H.head _ _ _ h hc ▸ hd)
      rcases hu.lt_or_gt with h | h
      · refine ⟨u₂, h2, Or.inr rfl, ?_⟩
        rintro v - (rfl | rfl) hv
        · exact key _ _ h2 (pu h1 h2).symm h
        · exact absurd rfl hv
      · refine ⟨u₁, h1, Or.inl rfl, ?_⟩
        rintro v - (rfl | rfl) hv
        · exact absurd rfl hv
        · exact key _ _ h1 (pu h1 h2) h
    · refine ⟨u₁, h1, Or.inl rfl, ?_⟩
      rintro v hv (rfl | rfl) hvp
      · exact absurd rfl hvp
      · exact absurd hv h2
  · have h2 := h.resolve_left h1
    refine ⟨u₂, h2, Or.inr rfl, ?_⟩
    rintro v hv (rfl | rfl) hvp
    · exact absurd hv h1
    · exact absurd rfl hvp

theorem ne_of_d {v w : Fin 7} (h : d v < d w) : v ≠ w := fun e => by
  rw [e] at h; exact lt_irrefl _ h

theorem Rim.other (H : Rim S R) {l v a c : Fin 7} (hh : ∀ w, w = l ∨ w = v ∨ d v < d w) (h : S a v)
    (h' : S v c) : d v < d a ∨ d v < d c := by
  rcases hh a with rfl | rfl | ha
  · rcases hh c with rfl | rfl | hc
    · exact absurd h (H.no2 _ _ h')
    · exact absurd h' (H.no2 _ _ h')
    · exact Or.inr hc
  · exact absurd h (H.no2 _ _ h)
  · exact Or.inl ha

/-- The side `o i` is followed by a low corner `l₁`. -/
theorem Rim.unimodal_low {o i c l₁ l₂ u₁ u₂ : Fin 7} (H : Rim S R)
    (all : ∀ v, v = o ∨ v = i ∨ v = c ∨ (v = l₁ ∨ v = l₂) ∨ (v = u₁ ∨ v = u₂)) (ho : o ∈ R)
    (hoi : S o i) (hil : S i l₁) (pl : l₁ ∈ R → l₂ ∈ R → S l₁ l₂ ∨ S l₂ l₁)
    (pu : u₁ ∈ R → u₂ ∈ R → S u₁ u₂ ∨ S u₂ u₁) (h1 : d l₁ < d i) (h2 : d l₂ < d i) (h3 : d i < d o)
    (h4 : d o < d c) (h5 : d c < d u₁) (h6 : d c < d u₂) (hu : d u₁ ≠ d u₂) : UnimodalHeights S R d := by
  have hi := H.next_mem ho hoi
  have hl1 := H.next_mem hi hil
  obtain ⟨a, ha, hao⟩ := H.prev o ho
  have ho2 : ∀ w, w = l₁ ∨ w = l₂ ∨ d l₂ < d w := by
    intro w
    rcases all w with rfl | rfl | rfl | (rfl | rfl) | (rfl | rfl)
    · exact Or.inr (Or.inr (by linarith))
    · exact Or.inr (Or.inr (by linarith))
    · exact Or.inr (Or.inr (by linarith))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  -- all corners except `o`, `c`, `u₁`, `u₂` have a higher neighbor
  have easy : ∀ v, v = i ∨ v = l₁ ∨ v = l₂ → ∀ a c, S a v → S v c → d v < d a ∨ d v < d c := by
    rintro v (rfl | rfl | rfl) a' c' h h'
    · exact Or.inl (H.tail _ _ _ hoi h ▸ h3)
    · exact Or.inl (H.tail _ _ _ hil h ▸ h1)
    · exact H.other ho2 h h'
  have low : a = l₁ ∨ a = l₂ → UnimodalHeights S R d := by
    intro hl
    have hK : ∀ v ∈ R, v = o ∨ v = i ∨ v = l₁ ∨ v = l₂ := by
      have : R ⊆ {o, i, l₁, l₂} := by
        rcases hl with rfl | rfl
        · refine (H.conn {o, i, a} ⟨o, by simp, ho⟩ ?_).trans (by intro v; simp; clear * - pu pl hl1; tauto)
          intro v hv b hb
          simp only [mem_insert, mem_singleton] at hv ⊢
          rcases hv with rfl | rfl | rfl
          · exact Or.inr (Or.inl (H.head _ _ _ hb hoi))
          · exact Or.inr (Or.inr (H.head _ _ _ hb hil))
          · exact Or.inl (H.head _ _ _ hb hao)
        · have h12 : S l₁ a := (pl hl1 ha).resolve_right fun h =>
            ne_of_d (h1.trans h3) (H.head _ _ _ h hao)
          refine H.conn _ ⟨o, by simp, ho⟩ ?_
          intro v hv b hb
          simp only [mem_insert, mem_singleton] at hv ⊢
          rcases hv with rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inl (H.head _ _ _ hb hoi))
          · exact Or.inr (Or.inr (Or.inl (H.head _ _ _ hb hil)))
          · exact Or.inr (Or.inr (Or.inr (H.head _ _ _ hb h12)))
          · exact Or.inl (H.head _ _ _ hb hao)
      intro v hv
      simpa using this hv
    exact ⟨o, fun v hv hvo a' _ c' _ h h' => easy v ((hK v hv).resolve_left hvo) a' c' h h'⟩
  have high : d o < d a → UnimodalHeights S R d := by
    intro hda
    have hc5 : ∀ a' c', S a' c → S c c' → (d c < d a' ∨ d c < d c') ∨ (u₁ ∉ R ∧ u₂ ∉ R) := by
      intro a' c' h h'
      have fin : ∀ K : Finset (Fin 7), o ∈ K → (∀ a ∈ K, ∀ b, S a b → b ∈ K) →
          (∀ v ∈ K, d v ≤ d c) → u₁ ∉ R ∧ u₂ ∉ R := by
        intro K hoK hcl hle
        have hK := H.conn K ⟨o, hoK, ho⟩ hcl
        exact ⟨fun hu => absurd (hle _ (hK hu)) (not_le.2 h5), fun hu => absurd (hle _ (hK hu)) (not_le.2 h6)⟩
      rcases all a' with rfl | rfl | rfl | (rfl | rfl) | (rfl | rfl)
      · exact absurd (H.head _ _ _ hoi h) (ne_of_d (h3.trans h4))
      · exact absurd (H.head _ _ _ hil h) (ne_of_d (by linarith))
      · exact absurd h (H.no2 _ _ h)
      · rcases all c' with rfl | rfl | rfl | (rfl | rfl) | (rfl | rfl)
        · right
          refine fin {c', i, a', c} (by simp) ?_ ?_
          · intro v hv b hb
            simp only [mem_insert, mem_singleton] at hv ⊢
            rcases hv with rfl | rfl | rfl | rfl
            · exact Or.inr (Or.inl (H.head _ _ _ hb hoi))
            · exact Or.inr (Or.inr (Or.inl (H.head _ _ _ hb hil)))
            · exact Or.inr (Or.inr (Or.inr (H.head _ _ _ hb h)))
            · exact Or.inl (H.head _ _ _ hb h')
          · intro v hv
            simp only [mem_insert, mem_singleton] at hv
            rcases hv with rfl | rfl | rfl | rfl <;> linarith
        · exact absurd (H.tail _ _ _ hoi h') (ne_of_d h4)
        · exact absurd h' (H.no2 _ _ h')
        · exact absurd h (H.no2 _ _ h')
        · rcases pl hl1 (H.next_mem (H.next_mem hl1 h) h') with h7 | h7
          · exact absurd (H.head _ _ _ h7 h) (ne_of_d (by linarith))
          · exact absurd (H.tail _ _ _ h7 hil) (ne_of_d h2)
        · exact Or.inl (Or.inr h5)
        · exact Or.inl (Or.inr h6)
      · rcases all c' with rfl | rfl | rfl | (rfl | rfl) | (rfl | rfl)
        · right
          have ha'R : a' ∈ R := H.op.next_mem (H.op.next_mem ho h') h
          have h12 : S l₁ a' := (pl hl1 ha'R).resolve_right fun h7 =>
            absurd (H.head _ _ _ h7 h) (ne_of_d (by linarith))
          refine fin {c', i, l₁, a', c} (by simp) ?_ ?_
          · intro v hv b hb
            simp only [mem_insert, mem_singleton] at hv ⊢
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact Or.inr (Or.inl (H.head _ _ _ hb hoi))
            · exact Or.inr (Or.inr (Or.inl (H.head _ _ _ hb hil)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (H.head _ _ _ hb h12))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (H.head _ _ _ hb h))))
            · exact Or.inl (H.head _ _ _ hb h')
          · intro v hv
            simp only [mem_insert, mem_singleton] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl <;> linarith
        · exact absurd (H.tail _ _ _ hoi h') (ne_of_d h4)
        · exact absurd h' (H.no2 _ _ h')
        · exact absurd (H.tail _ _ _ hil h') (ne_of_d (h3.trans h4))
        · exact absurd h (H.no2 _ _ h')
        · exact Or.inl (Or.inr h5)
        · exact Or.inl (Or.inr h6)
      · exact Or.inl (Or.inl h5)
      · exact Or.inl (Or.inl h6)
    by_cases hU : u₁ ∈ R ∨ u₂ ∈ R
    · obtain ⟨p, -, hp, hp'⟩ := exists_top H pu hu hU
      refine ⟨p, fun v hv hvp a' _ c' _ h h' => ?_⟩
      rcases all v with rfl | rfl | rfl | (rfl | rfl) | hv'
      · exact Or.inl (H.tail _ _ _ hao h ▸ hda)
      · exact easy _ (Or.inl rfl) _ _ h h'
      · exact (hc5 _ _ h h').resolve_right (by clear * - pl pu hl1 low hU hp; tauto)
      · exact easy _ (Or.inr (Or.inl rfl)) _ _ h h'
      · exact easy _ (Or.inr (Or.inr rfl)) _ _ h h'
      · exact hp' v hv hv' hvp _ _ h h'
    · refine ⟨c, fun v hv hvp a' _ c' _ h h' => ?_⟩
      rcases all v with rfl | rfl | rfl | (rfl | rfl) | (rfl | rfl)
      · exact Or.inl (H.tail _ _ _ hao h ▸ hda)
      · exact easy _ (Or.inl rfl) _ _ h h'
      · exact absurd rfl hvp
      · exact easy _ (Or.inr (Or.inl rfl)) _ _ h h'
      · exact easy _ (Or.inr (Or.inr rfl)) _ _ h h'
      · exact absurd (Or.inl hv) hU
      · exact absurd (Or.inr hv) hU
  rcases all a with h | h | h | h | h | h
  · exact absurd (h ▸ hao) (fun h' : S o o => H.no2 _ _ h' h')
  · exact absurd (h ▸ hao) (H.no2 _ _ hoi)
  · exact high (h ▸ h4)
  · exact low h
  · exact high (h ▸ h4.trans h5)
  · exact high (h ▸ h4.trans h6)

/-- No low corner is on the rim. -/
theorem Rim.unimodal_no_low {o i c l₁ l₂ u₁ u₂ : Fin 7} (H : Rim S R)
    (all : ∀ v, v = o ∨ v = i ∨ v = c ∨ (v = l₁ ∨ v = l₂) ∨ (v = u₁ ∨ v = u₂)) (ho : o ∈ R)
    (hoi : S o i) (hl₁ : l₁ ∉ R) (hl₂ : l₂ ∉ R)
    (pu : u₁ ∈ R → u₂ ∈ R → S u₁ u₂ ∨ S u₂ u₁) (h3 : d i < d c)
    (h4 : d o < d c) (h5 : d c < d u₁) (h6 : d c < d u₂) (hu : d u₁ ≠ d u₂) : UnimodalHeights S R d := by
  have hi := H.next_mem ho hoi
  have ho' : ∀ a, S a o → d o < d a := by
    intro a h
    have ha := H.op.next_mem ho h
    rcases all a with rfl | rfl | rfl | (rfl | rfl) | (rfl | rfl)
    · exact absurd h (H.no2 _ _ h)
    · exact absurd h (H.no2 _ _ hoi)
    · exact h4
    · exact absurd ha hl₁
    · exact absurd ha hl₂
    · exact h4.trans h5
    · exact h4.trans h6
  have hi' : ∀ b, S i b → d i < d b := by
    intro a h
    have ha := H.next_mem hi h
    rcases all a with rfl | rfl | rfl | (rfl | rfl) | (rfl | rfl)
    · exact absurd h (H.no2 _ _ hoi)
    · exact absurd h (H.no2 _ _ h)
    · exact h3
    · exact absurd ha hl₁
    · exact absurd ha hl₂
    · exact h3.trans h5
    · exact h3.trans h6
  by_cases hU : u₁ ∈ R ∨ u₂ ∈ R
  · obtain ⟨p, -, hp, hp'⟩ := exists_top H pu hu hU
    refine ⟨p, fun v hv hvp a ha b hb h h' => ?_⟩
    rcases all v with rfl | rfl | rfl | (rfl | rfl) | hv'
    · exact Or.inl (ho' _ h)
    · exact Or.inr (hi' _ h')
    · by_contra hcon
      push Not at hcon
      have ha' : a = i := by
        rcases all a with rfl | rfl | rfl | (rfl | rfl) | (rfl | rfl)
        · exact absurd (H.head _ _ _ hoi h) (ne_of_d h3)
        · rfl
        · exact absurd h (H.no2 _ _ h)
        · exact absurd ha hl₁
        · exact absurd ha hl₂
        · linarith
        · linarith
      have hb' : b = o := by
        rcases all b with rfl | rfl | rfl | (rfl | rfl) | (rfl | rfl)
        · rfl
        · exact absurd (H.tail _ _ _ hoi h') (ne_of_d h4)
        · exact absurd h' (H.no2 _ _ h')
        · exact absurd hb hl₁
        · exact absurd hb hl₂
        · linarith
        · linarith
      subst ha' hb'
      have hK := H.conn {b, a, v} ⟨b, by simp, ho⟩ (by
        intro w hw x hx
        simp only [mem_insert, mem_singleton] at hw ⊢
        rcases hw with rfl | rfl | rfl
        · exact Or.inr (Or.inl (H.head _ _ _ hx hoi))
        · exact Or.inr (Or.inr (H.head _ _ _ hx h))
        · exact Or.inl (H.head _ _ _ hx h'))
      have hle : ∀ w ∈ R, d w ≤ d v := by
        intro w hw
        have := hK hw
        simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl | rfl <;> linarith
      rcases hU with hU | hU
      · linarith [hle _ hU]
      · linarith [hle _ hU]
    · exact absurd hv hl₁
    · exact absurd hv hl₂
    · exact hp' v hv hv' hvp _ _ h h'
  · refine ⟨c, fun v hv hvp a _ b _ h h' => ?_⟩
    rcases all v with rfl | rfl | rfl | (rfl | rfl) | (rfl | rfl)
    · exact Or.inl (ho' _ h)
    · exact Or.inr (hi' _ h')
    · exact absurd rfl hvp
    · exact absurd hv hl₁
    · exact absurd hv hl₂
    · exact absurd (Or.inl hv) hU
    · exact absurd (Or.inr hv) hU

/-- No high corner is on the rim, and the sides `c o` and `o i` do not have their lowest point at `o`. -/
theorem Rim.unimodal_no_high {o i c l₁ l₂ u₁ u₂ : Fin 7} (H : Rim S R)
    (all : ∀ v, v = o ∨ v = i ∨ v = c ∨ (v = l₁ ∨ v = l₂) ∨ (v = u₁ ∨ v = u₂))
    (hoi : S o i) (hco : S c o) (hu₁ : u₁ ∉ R) (hu₂ : u₂ ∉ R) (hl : d l₁ ≠ d l₂)
    (h1 : ∀ v, v = o ∨ v = i ∨ v = c → d l₁ < d v ∧ d l₂ < d v)
    (hio : d i ≠ d o) (hc : d c ≠ d o) (hlow : d i < d o ∨ d c < d o) : UnimodalHeights S R d := by
  have low : ∀ v ∈ R, v = l₁ ∨ v = l₂ → ∀ a ∈ R, ∀ b ∈ R, S a v → S v b → d v < d a ∨ d v < d b := by
    have key : ∀ l v, (∀ w, w = o ∨ w = i ∨ w = c → d v < d w) → (∀ w ∈ R, (w = o ∨ w = i ∨ w = c) ∨
        w = l ∨ w = v) → ∀ a ∈ R, ∀ b ∈ R, S a v → S v b → d v < d a ∨ d v < d b := by
      intro l v h1 h2 a ha b hb h h'
      rcases h2 a ha with h3 | rfl | rfl
      · exact Or.inl (h1 _ h3)
      · rcases h2 b hb with h3 | rfl | rfl
        · exact Or.inr (h1 _ h3)
        · exact absurd h (H.no2 _ _ h')
        · exact absurd h' (H.no2 _ _ h')
      · exact absurd h (H.no2 _ _ h)
    have hR : ∀ w ∈ R, (w = o ∨ w = i ∨ w = c) ∨ w = l₁ ∨ w = l₂ := by
      intro w hw
      rcases all w with h | h | h | h | rfl | rfl
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inr h
      · exact absurd hw hu₁
      · exact absurd hw hu₂
    rintro v - (rfl | rfl)
    · exact key l₂ v (fun w hw => (h1 w hw).1) fun w hw => (hR w hw).imp_right Or.symm
    · exact key l₁ v (fun w hw => (h1 w hw).2) hR
  have fin : ∀ p, (o ≠ p → d o < d c ∨ d o < d i) → (i ≠ p → d i < d o) → (c ≠ p → d c < d o) →
      UnimodalHeights S R d := by
    intro p h1 h2 h3
    refine ⟨p, fun v hv hvp a ha b hb h h' => ?_⟩
    rcases all v with rfl | rfl | rfl | hv' | rfl | rfl
    · exact (h1 hvp).imp (H.tail _ _ _ hco h ▸ id) (H.head _ _ _ hoi h' ▸ id)
    · exact Or.inl (H.tail _ _ _ hoi h ▸ h2 hvp)
    · exact Or.inr (H.head _ _ _ hco h' ▸ h3 hvp)
    · exact low v hv hv' a ha b hb h h'
    · exact absurd hv hu₁
    · exact absurd hv hu₂
  rcases hio.lt_or_gt with h2 | h2
  · rcases hc.lt_or_gt with h3 | h3
    · exact fin o (fun h => absurd rfl h) (fun _ => h2) fun _ => h3
    · exact fin c (fun _ => Or.inl h3) (fun _ => h2) fun h => absurd rfl h
  · exact fin i (fun _ => Or.inr h2) (fun h => absurd rfl h) fun _ => hlow.resolve_left h2.not_gt

/-- The rim of a view along a plane perpendicular to the edge `jk`. -/
theorem Rim.unimodal_edge {o j k a b : Fin 7} (H : Rim S R)
    (all : ∀ v ∈ R, v = o ∨ v = j ∨ v = k ∨ v = a ∨ v = b) (hkj : S k j)
    (ha : ∀ v ∈ R, S v a → v = j) (hb : ∀ v ∈ R, S b v → v = k)
    (h1 : d o < d a) (h2 : d a < d j) (h3 : d j < d k) (h4 : d b ≠ d k) : UnimodalHeights S R d := by
  have hoo : ∀ v ∈ R, d o < d v ∨ v = o ∨ v = b := by
    intro v hv
    rcases all v hv with rfl | rfl | rfl | rfl | rfl
    · tauto
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inl h1
    · tauto
  have ho : ∀ v ∈ R, ∀ w ∈ R, S v o → S o w → d o < d v ∨ d o < d w := by
    intro v hv w hw h h'
    rcases hoo v hv with h5 | rfl | rfl
    · exact Or.inl h5
    · exact absurd h (H.no2 _ _ h)
    · rcases hoo w hw with h6 | rfl | rfl
      · exact Or.inr h6
      · exact absurd h' (H.no2 _ _ h')
      · exact absurd h (H.no2 _ _ h')
  by_cases hp : b ∈ R ∧ d k < d b
  · refine ⟨b, fun v hv hvp a' ha' c' hc' h h' => ?_⟩
    rcases all v hv with rfl | rfl | rfl | rfl | rfl
    · exact ho _ ha' _ hc' h h'
    · exact Or.inl (H.tail _ _ _ hkj h ▸ h3)
    · obtain ⟨w, hw, hbw⟩ := H.next b hp.1
      rw [hb w hw hbw] at hbw
      exact Or.inl (H.tail _ _ _ hbw h ▸ hp.2)
    · exact Or.inl (ha _ ha' h ▸ h2)
    · exact absurd rfl hvp
  · refine ⟨k, fun v hv hvp a' ha' c' hc' h h' => ?_⟩
    rcases all v hv with rfl | rfl | rfl | rfl | rfl
    · exact ho _ ha' _ hc' h h'
    · exact Or.inl (H.tail _ _ _ hkj h ▸ h3)
    · exact absurd rfl hvp
    · exact Or.inl (ha _ ha' h ▸ h2)
    · exact Or.inr (hb _ hc' h' ▸ lt_of_le_of_ne (not_lt.1 fun h5 => hp ⟨hv, h5⟩) h4)

/-! ### The rim of a generic view -/

section View

variable {x : Fin 7 → ℝ³} {u : ℝ³}

theorem exists_unimodal (hgen : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      Minimality.det3 (x b - x a) (x c - x a) u ≠ 0) {a b : Fin 7} (h : IsSide x u a b) :
    ∃ R, Rim (IsSide x u) R ∧ a ∈ R ∧ b ∈ R ∧
      (UnimodalHeights (IsSide x u) R (fun v => ⟪x v, u⟫) → Minimality.HasInwardMotion (univ.image x)) ∧
      (UnimodalHeights (IsSide x u) R (fun v => -⟪x v, u⟫) → Minimality.HasInwardMotion (univ.image x)) := by
  classical
  have hinj : Function.Injective x := by
    intro i j hij
    by_contra hne
    obtain ⟨k, h1, h2⟩ : ∃ k, i ≠ k ∧ j ≠ k :=
      (by decide : ∀ i j : Fin 7, ∃ k, i ≠ k ∧ j ≠ k) i j
    refine hgen i j k hne h1 h2 ?_
    rw [hij, Minimality.det3_expand]; simp
  have hu : u ≠ 0 := by
    rintro rfl
    exact hgen 0 1 2 (by decide) (by decide) (by decide) (by simp [Minimality.det3])
  obtain ⟨k, _, l, hk, hl, hs, h0⟩ := exists_rim hgen h (by simp)
  have : Fact (1 < k) := ⟨by omega⟩
  have hmem : ∀ i, l i ∈ univ.image l := fun i => mem_image_of_mem l (mem_univ i)
  have no2 : ∀ a b, IsSide x u a b → ¬ IsSide x u b a := by
    intro a b h1 h2
    obtain ⟨c, hc1, hc2⟩ : ∃ k, k ≠ a ∧ k ≠ b :=
      (by decide : ∀ a b : Fin 7, ∃ k, k ≠ a ∧ k ≠ b) a b
    have h3 := h1.2 c hc1 hc2
    have h4 := h2.2 c hc2 hc1
    rw [det3_flip] at h3
    linarith
  have unimodal : ∀ d, UnimodalHeights (IsSide x u) (univ.image l) d → ∃ p, ∀ i, i ≠ p →
      d (l i) < d (l (i - 1)) ∨ d (l i) < d (l (i + 1)) := by
    rintro d ⟨p, hp⟩
    have key : ∀ i, l i ≠ p → d (l i) < d (l (i - 1)) ∨ d (l i) < d (l (i + 1)) := fun i hi =>
      hp _ (hmem i) hi _ (hmem _) _ (hmem _) (by simpa using hs (i - 1)) (hs i)
    by_cases hpl : ∃ i, l i = p
    · obtain ⟨i, hi⟩ := hpl
      exact ⟨i, fun j hj => key j fun e => hj (hl (e.trans hi.symm))⟩
    · push Not at hpl
      exact ⟨0, fun j _ => key j (hpl j)⟩
  refine ⟨univ.image l, ⟨?_, ?_, fun _ _ _ h1 h2 => h1.head_unique h2,
    fun _ _ _ h1 h2 => h1.tail_unique h2, no2, ?_⟩, h0 ▸ hmem 0, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨i, -, rfl⟩ := mem_image.1 hv
    exact ⟨_, hmem (i + 1), hs i⟩
  · intro v hv
    obtain ⟨i, -, rfl⟩ := mem_image.1 hv
    exact ⟨_, hmem (i - 1), by simpa using hs (i - 1)⟩
  · rintro K ⟨v, hvK, hv⟩ hcl w hw
    obtain ⟨i, -, rfl⟩ := mem_image.1 hv
    obtain ⟨j, -, rfl⟩ := mem_image.1 hw
    have : ∀ m : ℕ, l (i + m) ∈ K := by
      intro m
      induction m with
      | zero => simpa using hvK
      | succ m ih =>
        have := hcl _ ih _ (hs _)
        rwa [add_assoc, ← Nat.cast_succ] at this
    have := this (j - i).val
    rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this
  · have h1 := hs 0
    rw [h0] at h1
    exact h.head_unique h1 ▸ hmem _
  · intro hd
    obtain ⟨p, hp⟩ := unimodal _ hd
    refine hasInwardMotion_of_lexView _ u 0 0 hu hk (x ∘ l)
      (fun i => mem_image_of_mem x (mem_univ _)) (fun i j h1 h2 => Or.inl ?_) (fun y hy h i => Or.inl ?_)
      ⟨p, fun i hi => (hp i hi).imp (fun h => Or.inl ?_) (fun h => Or.inl ?_)⟩
    · exact (hs i).2 _ (hl.ne h1) (hl.ne h2)
    · obtain ⟨w, -, rfl⟩ := mem_image.1 hy
      exact (hs i).2 _ (fun e => h i (e ▸ rfl)) (fun e => h (i + 1) (e ▸ rfl))
    · simpa [inner_sub_left] using h
    · simpa [inner_sub_left] using h
  · intro hd
    obtain ⟨p, hp⟩ := unimodal _ hd
    have flip : ∀ a b v, IsSide x u a b → v ≠ a → v ≠ b →
        0 < Minimality.det3 (x a - x b) (x v - x b) (-u) := by
      intro a b v h1 h2 h3
      have := h1.2 v h2 h3
      rw [det3_flip] at this
      rw [Minimality.det3, inner_neg_right]
      exact this
    have e1 : ∀ i : ZMod k, -(i + 1) + 1 = -i := fun i => by ring
    have e2 : ∀ i : ZMod k, -(i - 1) = -i + 1 := fun i => by ring
    have e3 : ∀ i : ZMod k, -(i + 1) = -i - 1 := fun i => by ring
    refine hasInwardMotion_of_lexView _ (-u) 0 0 (neg_ne_zero.2 hu) hk (fun i => x (l (-i)))
      (fun i => mem_image_of_mem x (mem_univ _)) (fun i j h1 h2 => Or.inl ?_) (fun y hy h i => Or.inl ?_)
      ⟨-p, fun i hi => (hp (-i) (fun e => hi (by rw [← e, neg_neg]))).symm.imp (fun h => Or.inl ?_)
        (fun h => Or.inl ?_)⟩
    · exact flip _ _ _ (e1 i ▸ hs (-(i + 1))) (hl.ne (neg_injective.ne h2)) (hl.ne (neg_injective.ne h1))
    · obtain ⟨w, -, rfl⟩ := mem_image.1 hy
      exact flip _ _ _ (e1 i ▸ hs (-(i + 1))) (fun e => h (i + 1) (e ▸ rfl)) (fun e => h i (e ▸ rfl))
    · simp only [e2, inner_neg_right, inner_sub_left]; linarith
    · simp only [e3, inner_neg_right, inner_sub_left]; linarith

/-- A vertex inside a triangle of the shadow is not on the rim. -/
theorem not_isSide_of_inside {a b c v s : Fin 7} (h1 : 0 < Minimality.det3 (x b - x a) (x v - x a) u)
    (h2 : 0 < Minimality.det3 (x c - x b) (x v - x b) u)
    (h3 : 0 < Minimality.det3 (x a - x c) (x v - x c) u) : ¬ IsSide x u v s := by
  intro h
  have hz : ∀ y w : ℝ³, Minimality.det3 y y w = 0 := fun y w => by
    rw [Minimality.det3_expand]; ring
  have hz' : ∀ y w : ℝ³, Minimality.det3 y 0 w = 0 := fun y w => by
    rw [Minimality.det3_expand]; simp
  have hva : a ≠ v := by rintro rfl; simp [hz'] at h1
  have hvb : b ≠ v := by rintro rfl; simp [hz'] at h2
  have hvc : c ≠ v := by rintro rfl; simp [hz'] at h3
  have hab : a ≠ b := by rintro rfl; simp [Minimality.det3_expand] at h1
  have nn : ∀ w, w ≠ v → 0 ≤ Minimality.det3 (x s - x v) (x w - x v) u ∧
      (w ≠ s → 0 < Minimality.det3 (x s - x v) (x w - x v) u) := by
    intro w hw
    by_cases hws : w = s
    · exact ⟨by rw [hws, hz], fun h => absurd hws h⟩
    · exact ⟨(h.2 w hw hws).le, fun _ => h.2 w hw hws⟩
  have key : Minimality.det3 (x c - x b) (x v - x b) u * Minimality.det3 (x s - x v) (x a - x v) u +
      Minimality.det3 (x a - x c) (x v - x c) u * Minimality.det3 (x s - x v) (x b - x v) u +
      Minimality.det3 (x b - x a) (x v - x a) u * Minimality.det3 (x s - x v) (x c - x v) u = 0 := by
    simp only [Minimality.det3_expand, PiLp.sub_apply]; ring
  have ha := mul_nonneg h2.le (nn a hva).1
  have hb := mul_nonneg h3.le (nn b hvb).1
  have hc := mul_nonneg h1.le (nn c hvc).1
  by_cases has : a = s
  · have := mul_pos h3 ((nn b hvb).2 (has ▸ hab.symm))
    linarith
  · have := mul_pos h2 ((nn a hva).2 has)
    linarith

theorem ev_step {a : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (h : 0 < a ∨ a = 0 ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < g ε) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < a + ε * g ε := by
  rcases h with h | ⟨rfl, h⟩
  · have hc : Continuous fun ε => a + ε * g ε := by fun_prop
    exact (hc.continuousAt.eventually (lt_mem_nhds (by simpa using h))).filter_mono nhdsWithin_le_nhds
  · filter_upwards [h, self_mem_nhdsWithin] with ε h1 h2
    rw [zero_add]; exact mul_pos h2 h1

theorem ev_pos {a b c e : ℝ} (h : LexPos3 a b c ∨ a = 0 ∧ b = 0 ∧ c = 0 ∧ 0 < e) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < a + ε * (b + ε * (c + ε * e)) := by
  have h3 : 0 < c ∨ c = 0 ∧ 0 < e → ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < c + ε * e := fun h =>
    ev_step (g := fun _ => e) (by fun_prop) (h.imp_right fun h => ⟨h.1, Eventually.of_forall fun _ => h.2⟩)
  have h2 : 0 < b ∨ b = 0 ∧ (0 < c ∨ c = 0 ∧ 0 < e) → ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < b + ε * (c + ε * e) :=
    fun h => ev_step (by fun_prop) (h.imp_right fun h => ⟨h.1, h3 h.2⟩)
  refine ev_step (by fun_prop) ?_
  rcases h with (h | ⟨h, h' | ⟨h', h''⟩⟩) | ⟨h, h', h'', h'''⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, h2 (Or.inl h')⟩
  · exact Or.inr ⟨h, h2 (Or.inr ⟨h', Or.inl h''⟩)⟩
  · exact Or.inr ⟨h, h2 (Or.inr ⟨h', Or.inr ⟨h'', h'''⟩⟩)⟩

/-- For finitely many vectors `y ≠ 0` there is a view next to `u₀` with `⟪y, u⟫ ≠ 0`, such that `u₁` and
`u₂` break the ties. -/
theorem exists_generic {ι : Type*} [Finite ι] (y : ι → ℝ³) (u₀ u₁ u₂ : ℝ³) :
    ∃ u : ℝ³, ∀ i, (y i ≠ 0 → ⟪y i, u⟫ ≠ 0) ∧
      (LexPos3 ⟪y i, u₀⟫ ⟪y i, u₁⟫ ⟪y i, u₂⟫ → 0 < ⟪y i, u⟫) := by
  obtain ⟨w, -, hw⟩ := Minimality.exists_avoid_kernels (ι := {i // y i ≠ 0}) (fun i => innerₗ ℝ³ (y i))
    (fun i h => i.2 (by simpa using congrArg (fun φ => φ (y i)) h)) isOpen_univ Set.univ_nonempty
  have e : ∀ i (ε : ℝ), ⟪y i, u₀ + ε • (u₁ + ε • (u₂ + ε • w))⟫ =
      ⟪y i, u₀⟫ + ε * (⟪y i, u₁⟫ + ε * (⟪y i, u₂⟫ + ε * ⟪y i, w⟫)) := fun i ε => by
    simp only [inner_add_right, real_inner_smul_right]
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, (y i ≠ 0 → ⟪y i, u₀ + ε • (u₁ + ε • (u₂ + ε • w))⟫ ≠ 0) ∧
      (LexPos3 ⟪y i, u₀⟫ ⟪y i, u₁⟫ ⟪y i, u₂⟫ → 0 < ⟪y i, u₀ + ε • (u₁ + ε • (u₂ + ε • w))⟫) := by
    refine eventually_all.2 fun i => ?_
    simp only [e]
    refine Eventually.and ?_ ?_
    · by_cases hy : y i = 0
      · exact Eventually.of_forall fun _ h => absurd hy h
      have hw' : ⟪y i, w⟫ ≠ 0 := hw ⟨i, hy⟩
      generalize ⟪y i, u₀⟫ = a at *
      generalize ⟪y i, u₁⟫ = b at *
      generalize ⟪y i, u₂⟫ = c at *
      generalize ⟪y i, w⟫ = f at *
      have : (LexPos3 a b c ∨ a = 0 ∧ b = 0 ∧ c = 0 ∧ 0 < f) ∨
          (LexPos3 (-a) (-b) (-c) ∨ -a = 0 ∧ -b = 0 ∧ -c = 0 ∧ 0 < -f) := by
        simp only [LexPos3, neg_eq_zero, neg_pos]
        rcases lt_trichotomy a 0 with h | h | h <;> rcases lt_trichotomy b 0 with h' | h' | h' <;>
          rcases lt_trichotomy c 0 with h'' | h'' | h'' <;> rcases hw'.lt_or_gt with h3 | h3 <;>
            (clear * - h h' h'' h3; tauto)
      rcases this with h | h
      · exact (ev_pos h).mono fun _ h _ => h.ne'
      · refine (ev_pos h).mono fun ε h _ h' => ?_
        linarith
    · by_cases h : LexPos3 ⟪y i, u₀⟫ ⟪y i, u₁⟫ ⟪y i, u₂⟫
      · exact (ev_pos (Or.inl h)).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h' => absurd h' h
  obtain ⟨ε, hε⟩ := h1.exists
  exact ⟨_, hε⟩

end View

end HubRim

end MinimalityExtra
