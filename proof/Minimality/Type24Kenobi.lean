module

public import Minimality.Type24OffOB1Final
public import Minimality.LevelChord

/-!
# Type24Kenobi

Kenobi skeleton for type 24 OB1. A generic level-chord letter at the foot of the apex of a facet (LCRows, isRupert_of_LCRows, LC4 form lcRows_of_four), LCTriAny (some facet, chord, apex satisfies the letter), instances LC046_06 / LC012_02 / LC025_02 / LC235_23 (facet indices 4, 0, 2, 6 of s0x_S24), the named residue KenobiOpen, kenobi (OB1 hole points are Rupert given KenobiOpen) and open24Rupert_of_kenobi (type 24 open statement reduced to KenobiOpen). Design: nopert229 notes/OB1-CLOSURE-DESIGN.md, OB1-FACECHORD-PLAN.md.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.Stmt

namespace Minimality.T24.Kenobi

/-- Ratio of the foot of `C` on line `AB`: `lam = <A - C, A - B> / |A - B|^2`. -/
noncomputable def footLam (A B C : ℝ³) : ℝ := ⟪A - C, A - B⟫ / ⟪A - B, A - B⟫

/-- The foot vector `m = (1 - lam)(A - C) + lam (B - C) = A - C - lam (A - B)`. -/
noncomputable def footVec (A B C : ℝ³) : ℝ³ :=
  (1 - footLam A B C) • (A - C) + footLam A B C • (B - C)

theorem footVec_eq (A B C : ℝ³) : footVec A B C = (A - C) - footLam A B C • (A - B) := by
  unfold footVec
  module

/-- tie: `<A, m> = <B, m>`. -/
theorem footVec_tie {A B C : ℝ³} (h : A ≠ B) : ⟪A, footVec A B C⟫ = ⟪B, footVec A B C⟫ := by
  have hAB : ⟪A - B, A - B⟫ ≠ 0 := (real_inner_self_pos.2 (sub_ne_zero.2 h)).ne'
  have key : ⟪A - B, footVec A B C⟫ = 0 := by
    rw [footVec_eq, inner_sub_right, inner_smul_right]
    unfold footLam
    rw [real_inner_comm]; field_simp; ring
  rw [inner_sub_left, sub_eq_zero] at key
  exact key

/-- `<n, m> = 0` when `n` is orthogonal to `A - C` and `B - C`. -/
theorem footVec_perp {n A B C : ℝ³} (hA : ⟪n, A - C⟫ = 0) (hB : ⟪n, B - C⟫ = 0) :
    ⟪n, footVec A B C⟫ = 0 := by
  unfold footVec
  rw [inner_add_right, inner_smul_right, inner_smul_right, hA, hB]; ring

/-- Facet relations: for `a b c ∈ S f`, the three differences are orthogonal to `F.N f`. -/
theorem kfacet_perp {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {f : Fin 9} {p q : Fin 7}
    (hp : p ∈ s0x_S24 f) (hq : q ∈ s0x_S24 f) : ⟪F.N f, x p - x q⟫ = 0 := by
  rw [F.inner_sub, F.zero f p hp, F.zero f q hq]; simp

theorem kfacet_le {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {f : Fin 9} {a : Fin 7}
    (ha : a ∈ s0x_S24 f) (q : Fin 7) : ⟪F.N f, x q⟫ ≤ ⟪F.N f, x a⟫ := by
  have := F.le f q
  have h2 := F.inner_sub f q a
  rw [F.zero f a ha] at h2
  rw [inner_sub_right] at h2; linarith

theorem kkfacet_level {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {f : Fin 9} {a : Fin 7}
    (ha : a ∈ s0x_S24 f) (q : Fin 7) (h : ⟪F.N f, x q⟫ = ⟪F.N f, x a⟫) : q ∈ s0x_S24 f := by
  by_contra hq
  have h2 := F.inner_sub f q a
  have h3 := F.neg f q hq
  rw [F.zero f a ha, inner_sub_right, h] at h2; linarith

/-- The hypothesis bundle of the level-chord letter on facet `f`, chord `a`-`b`, apex `c`:
a rim `r : ZMod (N+1) → Fin 7` starting `a, b`, a side `s`, an orientation `σ`, and the rows
`hdir`, `hF`, `hR`, `hU` at the foot view. -/
def LCRows {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (f : Fin 9) (a b c : Fin 7) : Prop :=
  ∃ (N : ℕ) (_ : NeZero N) (r : ZMod (N + 1) → Fin 7) (σ s : ℝ),
    2 ≤ N ∧ (σ = 1 ∨ σ = -1) ∧ r 0 = a ∧ r 1 = b ∧
    0 < σ * det3 (F.N f) (x b - x a) (footVec (x a) (x b) (x c)) ∧
    (∀ q ∈ s0x_S24 f, x q ≠ x a → x q ≠ x b → 0 < s * det3 (x b - x a) (x q - x a) (F.N f)) ∧
    (∀ i : ZMod (N + 1), i ≠ 0 → ∀ q : Fin 7, x q ≠ x (r i) → x q ≠ x (r (i + 1)) →
      0 < σ * det3 (x (r (i + 1)) - x (r i)) (x q - x (r i)) (footVec (x a) (x b) (x c))) ∧
    IsCyclicUnimodal (skipAt (fun i => ⟪x (r i), footVec (x a) (x b) (x c)⟫) 0)

/-- **Kenobi level-chord letter** (generic): triangle-or-larger facet `f ∋ a, b, c`, chord `a-b`, view the
foot of `c` on `ab`. -/
theorem isRupert_of_LCRows {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {f : Fin 9} {a b c : Fin 7}
    (ha : a ∈ s0x_S24 f) (hb : b ∈ s0x_S24 f) (hc : c ∈ s0x_S24 f)
    (h : LCRows F f a b c) : IsRupert (univ.image x) := by
  obtain ⟨N, hNZ, r, σ, s, hN, hσ, hr0, hr1, hdir, hF, hR, hU⟩ := h
  set m := footVec (x a) (x b) (x c) with hm
  have hnb : F.N f ≠ 0 := by
    rintro e; rw [e] at hdir; simp [det3_expand] at hdir
  have hm0 : m ≠ 0 := by
    intro e; rw [e] at hdir; simp [det3_expand] at hdir
  have hab : x a ≠ x b := by
    intro e; rw [e] at hdir; simp [det3_expand] at hdir
  have hperp : ⟪F.N f, m⟫ = 0 :=
    footVec_perp (kfacet_perp F ha hc) (kfacet_perp F hb hc)
  have htie : ⟪x (r 0), m⟫ = ⟪x (r 1), m⟫ := by rw [hr0, hr1]; exact footVec_tie hab
  refine isRupert_levelChord (univ.image x) (F.N f) m ⟪F.N f, x a⟫ σ s hσ hnb hm0 hperp ?_ hN
    (fun i => x (r i)) (fun i => mem_image_of_mem x (mem_univ _)) ?_ ?_ ?_ ?_ ?_ htie hU
  · intro y hy
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hy
    exact kfacet_le F ha q
  · simp only [hr0]
  · have := kfacet_perp F hb ha
    rw [inner_sub_right] at this
    simp only [hr1]; linarith
  · simpa only [hr0, hr1] using hdir
  · intro y hy hyl hy0 hy1
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hy
    simp only [hr0, hr1] at hy0 hy1 ⊢
    exact hF q (kkfacet_level F ha q hyl) hy0 hy1
  · intro i hi y hy h1 h2
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hy
    exact hR i hi q h1 h2

/-- LC4 form (`isRupert_levelChord_four`): a 4-rim with distinct merged depths. -/
theorem lcRows_of_four {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {f : Fin 9} {a b c : Fin 7}
    (r : ZMod 4 → Fin 7) (σ s : ℝ) (hσ : σ = 1 ∨ σ = -1) (hr0 : r 0 = a) (hr1 : r 1 = b)
    (hdir : 0 < σ * det3 (F.N f) (x b - x a) (footVec (x a) (x b) (x c)))
    (hF : ∀ q ∈ s0x_S24 f, x q ≠ x a → x q ≠ x b → 0 < s * det3 (x b - x a) (x q - x a) (F.N f))
    (hR : ∀ i : ZMod 4, i ≠ 0 → ∀ q : Fin 7, x q ≠ x (r i) → x q ≠ x (r (i + 1)) →
      0 < σ * det3 (x (r (i + 1)) - x (r i)) (x q - x (r i)) (footVec (x a) (x b) (x c)))
    (hdist : Function.Injective
      (skipAt (m := 3) (fun i => ⟪x (r i), footVec (x a) (x b) (x c)⟫) 0)) :
    LCRows F f a b c :=
  ⟨3, inferInstance, r, σ, s, by norm_num, hσ, hr0, hr1, hdir, hF, hR, isCyclicUnimodal_three _ hdist⟩

/-- The three kenobi letters (facet index in `s0x_S24`: 0 = 012, 2 = 025, 4 = 046). -/
def LC046_06 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop := LCRows F 4 0 6 4
def LC012_02 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop := LCRows F 0 0 2 1
def LC025_02 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop := LCRows F 2 0 2 5

theorem kenobi_lc_046_06 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (h : LC046_06 F) :
    IsRupert (univ.image x) :=
  isRupert_of_LCRows F (f := 4) (by decide) (by decide) (by decide) h

theorem kenobi_lc_012_02 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (h : LC012_02 F) :
    IsRupert (univ.image x) :=
  isRupert_of_LCRows F (f := 0) (by decide) (by decide) (by decide) h

theorem kenobi_lc_025_02 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (h : LC025_02 F) :
    IsRupert (univ.image x) :=
  isRupert_of_LCRows F (f := 2) (by decide) (by decide) (by decide) h

/-- The fourth instance: facet 235 (index 6), chord 2-3, apex 5. -/
def LC235_23 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop := LCRows F 6 2 3 5

theorem kenobi_lc_235_23 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (h : LC235_23 F) :
    IsRupert (univ.image x) :=
  isRupert_of_LCRows F (f := 6) (by decide) (by decide) (by decide) h

/-- The generic letter: SOME facet `f` of `s0x_S24` with an ordered chord `a-b` and a third vertex `c`
of `f` (apex; for a triangle facet the third vertex) satisfies the level-chord rows at the foot view. -/
def LCTriAny {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∃ (f : Fin 9) (a b c : Fin 7), a ∈ s0x_S24 f ∧ b ∈ s0x_S24 f ∧ c ∈ s0x_S24 f ∧ LCRows F f a b c

theorem isRupert_of_LCTriAny {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (h : LCTriAny F) :
    IsRupert (univ.image x) := by
  obtain ⟨f, a, b, c, ha, hb, hc, h⟩ := h
  exact isRupert_of_LCRows F ha hb hc h

theorem lcTriAny_of_046_06 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (h : LC046_06 F) : LCTriAny F :=
  ⟨4, 0, 6, 4, by decide, by decide, by decide, h⟩
theorem lcTriAny_of_012_02 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (h : LC012_02 F) : LCTriAny F :=
  ⟨0, 0, 2, 1, by decide, by decide, by decide, h⟩
theorem lcTriAny_of_025_02 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (h : LC025_02 F) : LCTriAny F :=
  ⟨2, 0, 2, 5, by decide, by decide, by decide, h⟩
theorem lcTriAny_of_235_23 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (h : LC235_23 F) : LCTriAny F :=
  ⟨6, 2, 3, 5, by decide, by decide, by decide, h⟩

/-- [OPEN] The kenobi residue: no hole point on OB1 escapes every level-chord letter. -/
def KenobiOpen : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), H24K.SAT.OB1 x → Hole24 x F → ¬ LCTriAny F → False

theorem kenobi (hK : KenobiOpen) (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x)
    (hO : H24K.SAT.OB1 x) (hH : Hole24 x F) : IsRupert (univ.image x) := by
  by_cases h : LCTriAny F
  · exact isRupert_of_LCTriAny F h
  exact (hK x F hO hH h).elim

/-- Type 24 is closed once `KenobiOpen` holds (the OB1 branch of `open24Rupert_of_OpenOB1` by `kenobi`). -/
theorem open24Rupert_of_kenobi (hK : KenobiOpen) : Open24Rupert := by
  intro x fs hh hH
  by_cases hO : H24K.SAT.OB1 x
  · exact kenobi hK x _ hO hH
  rcases Minimality.T24.OSpec.all28_or_rupert_of_hole hH hO with r | hr
  · exact r
  exact Minimality.T24.OSpec.resW_dispatch_final hH hO hr

end Minimality.T24.Kenobi
