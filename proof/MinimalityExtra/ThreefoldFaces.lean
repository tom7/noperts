module

public import MinimalityExtra.ThreefoldNormalForm

/-!
# Solids with seven faces and a symmetry of order three are locally Rupert

The solid is an intersection of seven half-spaces, and none of them is redundant. An isometry that maps the solid to itself permutes the half-spaces.
With the normal form of `ThreefoldNormalForm` the statement follows from the three covers by boxes.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset MinimalityExtra.ThreefoldBoxes

namespace MinimalityExtra.ThreefoldNormalForm

/-- A small step in any direction keeps finitely many strict inequalities. -/
theorem exists_step {κ : Type*} [Finite κ] {q : κ → Prop} {a : κ → ℝ} (b : κ → ℝ) (h : ∀ j, q j → a j < 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ j, q j → a j + ε * b j ≤ 0 := by
  have h1 : ∀ j, ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), q j → a j + ε * b j ≤ 0 := fun j => by
    by_cases hj : q j
    · have hc : Continuous fun ε : ℝ => a j + ε * b j := by fun_prop
      have h2 : ∀ᶠ ε : ℝ in nhds 0, a j + ε * b j < 0 := (hc.tendsto 0).eventually (gt_mem_nhds (by simpa using h j hj))
      exact (h2.filter_mono nhdsWithin_le_nhds).mono fun ε h3 _ => h3.le
    · exact Filter.Eventually.of_forall fun ε h3 => absurd h3 hj
  obtain ⟨ε, h2, h3⟩ := ((Filter.eventually_all.2 h1).and self_mem_nhdsWithin).exists
  exact ⟨ε, h3, h2⟩

/-- **An isometry permutes the half-spaces.** The unit normals are `n i`, no half-space is redundant, and the isometry `g` with `g ^ 3 = 1` maps the
solid to itself. -/
theorem exists_image {κ : Type*} [Finite κ] {n : κ → ℝ³} {c : κ → ℝ} (hn : ∀ i, ⟪n i, n i⟫ = 1) {o : ℝ³} (ho : ∀ i, ⟪n i, o⟫ < c i)
    (hr : ∀ i, ∃ x, c i < ⟪n i, x⟫ ∧ ∀ j, j ≠ i → ⟪n j, x⟫ ≤ c j) {g : ℝ³ → ℝ³} {L : ℝ³ →ₗᵢ[ℝ] ℝ³} (hg : ∀ x, g x = L x + g 0)
    (hg3 : ∀ x, g (g (g x)) = x) (hL : ∀ x, L (L (L x)) = x) (hK : ∀ x, (∀ i, ⟪n i, x⟫ ≤ c i) → ∀ i, ⟪n i, g x⟫ ≤ c i) (i : κ) :
    ∃ j, L (n i) = n j ∧ c j = c i + ⟪n j, g 0⟫ := by
  -- a point in the inside of the face `i`
  obtain ⟨y, hy, hy'⟩ : ∃ y, ⟪n i, y⟫ = c i ∧ ∀ j, j ≠ i → ⟪n j, y⟫ < c j := by
    obtain ⟨x, hx, hx'⟩ := hr i
    have h0 : 0 < ⟪n i, x⟫ - ⟪n i, o⟫ := by linarith [ho i]
    set t := (c i - ⟪n i, o⟫) / (⟪n i, x⟫ - ⟪n i, o⟫) with ht
    have ht0 : 0 < t := div_pos (by linarith [ho i]) h0
    have ht1 : t < 1 := (div_lt_one h0).2 (by linarith)
    have k : ∀ j, ⟪n j, o + t • (x - o)⟫ = ⟪n j, o⟫ + t * (⟪n j, x⟫ - ⟪n j, o⟫) := fun j => by
      rw [inner_add_right, inner_smul_right, inner_sub_right]
    refine ⟨o + t • (x - o), ?_, fun j hj => ?_⟩
    · rw [k, ht, div_mul_cancel₀ _ h0.ne']; ring
    · rw [k]; nlinarith [mul_pos (sub_pos.2 ht1) (sub_pos.2 (ho j)), mul_nonneg ht0.le (sub_nonneg.2 (hx' j hj))]
  have hgadd : ∀ x w : ℝ³, g (x + w) = g x + L w := fun x w => by rw [hg (x + w), hg x, map_add]; abel
  have hyK : ∀ j, ⟪n j, y⟫ ≤ c j := fun j => by
    by_cases e : j = i
    · rw [e, hy]
    · exact (hy' j e).le
  -- the image of this point is on some face
  obtain ⟨j, hj⟩ : ∃ j, ⟪n j, g y⟫ = c j := by
    by_contra hc
    push Not at hc
    obtain ⟨ε, hε, h1⟩ := exists_step (q := fun _ : κ => True) (a := fun j => ⟪n j, g y⟫ - c j) (fun j => ⟪n j, L (n i)⟫)
      fun j _ => sub_neg.2 (lt_of_le_of_ne (hK y hyK j) (hc j))
    have h2 : ∀ j, ⟪n j, g (y + ε • n i)⟫ ≤ c j := fun j => by
      rw [hgadd, map_smul, inner_add_right, inner_smul_right]; linarith [h1 j trivial]
    have h3 := hK _ (hK _ h2) i
    rw [hg3, inner_add_right, inner_smul_right, hy, hn] at h3
    linarith
  have hin : ∀ w, ⟪n i, w⟫ ≤ 0 → ⟪n j, L w⟫ ≤ 0 := fun w hw => by
    obtain ⟨ε, hε, h1⟩ := exists_step (q := fun k => k ≠ i) (a := fun k => ⟪n k, y⟫ - c k) (fun k => ⟪n k, w⟫) fun k hk => sub_neg.2 (hy' k hk)
    have h2 := hK (y + ε • w) (fun k => by
      rw [inner_add_right, inner_smul_right]
      by_cases e : k = i
      · rw [e, hy]; nlinarith
      · linarith [h1 k e]) j
    rw [hgadd, map_smul, inner_add_right, inner_smul_right, hj] at h2
    by_contra h3
    nlinarith [mul_pos hε (not_le.1 h3)]
  set m := L (L (n j)) with hm
  have hmw : ∀ w, ⟪n j, L w⟫ = ⟪m, w⟫ := fun w => by rw [← L.inner_map_map, ← L.inner_map_map, hL]
  have hm1 : ⟪m, m⟫ = 1 := by rw [hm, L.inner_map_map, L.inner_map_map, hn]
  have hc := real_inner_comm m (n i)
  have a1 := hin (-n i) (by rw [inner_neg_right, hn]; norm_num)
  have a2 := hin (m - ⟪n i, m⟫ • n i) (by rw [inner_sub_right, inner_smul_right, hn]; linarith)
  rw [hmw, inner_neg_right] at a1
  rw [hmw, inner_sub_right, inner_smul_right, hm1] at a2
  have a3 : ⟪m - n i, m - n i⟫ ≤ 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hm1, hn]
    by_contra h3
    nlinarith
  have hmi : m = n i := sub_eq_zero.1 (inner_self_eq_zero.1 (le_antisymm a3 real_inner_self_nonneg))
  have hLi : L (n i) = n j := by rw [← hmi, hm, hL]
  refine ⟨j, hLi, ?_⟩
  rw [← hj, hg y, inner_add_right, ← hy, ← L.inner_map_map (n i) y, hLi]

/-- An isometry of order three with a fixed unit vector `e` turns the plane perpendicular to `e` by a third of a turn. -/
theorem sum_eq_zero {L : ℝ³ →ₗᵢ[ℝ] ℝ³} (hL : ∀ x, L (L (L x)) = x) (hL1 : ∃ x, L x ≠ x) {e : ℝ³} (he : ⟪e, e⟫ = 1) (hLe : L e = e)
    {x : ℝ³} (hx : ⟪x, e⟫ = 0) : x + L x + L (L x) = 0 := by
  by_contra hs
  set f := x + L x + L (L x) with hf
  have hLf : L f = f := by rw [hf, map_add, map_add, hL]; abel
  have hLxe : ∀ y, ⟪L y, e⟫ = ⟪y, e⟫ := fun y => by conv_lhs => rw [← hLe]
                                                    exact L.inner_map_map _ _
  have hfe : ⟪f, e⟫ = 0 := by rw [hf, inner_add_left, inner_add_left, hLxe, hLxe, hLxe, hx]; ring
  have hef : ⟪e, f⟫ = 0 := by rw [real_inner_comm, hfe]
  -- a third vector
  obtain ⟨w, hwe, hwf, hw⟩ : ∃ w : ℝ³, ⟪w, e⟫ = 0 ∧ ⟪w, f⟫ = 0 ∧ w ≠ 0 := by
    have h1 : Module.finrank ℝ (Submodule.span ℝ {e, f}) < Module.finrank ℝ ℝ³ := by
      have := finrank_span_finset_le_card (R := ℝ) ({e, f} : Finset ℝ³)
      have h2 := Finset.card_le_two (a := e) (b := f)
      simp only [Finset.coe_insert, Finset.coe_singleton] at this
      have h3 : Module.finrank ℝ ℝ³ = 3 := by simp
      unfold Set.finrank at this
      omega
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := (Submodule.span ℝ {e, f})ᗮ) fun h => by
      rw [Submodule.orthogonal_eq_bot_iff] at h
      rw [h, finrank_top] at h1
      exact lt_irrefl _ h1
    rw [Submodule.mem_orthogonal'] at hw
    exact ⟨w, hw e (Submodule.subset_span (by simp)), hw f (Submodule.subset_span (by simp)), hw0⟩
  have hew : ⟪e, w⟫ = 0 := by rw [real_inner_comm, hwe]
  have hfw : ⟪f, w⟫ = 0 := by rw [real_inner_comm, hwf]
  have hww : ⟪w, w⟫ ≠ 0 := inner_self_ne_zero.2 hw
  have ext3 : ∀ y : ℝ³, ⟪y, e⟫ = 0 → ⟪y, f⟫ = 0 → ⟪y, w⟫ = 0 → y = 0 := by
    intro y y1 y2 y3
    have li : LinearIndependent ℝ ![e, f, w] := by
      refine linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℝ) (fun i => ?_) fun i j hij => ?_
      · fin_cases i
        exacts [fun h => by change e = 0 at h; rw [h, inner_zero_left] at he; norm_num at he, hs, hw]
      · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption
    have hsp := li.span_eq_top_of_card_eq_finrank (by simp)
    refine ext_inner_right ℝ fun z => ?_
    rw [inner_zero_left]
    have hz : z ∈ Submodule.span ℝ (Set.range ![e, f, w]) := by rw [hsp]; trivial
    induction hz using Submodule.span_induction with
    | mem z hz => obtain ⟨i, rfl⟩ := hz; fin_cases i <;> assumption
    | zero => simp
    | add a b _ _ h1 h2 => rw [inner_add_right, h1, h2, add_zero]
    | smul r a _ h1 => rw [inner_smul_right, h1, mul_zero]
  have hLxf : ∀ y, ⟪L y, f⟫ = ⟪y, f⟫ := fun y => by conv_lhs => rw [← hLf]
                                                    exact L.inner_map_map _ _
  set μ := ⟪L w, w⟫ / ⟪w, w⟫ with hμ
  have hLw : L w = μ • w := sub_eq_zero.1 <| ext3 _ (by rw [inner_sub_left, inner_smul_left, hLxe, hwe]; simp)
    (by rw [inner_sub_left, inner_smul_left, hLxf, hwf]; simp) (by
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, hμ, div_mul_cancel₀ _ hww, sub_self])
  have hμ3 : μ ^ 3 = 1 := by
    have h1 := hL w
    simp only [hLw, map_smul, smul_smul] at h1
    have h2 := congrArg (fun y => ⟪y, w⟫) h1
    simp only [inner_smul_left, RCLike.conj_to_real] at h2
    exact mul_right_cancel₀ hww (by linear_combination h2)
  have hμ1 : μ = 1 := by
    have h1 : (μ - 1) * (μ ^ 2 + μ + 1) = 0 := by linear_combination hμ3
    rcases mul_eq_zero.1 h1 with h2 | h2
    · linarith
    · nlinarith [sq_nonneg (μ + 1 / 2)]
  rw [hμ1, one_smul] at hLw
  have hLxw : ∀ y, ⟪L y, w⟫ = ⟪y, w⟫ := fun y => by conv_lhs => rw [← hLw]
                                                    exact L.inner_map_map _ _
  obtain ⟨y, hy⟩ := hL1
  exact hy (sub_eq_zero.1 (ext3 _ (by rw [inner_sub_left, hLxe, sub_self]) (by rw [inner_sub_left, hLxf, sub_self]) (by rw [inner_sub_left, hLxw, sub_self])))

/-- A permutation of order three of seven elements with only one fixed element has two other orbits. -/
theorem exists_orbits {σ : Fin 7 → Fin 7} (h3 : ∀ i, σ (σ (σ i)) = i) {f : Fin 7} (hf : ∀ i, σ i = i ↔ i = f) :
    ∃ a b, a ≠ f ∧ b ≠ f ∧ ∀ i, i = f ∨ (i = a ∨ i = σ a ∨ i = σ (σ a)) ∨ (i = b ∨ i = σ b ∨ i = σ (σ b)) := by
  have hc : ∀ S : Finset (Fin 7), S.card < 7 → ∃ i, i ∉ S := fun S hS => by
    by_contra h
    push Not at h
    rw [Finset.eq_univ_of_forall h] at hS
    simp at hS
  obtain ⟨a, ha⟩ := hc {f} (by simp)
  obtain ⟨b, hb⟩ := hc {f, a, σ a, σ (σ a)} (lt_of_le_of_lt Finset.card_le_four (by norm_num))
  simp only [Finset.mem_singleton, Finset.mem_insert, not_or] at ha hb
  obtain ⟨b1, b2, b3, b4⟩ := hb
  refine ⟨a, b, ha, b1, ?_⟩
  have key : ({f, a, σ a, σ (σ a), b, σ b, σ (σ b)} : Finset (Fin 7)) = univ := by
    refine Finset.eq_univ_of_card _ ?_
    have := hf f
    have := hf a
    have := hf b
    have := h3 a
    have := h3 b
    have := h3 f
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton, Fintype.card_fin] <;>
      simp only [Finset.mem_singleton, Finset.mem_insert, not_or] <;> grind
  intro i
  have h : i ∈ ({f, a, σ a, σ (σ a), b, σ b, σ (σ b)} : Finset (Fin 7)) := key ▸ Finset.mem_univ i
  simp only [Finset.mem_singleton, Finset.mem_insert] at h
  rcases h with h | h | h | h | h | h | h
  exacts [Or.inl h, Or.inr (Or.inl (Or.inl h)), Or.inr (Or.inl (Or.inr (Or.inl h))), Or.inr (Or.inl (Or.inr (Or.inr h))),
    Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr (Or.inl h))), Or.inr (Or.inr (Or.inr (Or.inr h)))]

/-- One fixed element and one orbit are not enough. -/
theorem orbit_ne_all {σ : Fin 7 → Fin 7} {f a : Fin 7} (h : ∀ i, i = f ∨ i = a ∨ i = σ a ∨ i = σ (σ a)) : False := by
  have h1 : (univ : Finset (Fin 7)) ⊆ {f, a, σ a, σ (σ a)} := fun i _ => by
    simp only [Finset.mem_singleton, Finset.mem_insert]; exact h i
  have h2 := (Finset.card_le_card h1).trans Finset.card_le_four
  simp at h2

theorem rotate_or {p q x y z : Prop} (h : p ∨ q ∨ (x ∨ y ∨ z)) : p ∨ q ∨ (y ∨ z ∨ x) := by tauto

/-- One of three numbers is between the others. -/
theorem exists_middle (y0 y1 y2 : ℝ) : ((y0 ≤ y1 ∧ y2 ≤ y0) ∨ (y0 ≤ y2 ∧ y1 ≤ y0)) ∨ ((y2 ≤ y0 ∧ y1 ≤ y2) ∨ (y2 ≤ y1 ∧ y0 ≤ y2)) ∨
    ((y1 ≤ y2 ∧ y0 ≤ y1) ∨ (y1 ≤ y0 ∧ y2 ≤ y1)) := by
  rcases le_total y0 y1 with h1 | h1 <;> rcases le_total y1 y2 with h2 | h2 <;> rcases le_total y0 y2 with h3 | h3 <;> simp [h1, h2, h3]

section Witnesses
variable (h₁ : HasWitnesses true) (h₂ : HasWitnesses false) (h₃ : ThreefoldHexagon.HasWitnesses)
include h₁ h₂ h₃

/-- The solid given by its normals: `L` permutes them, and the distances from the fixed point `o` are the same in each orbit. -/
theorem isLocallyRupert_of_normals {V : Finset ℝ³} (hV : ConvexIndependent ℝ ((↑) : V → ℝ³)) (hi : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty)
    {n : Fin 7 → ℝ³} {d : Fin 7 → ℝ} {o : ℝ³} (hn : ∀ i, ⟪n i, n i⟫ = 1) (hinj : Function.Injective n) (hd : ∀ i, 0 < d i)
    (hK : ∀ x, x ∈ convexHull ℝ (V : Set ℝ³) ↔ ∀ i, ⟪n i, x - o⟫ ≤ d i)
    (hr : ∀ i, ∃ x, d i < ⟪n i, x - o⟫ ∧ ∀ j, j ≠ i → ⟪n j, x - o⟫ ≤ d j)
    {L : ℝ³ →ₗᵢ[ℝ] ℝ³} (hL : ∀ x, L (L (L x)) = x) (hL1 : ∃ x, L x ≠ x) {σ : Fin 7 → Fin 7} (hσ : ∀ i, L (n i) = n (σ i))
    (hdσ : ∀ i, d (σ i) = d i) : IsLocallyRupert V := by
  have hσ3 : ∀ i, σ (σ (σ i)) = i := fun i => hinj (by rw [← hσ, ← hσ, ← hσ, hL])
  have hmod := Equiv.Perm.card_fixedPoints_modEq (f := σ) (p := 3) (n := 1) (by ext i; simp [hσ3])
  obtain ⟨f, hf⟩ : ∃ f, σ f = f := by
    by_contra hc
    push Not at hc
    have : IsEmpty (Function.fixedPoints σ) := ⟨fun x => hc x.1 x.2⟩
    rw [Fintype.card_eq_zero (α := Function.fixedPoints σ)] at hmod
    revert hmod; decide
  set e := -n f with he'
  have he : ⟪e, e⟫ = 1 := by rw [he', inner_neg_neg, hn]
  have hLe : L e = e := by rw [he', map_neg, hσ, hf]
  have hsum := fun x hx => sum_eq_zero hL hL1 he hLe (x := x) hx
  -- the horizontal components
  let q : Fin 7 → ℝ³ := fun i => n i - ⟪n i, e⟫ • e
  have hqe : ∀ i, ⟪q i, e⟫ = 0 := fun i => by simp only [q]; rw [inner_sub_left, inner_smul_left, he]; simp
  have hte : ∀ i, ⟪n (σ i), e⟫ = ⟪n i, e⟫ := fun i => by
    rw [← hσ]; conv_lhs => rw [← hLe]
    exact L.inner_map_map _ _
  have hLq : ∀ i, L (q i) = q (σ i) := fun i => by simp only [q]; rw [map_sub, map_smul, hσ, hLe, hte]
  have hfix : ∀ i, σ i = i → q i = 0 := fun i h => by
    have h1 := hsum (q i) (hqe i)
    rw [hLq, h, hLq, h] at h1
    have h2 : (3 : ℝ) • q i = 0 := by rw [← h1]; module
    exact (smul_eq_zero.1 h2).resolve_left (by norm_num)
  have hq0 : ∀ i, q i = 0 → i = f ∨ n i = e := fun i h => by
    have h1 : n i = ⟪n i, e⟫ • e := sub_eq_zero.1 h
    set t := ⟪n i, e⟫
    have h2 := hn i
    rw [h1, inner_smul_left, inner_smul_right, he, RCLike.conj_to_real] at h2
    have h3 : (t - 1) * (t + 1) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 h3 with h4 | h4
    · right; rw [h1, show t = 1 by linarith, one_smul]
    · left; refine hinj ?_; rw [h1, show t = -1 by linarith, he']; simp
  have huniq : ∀ i, σ i = i ↔ i = f := by
    refine fun i => ⟨fun h => ?_, fun h => by rw [h, hf]⟩
    by_contra hif
    have hie := (hq0 i (hfix i h)).resolve_left hif
    have hset : Function.fixedPoints σ = {i, f} := by
      ext j
      simp only [Function.mem_fixedPoints, Function.IsFixedPt, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun hj => ?_, ?_⟩
      · rcases hq0 j (hfix j hj) with h5 | h5
        · exact Or.inr h5
        · exact Or.inl (hinj (h5.trans hie.symm))
      · rintro (rfl | rfl) <;> assumption
    have h6 : Fintype.card (Function.fixedPoints σ) = 2 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hset, Set.ncard_pair hif]
    rw [h6] at hmod
    revert hmod; decide
  obtain ⟨a, b, haf, hbf, hall⟩ := exists_orbits hσ3 huniq
  have hqne : ∀ i, i ≠ f → q i ≠ 0 := fun i hif h => by
    have hie := (hq0 i h).resolve_left hif
    exact hif ((huniq i).1 (hinj (by rw [← hσ, hie, hLe])))
  set p := o - d f • e with hp
  have hz : ∀ x, ⟪e, x - p⟫ = ⟪e, x - o⟫ + d f := fun x => by
    rw [hp, show x - (o - d f • e) = (x - o) + d f • e by abel, inner_add_right, inner_smul_right, he, mul_one]
  have hcf : ∀ x, ⟪n f, x - o⟫ ≤ d f ↔ 0 ≤ ⟪e, x - p⟫ := fun x => by
    rw [hz, he', inner_neg_left]; constructor <;> intro <;> linarith
  -- the half-space `i` in terms of the height
  have hci : ∀ i x, ⟪n i, x - o⟫ - d i = ⟪q i, x - p⟫ + ⟪n i, e⟫ * ⟪e, x - p⟫ - (d i + ⟪n i, e⟫ * d f) := fun i x => by
    have h1 : ⟪q i, x - p⟫ = ⟪n i, x - o⟫ - ⟪n i, e⟫ * ⟪e, x - o⟫ := by
      rw [hp, show x - (o - d f • e) = (x - o) + d f • e by abel, inner_add_right, inner_smul_right, hqe]
      simp only [q, inner_sub_left, inner_smul_left, RCLike.conj_to_real]; ring
    rw [h1, hz]; ring
  have hle : ∀ i x, ⟪n i, x - o⟫ ≤ d i ↔ ⟪q i, x - p⟫ + ⟪n i, e⟫ * ⟪e, x - p⟫ ≤ d i + ⟪n i, e⟫ * d f := fun i x => by
    rw [← sub_nonpos, hci, sub_nonpos]
  -- the triangles in the plane of the face `f` are not empty
  have hD : ∀ i, i ≠ f → 0 < d i + ⟪n i, e⟫ * d f := by
    intro i hif
    obtain ⟨x, hx, hx'⟩ := hr f
    have hx1 : ⟪e, x - o⟫ < -d f := by rw [he', inner_neg_left]; linarith
    have hne : ∀ j, j ≠ f → σ j ≠ f := fun j hj h => hj ((huniq j).1 (by
      have := hσ3 j
      rw [h, hf, hf] at this; rw [h, this]))
    have s1 := hx' i hif
    have s2 := hx' (σ i) (hne i hif)
    have s3 := hx' (σ (σ i)) (hne _ (hne i hif))
    rw [hdσ] at s2
    rw [hdσ, hdσ] at s3
    have s4 : ⟪n i, x - o⟫ + ⟪n (σ i), x - o⟫ + ⟪n (σ (σ i)), x - o⟫ = 3 * (⟪n i, e⟫ * ⟪e, x - o⟫) := by
      have h1 := congrArg (fun y => ⟪y, x - o⟫) (hsum (q i) (hqe i))
      rw [hLq, hLq] at h1
      simp only [q, inner_add_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hte, inner_zero_left] at h1
      linarith
    have s5 : ⟪n i, e⟫ * ⟪e, x - o⟫ ≤ d i := by linarith
    rcases lt_or_ge ⟪n i, e⟫ 0 with h2 | h2
    · nlinarith
    · linarith [hd i, mul_nonneg h2 (hd f).le]
  -- the solid is bounded, so one of the orbits leans to the axis
  have hlean : 0 < ⟪n a, e⟫ ∨ 0 < ⟪n b, e⟫ := by
    by_contra hc
    push Not at hc
    have h1 : ∀ i, ⟪n i, e⟫ ≤ 0 := fun i => by
      rcases hall i with h | (h | h | h) | (h | h | h) <;> rw [h]
      · rw [show n f = -e by rw [he', neg_neg], inner_neg_left, he]; norm_num
      · exact hc.1
      · rw [hte]; exact hc.1
      · rw [hte, hte]; exact hc.1
      · exact hc.2
      · rw [hte]; exact hc.2
      · rw [hte, hte]; exact hc.2
    have h2 : ∀ t : ℝ, 0 ≤ t → o + t • e ∈ convexHull ℝ (V : Set ℝ³) := fun t ht => (hK _).2 fun i => by
      rw [add_sub_cancel_left, inner_smul_right]
      linarith [hd i, mul_nonneg ht (neg_nonneg.2 (h1 i))]
    obtain ⟨M, hM⟩ := (V.finite_toSet.isCompact_convexHull ℝ).isBounded.exists_norm_le
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (h2 0 le_rfl))
    have hen : ‖e‖ = 1 := by rw [norm_eq_sqrt_real_inner, he, Real.sqrt_one]
    have h3 := hM _ (h2 (M + ‖o‖ + 1) (by positivity))
    have h4 := norm_sub_le (o + (M + ‖o‖ + 1) • e) o
    rw [add_sub_cancel_left, norm_smul, hen, mul_one, Real.norm_of_nonneg (by positivity)] at h4
    linarith
  wlog hta : 0 < ⟪n a, e⟫ generalizing a b
  · exact this b a hbf haf (fun i => (hall i).imp_right Or.symm) hlean.symm (hlean.resolve_left hta)
  -- turn the second orbit so that its direction is between those of `L a` and `L (L a)`
  obtain ⟨b', hb'f, hall', hmid⟩ : ∃ b', b' ≠ f ∧
      (∀ i, i = f ∨ (i = a ∨ i = σ a ∨ i = σ (σ a)) ∨ (i = b' ∨ i = σ b' ∨ i = σ (σ b'))) ∧
      ((⟪q a, q b'⟫ ≤ ⟪L (q a), q b'⟫ ∧ ⟪L (L (q a)), q b'⟫ ≤ ⟪q a, q b'⟫) ∨
        (⟪q a, q b'⟫ ≤ ⟪L (L (q a)), q b'⟫ ∧ ⟪L (q a), q b'⟫ ≤ ⟪q a, q b'⟫)) := by
    have hne : ∀ j, j ≠ f → σ j ≠ f := fun j hj h => hj ((huniq j).1 (by
      have := hσ3 j
      rw [h, hf, hf] at this; rw [h, this]))
    have k1 : ∀ x y, ⟪L x, L y⟫ = ⟪x, y⟫ := L.inner_map_map
    have k0 : ∀ y, ⟪q a, L y⟫ = ⟪L (L (q a)), y⟫ := fun y => by rw [← k1 _ y, hL]
    have e1 : q (σ b) = L (q b) := (hLq b).symm
    have e2 : q (σ (σ b)) = L (L (q b)) := by rw [hLq, hLq]
    rcases exists_middle ⟪q a, q b⟫ ⟪L (q a), q b⟫ ⟪L (L (q a)), q b⟫ with c0 | c0 | c0
    · exact ⟨b, hbf, hall, c0⟩
    · refine ⟨σ b, hne b hbf, fun i => ?_, ?_⟩
      · rw [hσ3]; exact rotate_or (hall i)
      · rw [e1, k0, k1, k1]; exact c0
    · refine ⟨σ (σ b), hne _ (hne b hbf), fun i => ?_, ?_⟩
      · rw [hσ3]; exact rotate_or (rotate_or (hall i))
      · have z0 : ⟪q a, L (L (q b))⟫ = ⟪L (q a), q b⟫ := by rw [k0, k1]
        have z1 : ⟪L (q a), L (L (q b))⟫ = ⟪L (L (q a)), q b⟫ := by rw [k1, k0]
        have z2 : ⟪L (L (q a)), L (L (q b))⟫ = ⟪q a, q b⟫ := by rw [k1, k1]
        rw [e2, z0, z1, z2]; exact c0
  clear hall hbf b hlean
  set r := ‖q a‖ with hr'
  have hr0 : 0 < r := norm_pos_iff.2 (hqne a haf)
  set a0 := r⁻¹ • q a with ha0
  have haa : ⟪a0, a0⟫ = 1 := by
    rw [ha0, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, ← hr', RCLike.conj_to_real]; field_simp
  have hae : ⟪a0, e⟫ = 0 := by rw [ha0, inner_smul_left, hqe, mul_zero]
  have la1 : L a0 = r⁻¹ • L (q a) := by rw [ha0, map_smul]
  have la2 : L (L a0) = r⁻¹ • L (L (q a)) := by rw [la1, map_smul]
  have hinn : ∀ y z : ℝ³, ⟪r⁻¹ • y, z⟫ = r⁻¹ * ⟪y, z⟫ := fun y z => by rw [inner_smul_left, RCLike.conj_to_real]
  -- the conditions of the six faces
  have cA : ∀ y t D z : ℝ, r⁻¹ * y + t / r * z ≤ D / r ↔ y + t * z ≤ D := fun y t D z => by
    rw [show r⁻¹ * y + t / r * z = (y + t * z) / r by field_simp, div_le_div_iff_of_pos_right hr0]
  have hcover : ∀ x, x ∈ convexHull ℝ (V : Set ℝ³) ↔ 0 ≤ ⟪e, x - p⟫ ∧
      (⟪a0, x - p⟫ + ⟪n a, e⟫ / r * ⟪e, x - p⟫ ≤ (d a + ⟪n a, e⟫ * d f) / r ∧ ⟪L a0, x - p⟫ + ⟪n a, e⟫ / r * ⟪e, x - p⟫ ≤ (d a + ⟪n a, e⟫ * d f) / r ∧
        ⟪L (L a0), x - p⟫ + ⟪n a, e⟫ / r * ⟪e, x - p⟫ ≤ (d a + ⟪n a, e⟫ * d f) / r) ∧
      (⟪q b', x - p⟫ + ⟪n b', e⟫ * ⟪e, x - p⟫ ≤ d b' + ⟪n b', e⟫ * d f ∧ ⟪L (q b'), x - p⟫ + ⟪n b', e⟫ * ⟪e, x - p⟫ ≤ d b' + ⟪n b', e⟫ * d f ∧
        ⟪L (L (q b')), x - p⟫ + ⟪n b', e⟫ * ⟪e, x - p⟫ ≤ d b' + ⟪n b', e⟫ * d f) := by
    intro x
    have g1 : ∀ i, ⟪n (σ i), x - o⟫ ≤ d (σ i) ↔ ⟪L (q i), x - p⟫ + ⟪n i, e⟫ * ⟪e, x - p⟫ ≤ d i + ⟪n i, e⟫ * d f := fun i => by
      rw [hle, hLq, hte, hdσ]
    have g2 : ∀ i, ⟪n (σ (σ i)), x - o⟫ ≤ d (σ (σ i)) ↔ ⟪L (L (q i)), x - p⟫ + ⟪n i, e⟫ * ⟪e, x - p⟫ ≤ d i + ⟪n i, e⟫ * d f := fun i => by
      rw [hle, hLq, hLq, hte, hte, hdσ, hdσ]
    rw [hK, la2, la1, ha0, hinn, hinn, hinn, cA, cA, cA, ← hcf, ← hle a, ← g1 a, ← g2 a, ← hle b', ← g1 b', ← g2 b']
    refine ⟨fun h => ⟨h _, ⟨h _, h _, h _⟩, h _, h _, h _⟩, fun ⟨h1, ⟨h2, h3, h4⟩, h5, h6, h7⟩ i => ?_⟩
    rcases hall' i with rfl | (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> assumption
  -- a point beyond one lower face only
  obtain ⟨w, hw, hw'⟩ := hr b'
  have hwb : d b' + ⟪n b', e⟫ * d f < ⟪q b', w - p⟫ + ⟪n b', e⟫ * ⟪e, w - p⟫ := by linarith [hci b' w]
  have hwf := (hcf w).1 (hw' f hb'f.symm)
  have hnab : b' ≠ a ∧ b' ≠ σ a ∧ b' ≠ σ (σ a) := by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rw [h] at hall' <;> refine orbit_ne_all (σ := σ) (f := f) (a := a) fun i => ?_ <;>
      have h5 := hall' i <;> (try simp only [hσ3] at h5) <;> clear * - h5 <;> tauto
  have g1 : ∀ i, ⟪n (σ i), w - o⟫ ≤ d (σ i) ↔ ⟪L (q i), w - p⟫ + ⟪n i, e⟫ * ⟪e, w - p⟫ ≤ d i + ⟪n i, e⟫ * d f := fun i => by
    rw [hle, hLq, hte, hdσ]
  have g2 : ⟪n (σ (σ a)), w - o⟫ ≤ d (σ (σ a)) ↔ ⟪L (L (q a)), w - p⟫ + ⟪n a, e⟫ * ⟪e, w - p⟫ ≤ d a + ⟪n a, e⟫ * d f := by
    rw [hle, hLq, hLq, hte, hte, hdσ, hdσ]
  have w0 : ⟪a0, w - p⟫ + ⟪n a, e⟫ / r * ⟪e, w - p⟫ ≤ (d a + ⟪n a, e⟫ * d f) / r := by
    rw [ha0, hinn, cA, ← hle]; exact hw' _ hnab.1.symm
  have w1 : ⟪L a0, w - p⟫ + ⟪n a, e⟫ / r * ⟪e, w - p⟫ ≤ (d a + ⟪n a, e⟫ * d f) / r := by
    rw [la1, hinn, cA, ← g1]; exact hw' _ hnab.2.1.symm
  have w2 : ⟪L (L a0), w - p⟫ + ⟪n a, e⟫ / r * ⟪e, w - p⟫ ≤ (d a + ⟪n a, e⟫ * d f) / r := by
    rw [la2, hinn, cA, ← g2]; exact hw' _ hnab.2.2.symm
  have ha00 : a0 + L a0 + L (L a0) = 0 := hsum a0 hae
  have hr1 : 0 ≤ r⁻¹ := by positivity
  rcases hmid with ⟨m1, m2⟩ | ⟨m1, m2⟩
  · refine isLocallyRupert_of_order h₁ h₂ h₃ hV hi haa ha00 hL he hLe hae (hqe b') (hqne b' hb'f) ?_ ?_ (div_pos hta hr0)
      (div_pos (hD a haf) hr0) (hD b' hb'f) hcover hwf ⟨w0, w1, w2⟩ hwb
    · rw [la1, ha0, hinn, hinn]; exact mul_le_mul_of_nonneg_left m1 hr1
    · rw [la2, ha0, hinn, hinn]; exact mul_le_mul_of_nonneg_left m2 hr1
  · -- the other half of the angle: take the inverse of the isometry
    have hM : ∀ x, (L.comp L) x = L (L x) := fun x => rfl
    refine isLocallyRupert_of_order h₁ h₂ h₃ (L := L.comp L) hV hi haa ?_ (fun x => ?_) he ?_ hae (hqe b') (hqne b' hb'f) ?_ ?_
      (div_pos hta hr0) (div_pos (hD a haf) hr0) (hD b' hb'f) (fun x => ?_) hwf ?_ hwb
    · rw [hM, hM, hL, add_right_comm]; exact ha00
    · rw [hM, hM, hM, hL, hL]
    · rw [hM, hLe, hLe]
    · rw [hM, la2, ha0, hinn, hinn]; exact mul_le_mul_of_nonneg_left m1 hr1
    · rw [hM, hM, hL, la1, ha0, hinn, hinn]; exact mul_le_mul_of_nonneg_left m2 hr1
    · rw [hcover, hM, hM, hM, hM, hL, hL]
      exact ⟨fun ⟨z, ⟨x1, x2, x3⟩, y1, y2, y3⟩ => ⟨z, ⟨x1, x3, x2⟩, y1, y3, y2⟩, fun ⟨z, ⟨x1, x2, x3⟩, y1, y2, y3⟩ => ⟨z, ⟨x1, x3, x2⟩, y1, y3, y2⟩⟩
    · rw [hM, hM, hL]; exact ⟨w0, w2, w1⟩
end Witnesses

/-- **Seven faces and a symmetry of order three.** The points `V` are the vertices of a solid, which is the intersection of the seven half-spaces
`⟪n i, x⟫ ≤ c i`, and none of the half-spaces is redundant: for each of them some point violates it and no other one. So the solid has exactly seven
faces. An isometry `g` with `g ^ 3 = 1`, `g ≠ 1` maps the vertices to vertices. Then the solid is locally Rupert. -/
def SevenFacesWithSymmetryOfOrderThreeIsLocallyRupert : Prop :=
  ∀ (V : Finset ℝ³) (n : Fin 7 → ℝ³) (c : Fin 7 → ℝ) (g : ℝ³ →ᵃⁱ[ℝ] ℝ³), ConvexIndependent ℝ ((↑) : V → ℝ³) →
    (interior (convexHull ℝ (V : Set ℝ³))).Nonempty → convexHull ℝ (V : Set ℝ³) = {x | ∀ i, ⟪n i, x⟫ ≤ c i} →
    (∀ i, ∃ x, c i < ⟪n i, x⟫ ∧ ∀ j, j ≠ i → ⟪n j, x⟫ ≤ c j) →
    (∀ v ∈ V, g v ∈ V) → (∀ x, g (g (g x)) = x) → g ≠ AffineIsometry.id → IsLocallyRupert V

/-- If there are witnesses in the three charts, then every solid with seven faces and a symmetry of order three is locally Rupert. -/
theorem sevenFacesWithSymmetryOfOrderThree_of_witnesses (h₁ : HasWitnesses true) (h₂ : HasWitnesses false) (h₃ : ThreefoldHexagon.HasWitnesses) :
    SevenFacesWithSymmetryOfOrderThreeIsLocallyRupert := by
  intro V n c g hV hi hS hr hgV hg3 hg1
  obtain ⟨u, hu⟩ := hi
  have hn0 : ∀ i, n i ≠ 0 := fun i h => by
    obtain ⟨x, hx, -⟩ := hr i
    have h1 : u ∈ {x | ∀ i, ⟪n i, x⟫ ≤ c i} := hS ▸ interior_subset hu
    have h2 := h1 i
    rw [h, inner_zero_left] at hx h2
    linarith
  -- unit normals
  let N : Fin 7 → ℝ³ := fun i => ‖n i‖⁻¹ • n i
  let C : Fin 7 → ℝ := fun i => ‖n i‖⁻¹ * c i
  have hpos : ∀ i, 0 < ‖n i‖⁻¹ := fun i => inv_pos.2 (norm_pos_iff.2 (hn0 i))
  have hNi : ∀ i x, ⟪N i, x⟫ = ‖n i‖⁻¹ * ⟪n i, x⟫ := fun i x => by simp only [N]; rw [inner_smul_left, RCLike.conj_to_real]
  have hNle : ∀ i x, ⟪N i, x⟫ ≤ C i ↔ ⟪n i, x⟫ ≤ c i := fun i x => by rw [hNi]; exact mul_le_mul_iff_right₀ (hpos i)
  have hN : ∀ i, ⟪N i, N i⟫ = 1 := fun i => by
    rw [real_inner_self_eq_norm_sq]; simp only [N]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hn0 i)), one_pow]
  have hS' : ∀ x, x ∈ convexHull ℝ (V : Set ℝ³) ↔ ∀ i, ⟪N i, x⟫ ≤ C i := fun x => by
    rw [hS]; exact forall_congr' fun i => (hNle i x).symm
  have hr' : ∀ i, ∃ x, C i < ⟪N i, x⟫ ∧ ∀ j, j ≠ i → ⟪N j, x⟫ ≤ C j := fun i => by
    obtain ⟨x, h1, h2⟩ := hr i
    exact ⟨x, not_le.1 fun h => (not_le.2 h1) ((hNle i x).1 h), fun j hj => (hNle j x).2 (h2 j hj)⟩
  have hNinj : Function.Injective N := fun i j h => by
    by_contra hij
    obtain ⟨x, x1, x2⟩ := hr' i
    obtain ⟨y, y1, y2⟩ := hr' j
    have x3 := x2 j (Ne.symm hij)
    have y3 := y2 i hij
    rw [h] at x1 y3
    linarith
  set L := g.linearIsometry with hLdef
  have hg : ∀ x, g x = L x + g 0 := fun x => by simpa using g.map_vadd 0 x
  have hL : ∀ x, L (L (L x)) = x := fun x => by
    have h1 := hg3 x
    have h2 := hg3 0
    rw [hg (g (g x)), hg (g x), hg x, map_add, map_add, map_add] at h1
    rw [hg (g (g 0)), hg (g 0), map_add] at h2
    calc L (L (L x)) = (L (L (L x)) + L (L (g 0)) + L (g 0) + g 0) - (L (L (g 0)) + L (g 0) + g 0) := by abel
      _ = x := by rw [h1, h2, sub_zero]
  have hKg : ∀ x, x ∈ convexHull ℝ (V : Set ℝ³) → g x ∈ convexHull ℝ (V : Set ℝ³) := fun x hx => by
    have h1 : g x ∈ g.toAffineMap '' convexHull ℝ (V : Set ℝ³) := ⟨x, hx, rfl⟩
    rw [AffineMap.image_convexHull] at h1
    exact convexHull_mono (by rintro _ ⟨v, hv, rfl⟩; exact hgV v hv) h1
  have huN : ∀ i, ⟪N i, u⟫ < C i := fun i => by
    have hc : Filter.Tendsto (fun t : ℝ => u + t • N i) (nhdsWithin 0 (Set.Ioi 0)) (nhds u) := by
      have : Continuous fun t : ℝ => u + t • N i := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht, ht0⟩ := ((hc.eventually (mem_interior_iff_mem_nhds.1 hu)).and self_mem_nhdsWithin).exists
    have h1 := (hS' _).1 ht i
    rw [inner_add_right, inner_smul_right, hN] at h1
    linarith [show (0 : ℝ) < t from ht0]
  -- a fixed point
  set o : ℝ³ := (1 / 3 : ℝ) • (u + g u + g (g u)) with ho
  have hgo : L o + g 0 = o := by
    have e1 : L u = g u - g 0 := by rw [hg u]; abel
    have e2 : L (g u) = g (g u) - g 0 := by rw [hg (g u)]; abel
    have e3 : L (g (g u)) = u - g 0 := by
      have := hg (g (g u))
      rw [hg3] at this
      rw [eq_sub_iff_add_eq]; exact this.symm
    rw [ho, map_smul, map_add, map_add, e1, e2, e3]; module
  have huK := interior_subset hu
  have hoN : ∀ i, ⟪N i, o⟫ < C i := fun i => by
    have a1 := (hS' _).1 (hKg _ huK) i
    have a2 := (hS' _).1 (hKg _ (hKg _ huK)) i
    rw [ho, inner_smul_right, inner_add_right, inner_add_right]
    linarith [huN i]
  choose σ hσ hσc using exists_image hN huN hr' hg hg3 hL fun x hx => (hS' _).1 (hKg _ ((hS' _).2 hx))
  have hL1 : ∃ x, L x ≠ x := by
    by_contra hc
    push Not at hc
    have h0 := hg3 0
    rw [hg (g (g 0)), hc, hg (g 0), hc] at h0
    have h1 : (3 : ℝ) • g 0 = 0 := (show (3 : ℝ) • g 0 = g 0 + g 0 + g 0 by module).trans h0
    have h2 : g 0 = 0 := (smul_eq_zero.1 h1).resolve_left (by norm_num)
    exact hg1 (AffineIsometry.ext fun x => by rw [hg, hc, h2]; simp)
  refine isLocallyRupert_of_normals h₁ h₂ h₃ hV ⟨u, hu⟩ (n := N) (d := fun i => C i - ⟪N i, o⟫) (o := o) hN hNinj (fun i => sub_pos.2 (hoN i))
    (fun x => ?_) (fun i => ?_) hL hL1 hσ fun i => ?_
  · rw [hS']; exact forall_congr' fun i => by rw [inner_sub_right, sub_le_sub_iff_right]
  · obtain ⟨x, h1, h2⟩ := hr' i
    exact ⟨x, by rw [inner_sub_right]; linarith, fun j hj => by rw [inner_sub_right]; linarith [h2 j hj]⟩
  · have h1 : ⟪N (σ i), o⟫ = ⟪N i, o⟫ + ⟪N (σ i), g 0⟫ := by
      conv_lhs => rw [← hgo]
      rw [inner_add_right, ← hσ, L.inner_map_map]
    rw [h1, hσc]; ring

/-- If the checker accepts the three trees, then every solid with seven faces and a symmetry of order three is locally Rupert. -/
theorem sevenFacesWithSymmetryOfOrderThree {T₁ T₂ T₃ : Tree} (h₁ : check true T₁ (root true) = true) (h₂ : check false T₂ (root false) = true)
    (h₃ : ThreefoldHexagon.check T₃ (root true) = true) : SevenFacesWithSymmetryOfOrderThreeIsLocallyRupert :=
  sevenFacesWithSymmetryOfOrderThree_of_witnesses (hasWitnesses_of_check h₁) (hasWitnesses_of_check h₂) (ThreefoldHexagon.hasWitnesses_of_check h₃)

end MinimalityExtra.ThreefoldNormalForm
