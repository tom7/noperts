module

public import MinimalityExtra.ContactScreen

@[expose] public section

/-!
# Twists of the symmetric family of the Septopert are Rupert

`p 0`, `p 1`, `p 2` are orthogonal vectors of the same length, the edges at the tip `0`. The solids of the family have the further vertices
`z p m + x (p (m+1) + p (m+2))`; a twist adds `d m (p (m+1) - p (m+2))`.

* `isRupert_of_contact_pivot`: a pivot of the copy with three contacts, with no hypothesis on the outline.
* `isRupert_of_unequal_twists`: if the three twists are small and not all equal, the solid is Rupert.
* `unequalTwistsOfSeptopertFamilyRupert`: the statement of `MinimalityExtra.lean`.

Why: Two contacts of the pivot are on the vertices `p i`, `p j` of the solid itself, and the order of the three twists says which places to take so
that the other vertices of the copy are strictly inside.
-/

open scoped RealInnerProductSpace

namespace MinimalityExtra.Twisted

/-- `y₀ p i + y₁ p j + y₂ p k`. -/
def vec (p : Fin 3 → ℝ³) (i j k : Fin 3) (y₀ y₁ y₂ : ℝ) : ℝ³ := y₀ • p i + y₁ • p j + y₂ • p k

/-- The coordinate of `v` with respect to `p m`, for orthogonal vectors `p` of length `l`. -/
noncomputable def co (p : Fin 3 → ℝ³) (l : ℝ) (v : ℝ³) (m : Fin 3) : ℝ := ⟪p m, v⟫ / l ^ 2

/-- The picture `(yᵢ + a yₖ, yⱼ + b yₖ + r (a yᵢ + b yⱼ - yₖ))` of the point with the coordinates `y`. -/
noncomputable def pic (p : Fin 3 → ℝ³) (l : ℝ) (i j k : Fin 3) (a b r : ℝ) : ℝ³ →ₗ[ℝ] ℝ × ℝ where
  toFun v := (co p l v i + a * co p l v k,
    co p l v j + b * co p l v k + r * (a * co p l v i + b * co p l v j - co p l v k))
  map_add' v w := by
    refine Prod.ext ?_ ?_ <;> simp only [co, inner_add_right, Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' c v := by
    refine Prod.ext ?_ ?_ <;>
      simp only [co, real_inner_smul_right, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;> ring

variable {p : Fin 3 → ℝ³} {l : ℝ} {i j k : Fin 3}

theorem sum3 (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (f : Fin 3 → ℝ³) : ∑ m, f m = f i + f j + f k := by
  have h : (Finset.univ : Finset (Fin 3)) = {i, j, k} := by
    refine (Finset.eq_univ_of_card _ ?_).symm
    rw [Finset.card_insert_of_notMem (by simp [hij, hik]), Finset.card_pair hjk, Fintype.card_fin]
  rw [h, Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk, add_assoc]

theorem inner_vec (hp : ∀ m n, ⟪p m, p n⟫ = if m = n then l ^ 2 else 0) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a b c a' b' c' : ℝ) : ⟪vec p i j k a b c, vec p i j k a' b' c'⟫ = l ^ 2 * (a * a' + b * b' + c * c') := by
  simp only [vec, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hp, ite_true,
    ite_eq_right hij, ite_eq_right hik, ite_eq_right hjk, ite_eq_right hij.symm, ite_eq_right hik.symm, ite_eq_right hjk.symm]
  ring

theorem co_vec (hp : ∀ m n, ⟪p m, p n⟫ = if m = n then l ^ 2 else 0) (hl : 0 < l) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (a b c : ℝ) :
    co p l (vec p i j k a b c) i = a ∧ co p l (vec p i j k a b c) j = b ∧ co p l (vec p i j k a b c) k = c := by
  have hl2 : l ^ 2 ≠ 0 := pow_ne_zero 2 hl.ne'
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [co, vec, inner_add_right, real_inner_smul_right, hp, ite_true,
      ite_eq_right hij, ite_eq_right hik, ite_eq_right hjk, ite_eq_right hij.symm, ite_eq_right hik.symm, ite_eq_right hjk.symm, mul_zero,
      add_zero, zero_add]
    rw [mul_div_assoc, div_self hl2, mul_one]

theorem vec_co (hp : ∀ m n, ⟪p m, p n⟫ = if m = n then l ^ 2 else 0) (hl : 0 < l) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (v : ℝ³) : vec p i j k (co p l v i) (co p l v j) (co p l v k) = v := by
  have hl2 : l ^ 2 ≠ 0 := pow_ne_zero 2 hl.ne'
  have hli : LinearIndependent ℝ p := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℝ) (fun m h => ?_) (fun m n h => ?_)
    · have := hp m m
      rw [h, inner_zero_left, ite_eq_left rfl] at this
      exact hl2 this.symm
    · change ⟪p m, p n⟫ = 0
      rw [hp, ite_eq_right h]
  have htop := hli.span_eq_top_of_card_eq_finrank (by simp)
  set w := v - vec p i j k (co p l v i) (co p l v j) (co p l v k) with hw
  have h0 : ∀ m, ⟪p m, w⟫ = 0 := by
    have hc := co_vec hp hl hij hik hjk (co p l v i) (co p l v j) (co p l v k)
    have key : ∀ m, co p l (vec p i j k (co p l v i) (co p l v j) (co p l v k)) m = co p l v m →
        ⟪p m, w⟫ = 0 := by
      intro m h
      have h' := congrArg (· * l ^ 2) h
      simp only [co] at h'
      rw [div_mul_cancel₀ _ hl2, div_mul_cancel₀ _ hl2] at h'
      rw [hw, inner_sub_right, sub_eq_zero]
      exact h'.symm
    intro m
    have hm : m = i ∨ m = j ∨ m = k := by omega
    rcases hm with rfl | rfl | rfl
    exacts [key _ hc.1, key _ hc.2.1, key _ hc.2.2]
  have hw0 : ⟪w, w⟫ = 0 := by
    have : ∀ y ∈ Submodule.span ℝ (Set.range p), ⟪y, w⟫ = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy => obtain ⟨m, rfl⟩ := hy; exact h0 m
      | zero => simp
      | add y z _ _ hy hz => rw [inner_add_left, hy, hz, add_zero]
      | smul c y _ hy => rw [real_inner_smul_left, hy, mul_zero]
    exact this w (htop ▸ Submodule.mem_top)
  exact (sub_eq_zero.1 (inner_self_eq_zero.1 hw0)).symm

theorem pic_vec (hp : ∀ m n, ⟪p m, p n⟫ = if m = n then l ^ 2 else 0) (hl : 0 < l) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (a b r y₀ y₁ y₂ : ℝ) :
    pic p l i j k a b r (vec p i j k y₀ y₁ y₂) = (y₀ + a * y₂, y₁ + b * y₂ + r * (a * y₀ + b * y₁ - y₂)) := by
  obtain ⟨h0, h1, h2⟩ := co_vec hp hl hij hik hjk y₀ y₁ y₂
  simp only [pic, LinearMap.coe_mk, AddHom.coe_mk, h0, h1, h2]

/-- A point inside the picture of a convex body is the picture of a point inside the body. -/
theorem exists_interior_of_mem_interior_image (f : ℝ³ →ₗ[ℝ] ℝ × ℝ) {K : Set ℝ³} (hK : Convex ℝ K)
    (hne : (interior K).Nonempty) {y : ℝ × ℝ} (hy : y ∈ interior (f '' K)) : ∃ z ∈ interior K, f z = y := by
  obtain ⟨z₀, hz₀⟩ := hne
  have hc : Continuous fun t : ℝ => y + t • (y - f z₀) := by fun_prop
  have hmem : ∀ᶠ t in nhds (0 : ℝ), y + t • (y - f z₀) ∈ f '' K := by
    refine hc.continuousAt.preimage_mem_nhds (x := 0) (t := f '' K) ?_
    rw [zero_smul, add_zero]
    exact mem_interior_iff_mem_nhds.1 hy
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hmem
  obtain ⟨z₁, hz₁, h1⟩ := hball (y := ε / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)
  set t := ε / 2 with ht
  have htpos : 0 < t := half_pos hε
  have h1t : (0 : ℝ) < 1 + t := by linarith
  refine ⟨(t / (1 + t)) • z₀ + (1 / (1 + t)) • z₁,
    hK.combo_interior_self_mem_interior hz₀ hz₁ (div_pos htpos h1t) (by positivity) (by field_simp; ring), ?_⟩
  rw [map_add, map_smul, map_smul, h1]
  match_scalars <;> field_simp
  ring

/-- A strict convex combination of the corners of a triangle is inside it. -/
theorem mem_interior_triangle (A B C : ℝ × ℝ) {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (h1 : β + γ < 1)
    (hD : (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1) ≠ 0) :
    A + β • (B - A) + γ • (C - A) ∈ interior (convexHull ℝ {A, B, C}) := by
  set D := (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1) with hDdef
  set g : ℝ × ℝ → ℝ := fun z => ((z.1 - A.1) * (C.2 - A.2) - (z.2 - A.2) * (C.1 - A.1)) / D with hg
  set h : ℝ × ℝ → ℝ := fun z => ((B.1 - A.1) * (z.2 - A.2) - (B.2 - A.2) * (z.1 - A.1)) / D with hh
  have hgc : Continuous g := by fun_prop
  have hhc : Continuous h := by fun_prop
  have hopen : IsOpen {z | 0 < g z ∧ 0 < h z ∧ g z + h z < 1} :=
    (isOpen_lt continuous_const hgc).inter
      ((isOpen_lt continuous_const hhc).inter (isOpen_lt (hgc.add hhc) continuous_const))
  refine interior_maximal (fun z hz => ?_) hopen ?_
  · obtain ⟨h₁, h₂, h₃⟩ := hz
    have e : z = ∑ m : Fin 3, ![1 - g z - h z, g z, h z] m • ![A, B, C] m := by
      rw [Fin.sum_univ_three]
      refine Prod.ext ?_ ?_ <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hg, hh] <;>
        field_simp <;> rw [hDdef] <;> ring
    rw [e]
    refine (convex_convexHull ℝ _).sum_mem (fun m _ => ?_) ?_ (fun m _ => subset_convexHull ℝ _ ?_)
    · fin_cases m
      · change 0 ≤ 1 - g z - h z
        linarith
      · exact h₁.le
      · exact h₂.le
    · rw [Fin.sum_univ_three]
      change (1 - g z - h z) + g z + h z = 1
      ring
    · fin_cases m <;> simp
  · have e1 : g (A + β • (B - A) + γ • (C - A)) = β := by
      simp only [hg, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
        smul_eq_mul]
      rw [div_eq_iff hD, hDdef]
      ring
    have e2 : h (A + β • (B - A) + γ • (C - A)) = γ := by
      simp only [hh, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
        smul_eq_mul]
      rw [div_eq_iff hD, hDdef]
      ring
    exact ⟨by rw [e1]; exact hβ, by rw [e2]; exact hγ, by rw [e1, e2]; exact h1⟩

/-- **A pivot with three contacts, without an outline.** `p 0`, `p 1`, `p 2` are orthogonal vectors of length `l`. The copy of the solid reads
the coordinates in the order `i'`, `j'`, `k'` and puts them in the places `i`, `j`, `k`. The solid has the picture `pic p l i j k a b r`, and the
copy the picture `pic p l i' j' k' a b (-r)`, moved up by `2 a r`. If all vertices of the copy, except `0` and the ones that go to `p i`, `p j`,
are strictly inside the picture of the solid, then the solid is Rupert. -/
theorem isRupert_of_contact_pivot (p : Fin 3 → ℝ³) (l : ℝ) (hp : ∀ m n, ⟪p m, p n⟫ = if m = n then l ^ 2 else 0)
    (hl : 0 < l) (i j k i' j' k' : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hij' : i' ≠ j') (hik' : i' ≠ k')
    (hjk' : j' ≠ k') (a b r : ℝ) (ha : 0 < a) (hab : a ≤ b) (hr : 0 < r) (hrb : r * b < 1) (V : Finset ℝ³)
    (hV : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) (h0 : (0 : ℝ³) ∈ convexHull ℝ (V : Set ℝ³))
    (hi : p i ∈ convexHull ℝ (V : Set ℝ³)) (hj : p j ∈ convexHull ℝ (V : Set ℝ³))
    (h : ∀ v ∈ V, v ≠ 0 → v ≠ p i' → v ≠ p j' →
      pic p l i' j' k' a b (-r) v + (0, 2 * a * r) ∈ interior (pic p l i j k a b r '' convexHull ℝ (V : Set ℝ³))) :
    IsRupert V := by
  have hb : 0 < b := ha.trans_le hab
  have hrb0 : 0 < r * b := mul_pos hr hb
  have h1m : 0 < 1 - r * b := by linarith
  have h1p : 0 < 1 + r * b := by linarith
  have hl2 : 0 < l ^ 2 := pow_pos hl 2
  have har : a * r ≤ r * b := by rw [mul_comm r b]; exact mul_le_mul_of_nonneg_right hab hr.le
  have har0 : 0 < a * r := mul_pos ha hr
  have vsub : ∀ y₀ y₁ y₂ z₀ z₁ z₂ : ℝ, vec p i j k y₀ y₁ y₂ - vec p i j k z₀ z₁ z₂
      = vec p i j k (y₀ - z₀) (y₁ - z₁) (y₂ - z₂) := by
    intros; simp only [vec]; module
  have vzero : vec p i j k 0 0 0 = 0 := by simp [vec]
  have hpi : vec p i j k 1 0 0 = p i := by simp [vec]
  have hpj : vec p i j k 0 1 0 = p j := by simp [vec]
  let T : ℝ³ →ₗ[ℝ] ℝ³ :=
    { toFun := fun v => vec p i j k (co p l v i') (co p l v j') (co p l v k')
      map_add' := fun v w => by simp only [vec, co, inner_add_right, add_div]; module
      map_smul' := fun c v => by
        simp only [vec, co, real_inner_smul_right, RingHom.id_apply, mul_div_assoc]; module }
  have hT : Isometry T := by
    refine AddMonoidHomClass.isometry_of_norm T fun v => ?_
    have e : ⟪T v, T v⟫ = ⟪v, v⟫ := by
      have e' := inner_vec hp hij' hik' hjk' (co p l v i') (co p l v j') (co p l v k') (co p l v i') (co p l v j')
        (co p l v k')
      rw [vec_co hp hl hij' hik' hjk'] at e'
      rw [e']
      exact inner_vec hp hij hik hjk _ _ _ _ _ _
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, e]
  set u := vec p i j k (-a * (1 + r * b)) (r * (1 + a ^ 2) - b) (1 + r * b) with hu
  set w := vec p i j k (-a * (1 - r * b)) (-(r * (1 + a ^ 2) + b)) (1 - r * b) with hw
  set s₀ := vec p i j k 0 (-(2 * a * r) / (1 - r * b)) 0 with hs₀
  set s₁ := vec p i j k 1 0 0 with hs₁
  set s₂ := vec p i j k 0 ((1 + r * b - 2 * a * r) / (1 - r * b)) 0 with hs₂
  set c₁ := vec p i j k 1 0 0 with hc₁
  set c₂ := vec p i j k 0 1 0 with hc₂
  have key : ∀ x ∈ V, T x ∈ convexHull ℝ {s₀, s₁, s₂} ∨
      ∃ lam mu kap : ℝ, T x = s₀ + lam • (s₁ - s₀) + mu • (s₂ - s₀) + kap • w ∧
        ContactPassage.Under V u (0 + lam • (c₁ - 0) + mu • (c₂ - 0)) := by
    intro x hx
    have seg : ∀ y₁ t : ℝ, 0 ≤ t → t ≤ 1 → y₁ * (1 - r * b) = t * (1 + r * b) - 2 * a * r →
        vec p i j k 0 y₁ 0 ∈ convexHull ℝ {s₀, s₁, s₂} := by
      intro y₁ t ht0 ht1 ht
      have e : vec p i j k 0 y₁ 0 = (1 - t) • s₀ + t • s₂ := by
        have : y₁ = (1 - t) * (-(2 * a * r) / (1 - r * b)) + t * ((1 + r * b - 2 * a * r) / (1 - r * b)) := by
          field_simp
          linear_combination ht
        rw [hs₀, hs₂, this]
        simp only [vec]
        module
      rw [e]
      exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
        (by linarith) ht0 (by ring)
    have hTx : T x = vec p i j k (co p l x i') (co p l x j') (co p l x k') := rfl
    have hx' := vec_co hp hl hij' hik' hjk' x
    by_cases hx0 : x = 0
    · left
      rw [hx0, map_zero, ← vzero]
      refine seg 0 (2 * a * r / (1 + r * b)) (div_nonneg (by linarith) h1p.le) ?_ ?_
      · rw [div_le_one h1p]; linarith
      · rw [div_mul_cancel₀ _ h1p.ne']; ring
    by_cases hxi : x = p i'
    · left
      have e : x = vec p i' j' k' 1 0 0 := by simp [vec, hxi]
      obtain ⟨e0, e1, e2⟩ := co_vec hp hl hij' hik' hjk' 1 0 0
      rw [hTx, e, e0, e1, e2]
      exact subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    by_cases hxj : x = p j'
    · left
      have e : x = vec p i' j' k' 0 1 0 := by simp [vec, hxj]
      obtain ⟨e0, e1, e2⟩ := co_vec hp hl hij' hik' hjk' 0 1 0
      rw [hTx, e, e0, e1, e2]
      refine seg 1 ((1 - r * b + 2 * a * r) / (1 + r * b)) (div_nonneg (by linarith) h1p.le) ?_ ?_
      · rw [div_le_one h1p]; linarith
      · rw [div_mul_cancel₀ _ h1p.ne']; ring
    right
    have hin := h x hx hx0 hxi hxj
    set y₀ := co p l x i' with hy₀
    set y₁ := co p l x j' with hy₁
    set y₂ := co p l x k' with hy₂
    set lam := y₀ + a * y₂ with hlam
    set mu := ((1 - r * b) * y₁ + 2 * a * r * (1 - lam) + y₂ * (r * (1 + a ^ 2) + b)) / (1 + r * b) with hmu
    have hmu' : mu * (1 + r * b) = (1 - r * b) * y₁ + 2 * a * r * (1 - lam) + y₂ * (r * (1 + a ^ 2) + b) :=
      div_mul_cancel₀ _ h1p.ne'
    set kap := y₂ / (1 - r * b) with hkap
    have hkap' : kap * (1 - r * b) = y₂ := div_mul_cancel₀ _ h1m.ne'
    refine ⟨lam, mu, kap, ?_, ?_⟩
    · have e0 : y₀ = lam * 1 + kap * (-a * (1 - r * b)) := by rw [hlam]; linear_combination a * hkap'
      have e1 : y₁ = -(2 * a * r) / (1 - r * b) + lam * (2 * a * r / (1 - r * b))
          + mu * ((1 + r * b) / (1 - r * b)) + kap * (-(r * (1 + a ^ 2) + b)) := by
        rw [hkap]
        field_simp
        linear_combination -hmu'
      have e2 : y₂ = kap * (1 - r * b) := hkap'.symm
      have es1 : s₁ - s₀ = vec p i j k 1 (2 * a * r / (1 - r * b)) 0 := by
        rw [hs₁, hs₀, vsub]
        congr 1 <;> ring
      have es2 : s₂ - s₀ = vec p i j k 0 ((1 + r * b) / (1 - r * b)) 0 := by
        rw [hs₂, hs₀, vsub]
        congr 1 <;> ring
      have comb : s₀ + lam • (s₁ - s₀) + mu • (s₂ - s₀) + kap • w
          = vec p i j k (lam * 1 + kap * (-a * (1 - r * b)))
            (-(2 * a * r) / (1 - r * b) + lam * (2 * a * r / (1 - r * b)) + mu * ((1 + r * b) / (1 - r * b))
              + kap * (-(r * (1 + a ^ 2) + b))) (kap * (1 - r * b)) := by
        rw [es1, es2, hs₀, hw]
        simp only [vec]
        module
      rw [hTx, comb, ← e0, ← e1, ← e2]
    · have ec : (0 : ℝ³) + lam • (c₁ - 0) + mu • (c₂ - 0) = vec p i j k lam mu 0 := by
        rw [hc₁, hc₂]; simp only [vec]; module
      rw [ec]
      obtain ⟨z, hz, hzpic⟩ := exists_interior_of_mem_interior_image _ (convex_convexHull ℝ _) hV hin
      have epic : pic p l i' j' k' a b (-r) x + (0, 2 * a * r) = pic p l i j k a b r (vec p i j k lam mu 0) := by
        rw [pic_vec hp hl hij hik hjk]
        change (y₀ + a * y₂ + 0, y₁ + b * y₂ + -r * (a * y₀ + b * y₁ - y₂) + 2 * a * r) = _
        refine Prod.ext ?_ ?_
        · change y₀ + a * y₂ + 0 = lam + a * 0
          rw [hlam]; ring
        · change _ = mu + b * 0 + r * (a * lam + b * mu - 0)
          rw [hlam] at hmu' ⊢
          linear_combination -hmu'
      rw [epic] at hzpic
      set d := z - vec p i j k lam mu 0 with hd
      have hd0 : pic p l i j k a b r d = 0 := by rw [hd, map_sub, hzpic, sub_self]
      rw [← vec_co hp hl hij hik hjk d, pic_vec hp hl hij hik hjk] at hd0
      obtain ⟨d0, d1⟩ := Prod.mk_eq_zero.1 hd0
      set t := co p l d k / (1 + r * b) with ht
      have ht' : t * (1 + r * b) = co p l d k := div_mul_cancel₀ _ h1p.ne'
      have e0 : co p l d i = t * (-a * (1 + r * b)) := by linear_combination d0 + a * ht'
      have e1 : co p l d j = t * (r * (1 + a ^ 2) - b) := by
        refine mul_right_cancel₀ h1p.ne' ?_
        linear_combination d1 - r * a * e0 + (b - r) * ht'
      refine ⟨t, ?_⟩
      have : vec p i j k lam mu 0 + t • u = z := by
        have ed : d = t • u := by
          conv_lhs => rw [← vec_co hp hl hij hik hjk d]
          rw [e0, e1, ← ht', hu]
          simp only [vec]
          module
        rw [← ed, hd]
        abel
      rw [this]
      exact hz
  have c0 : vec p i j k 1 0 0 - 0 = vec p i j k 1 0 0 := sub_zero _
  have c0' : vec p i j k 0 1 0 - 0 = vec p i j k 0 1 0 := sub_zero _
  have e1 : c₁ = p i := by rw [hc₁]; simp [vec]
  have e2 : c₂ = p j := by rw [hc₂]; simp [vec]
  refine ContactScreen.isRupert_of_screen_contacts_image (u := u) (w := w) (c₀ := 0) (c₁ := c₁) (c₂ := c₂)
    (s₀ := s₀) (s₁ := s₁) (s₂ := s₂) hT hV ?_ h0 (by rw [e1]; exact hi) (by rw [e2]; exact hj)
    ?_ ?_ ?_ ?_ key
  · rw [hu, hw, inner_vec hp hij hik hjk, inner_vec hp hij hik hjk]; ring
  · rw [hc₁, hs₁, hs₀, hu, hw, c0, vsub]
    simp only [inner_vec hp hij hik hjk]
    field_simp
    ring
  · rw [hc₁, hc₂, hs₁, hs₂, hs₀, hu, hw, c0, c0', vsub, vsub]
    simp only [inner_vec hp hij hik hjk]
    field_simp
    ring
  · rw [hc₂, hs₂, hs₀, hu, hw, c0', vsub]
    simp only [inner_vec hp hij hik hjk]
    field_simp
    ring
  · rw [hc₁, hc₂, hs₁, hs₂, hs₀, hu, hw, c0, c0', vsub, vsub]
    simp only [inner_vec hp hij hik hjk]
    set X := (1 + a ^ 2) * (1 + r ^ 2 * b ^ 2) + b ^ 2 + r ^ 2 * (1 + a ^ 2) ^ 2 with hX
    have hX0 : 0 < X := by positivity
    have e : l ^ 2 * (-a * (1 + r * b) * 1 + (r * (1 + a ^ 2) - b) * 0 + (1 + r * b) * 0)
          * (l ^ 2 * (-a * (1 - r * b) * (0 - 0) + -(r * (1 + a ^ 2) + b)
            * ((1 + r * b - 2 * a * r) / (1 - r * b) - -(2 * a * r) / (1 - r * b)) + (1 - r * b) * (0 - 0)))
        - l ^ 2 * (-a * (1 + r * b) * 0 + (r * (1 + a ^ 2) - b) * 1 + (1 + r * b) * 0)
          * (l ^ 2 * (-a * (1 - r * b) * (1 - 0) + -(r * (1 + a ^ 2) + b) * (0 - -(2 * a * r) / (1 - r * b))
            + (1 - r * b) * (0 - 0)))
        = (l ^ 2) ^ 2 * (2 * a * r * X) / (1 - r * b) := by
      rw [hX]
      field_simp
      ring
    intro heq
    rw [heq, sub_self] at e
    exact (div_pos (mul_pos (pow_pos hl2 2) (mul_pos (by linarith) hX0)) h1m).ne e

/-- The solid with the tip `0` and three edges `p 0`, `p 1`, `p 2` has a nonempty interior. -/
theorem interior_nonempty (hp : ∀ m n, ⟪p m, p n⟫ = if m = n then l ^ 2 else 0) (hl : 0 < l) (V : Finset ℝ³)
    (h0 : (0 : ℝ³) ∈ V) (h1 : p 0 ∈ V) (h2 : p 1 ∈ V) (h3 : p 2 ∈ V) :
    (interior (convexHull ℝ (V : Set ℝ³))).Nonempty := by
  have hc : ∀ m, Continuous fun v => co p l v m := fun m => by unfold co; fun_prop
  set W : Set ℝ³ := {v | 0 < co p l v 0 ∧ 0 < co p l v 1 ∧ 0 < co p l v 2 ∧ co p l v 0 + co p l v 1 + co p l v 2 < 1}
    with hW
  have hopen : IsOpen W :=
    (isOpen_lt continuous_const (hc 0)).inter ((isOpen_lt continuous_const (hc 1)).inter
      ((isOpen_lt continuous_const (hc 2)).inter (isOpen_lt (((hc 0).add (hc 1)).add (hc 2)) continuous_const)))
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have hsub : W ⊆ convexHull ℝ (V : Set ℝ³) := by
    intro v ⟨a0, a1, a2, a3⟩
    have e : v = ∑ m : Fin 4, ![1 - co p l v 0 - co p l v 1 - co p l v 2, co p l v 0, co p l v 1, co p l v 2] m
        • ![0, p 0, p 1, p 2] m := by
      conv_lhs => rw [← vec_co hp hl h01 h02 h12 v]
      simp [Fin.sum_univ_four, vec]
    rw [e]
    refine (convex_convexHull ℝ _).sum_mem (fun m _ => ?_) ?_ (fun m _ => subset_convexHull ℝ _ ?_)
    · fin_cases m
      · change 0 ≤ 1 - co p l v 0 - co p l v 1 - co p l v 2
        linarith
      · exact a0.le
      · exact a1.le
      · exact a2.le
    · rw [Fin.sum_univ_four]
      change 1 - co p l v 0 - co p l v 1 - co p l v 2 + co p l v 0 + co p l v 1 + co p l v 2 = 1
      ring
    · fin_cases m
      exacts [h0, h1, h2, h3]
  refine ⟨vec p 0 1 2 (1 / 4) (1 / 4) (1 / 4), interior_maximal hsub hopen ?_⟩
  obtain ⟨e0, e1, e2⟩ := co_vec hp hl h01 h02 h12 (1 / 4) (1 / 4) (1 / 4)
  rw [hW]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [e0, e1, e2] <;> norm_num

set_option maxHeartbeats 1000000 in
/-- The three outer rows and the three inner rows, as coordinates at the places `i`, `j`, `k`. The chord test of each inner row. -/
theorem core (p : Fin 3 → ℝ³) (l : ℝ) (hp : ∀ m n, ⟪p m, p n⟫ = if m = n then l ^ 2 else 0) (hl : 0 < l)
    (x z : ℝ) (hx2 : x ≤ 809 / 1000) (hz1 : 1 / 4 ≤ z) (hS : 1 / 2 ≤ x - z)
    (i j k i' j' k' : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hij' : i' ≠ j') (hik' : i' ≠ k')
    (hjk' : j' ≠ k') (pi pj pk qi qj qk : ℝ) (hpi : |pi| ≤ 7 / 100) (hpj : |pj| ≤ 7 / 100) (hpk : |pk| ≤ 7 / 100)
    (hqi : |qi| ≤ 7 / 100) (hqj : |qj| ≤ 7 / 100) (hqk : |qk| ≤ 7 / 100)
    (hw : 0 ≤ pk - qk) (hwu : pk - qk ≤ pi - qi) (hsum : qj - pj = (pi - qi) + (pk - qk)) (hpos : 0 < qj - pj)
    (V : Finset ℝ³) (h0 : (0 : ℝ³) ∈ V) (h1 : p 0 ∈ V) (h2 : p 1 ∈ V) (h3 : p 2 ∈ V)
    (hAi : vec p i j k z (x + pi) (x - pi) ∈ V) (hAj : vec p i j k (x - pj) z (x + pj) ∈ V)
    (hAk : vec p i j k (x + pk) (x - pk) z ∈ V)
    (hin : ∀ v ∈ V, v ≠ 0 → v ≠ p i' → v ≠ p j' → v = p k' ∨ v = vec p i' j' k' z (x + qi) (x - qi) ∨
      v = vec p i' j' k' (x - qj) z (x + qj) ∨ v = vec p i' j' k' (x + qk) (x - qk) z) :
    IsRupert V := by
  obtain ⟨hpi1, hpi2⟩ := abs_le.1 hpi
  obtain ⟨hpj1, hpj2⟩ := abs_le.1 hpj
  obtain ⟨hpk1, hpk2⟩ := abs_le.1 hpk
  obtain ⟨hqi1, hqi2⟩ := abs_le.1 hqi
  obtain ⟨hqj1, hqj2⟩ := abs_le.1 hqj
  obtain ⟨hqk1, hqk2⟩ := abs_le.1 hqk
  set W := qj - pj with hW
  have hW2 : W ≤ 7 / 50 := by linarith
  have hu : W / 2 ≤ pi - qi := by linarith
  have hden : 0 < 1 - W * (19406 / 10000) := by linarith
  set r := W * (1 / 25) / (1 - W * (19406 / 10000)) with hrdef
  have hr : r * (1 - W * (19406 / 10000)) = W * (1 / 25) := div_mul_cancel₀ _ hden.ne'
  have hr0 : 0 < r := div_pos (by linarith) hden
  have hr1 : r ≤ 1 / 100 := by rw [hrdef, div_le_iff₀ hden]; linarith
  have hmem : ∀ v ∈ V, v ∈ convexHull ℝ (V : Set ℝ³) := fun v hv => subset_convexHull ℝ _ hv
  have hbasis : ∀ m, p m ∈ V := fun m => by fin_cases m <;> assumption
  have hV := interior_nonempty hp hl V h0 h1 h2 h3
  set f := pic p l i j k (1 / 100) (19 / 20) r with hf
  set K := f '' convexHull ℝ (V : Set ℝ³) with hK
  have hKc : Convex ℝ K := (convex_convexHull ℝ _).linear_image f
  have inK : ∀ v ∈ V, f v ∈ K := fun v hv => ⟨v, hmem v hv, rfl⟩
  have hP0 : (0, 0) ∈ K := ⟨0, hmem 0 h0, map_zero f⟩
  have hP1 : (1, r / 100) ∈ K := by
    refine ⟨p i, hmem _ (hbasis i), ?_⟩
    have e : p i = vec p i j k 1 0 0 := by simp [vec]
    rw [e, hf, pic_vec hp hl hij hik hjk]
    exact Prod.ext (by ring) (by ring)
  have hP2 : (0, 1 + r * (19 / 20)) ∈ K := by
    refine ⟨p j, hmem _ (hbasis j), ?_⟩
    have e : p j = vec p i j k 0 1 0 := by simp [vec]
    rw [e, hf, pic_vec hp hl hij hik hjk]
    exact Prod.ext (by ring) (by ring)
  have tri : ∀ A ∈ K, ∀ B ∈ K, ∀ C ∈ K, ∀ β γ : ℝ, 0 < β → 0 < γ → β + γ < 1 →
      (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1) ≠ 0 → ∀ P, P = A + β • (B - A) + γ • (C - A) →
      P ∈ interior K := by
    intro A hA B hB C hC β γ hβ hγ h1 hD P hP
    rw [hP]
    refine interior_mono (convexHull_min ?_ hKc) (mem_interior_triangle A B C hβ hγ h1 hD)
    rintro y (rfl | rfl | rfl) <;> assumption
  -- an inner row below a chord of two outer rows and above the side of the outer picture
  have row : ∀ s₀ s₁ s₂ t₀ t₁ t₂ y₀ y₁ y₂ U ν : ℝ, vec p i j k s₀ s₁ s₂ ∈ V → vec p i j k t₀ t₁ t₂ ∈ V →
      s₀ + s₁ + s₂ = 2 * x + z → t₀ + t₁ + t₂ = 2 * x + z → y₀ + y₁ + y₂ = 2 * x + z → 0 ≤ ν → ν ≤ 1 →
      U = y₀ + y₂ / 100 → U = (1 - ν) * (s₀ + s₂ / 100) + ν * (t₀ + t₂ / 100) → 0 < U → U < 1 → y₂ ≤ 9 / 10 →
      y₀ / 100 + y₁ * (19 / 20) - y₂ ≤ 1 →
      0 < y₂ - ((1 - ν) * s₂ + ν * t₂) + 2 * W * (y₀ / 100 + y₁ * (19 / 20) - y₂ - 1 / 100) →
      (U, y₁ + 19 / 20 * y₂ - r * (y₀ / 100 + y₁ * (19 / 20) - y₂) + r / 50) ∈ interior K := by
    intro s₀ s₁ s₂ t₀ t₁ t₂ y₀ y₁ y₂ U ν hs ht hss hts hys hν0 hν1 hU hUc hU0 hU1 hy2 hn htest
    set n := y₀ / 100 + y₁ * (19 / 20) - y₂ with hndef
    set h := y₁ + 19 / 20 * y₂ - r * n + r / 50 with hhdef
    set Q := (1 - ν) • f (vec p i j k s₀ s₁ s₂) + ν • f (vec p i j k t₀ t₁ t₂) with hQ
    have hQK : Q ∈ K := hKc (inK _ hs) (inK _ ht) (by linarith) hν0 (by ring)
    have hQ1 : Q.1 = U := by
      rw [hUc, hQ, hf, pic_vec hp hl hij hik hjk, pic_vec hp hl hij hik hjk]
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      ring
    have hQ2 : Q.2 - h = (1 / 25 + r * (19406 / 10000))
        * (y₂ - ((1 - ν) * s₂ + ν * t₂) + 2 * W * (n - 1 / 100)) := by
      have es : s₁ = 2 * x + z - s₀ - s₂ := by linarith
      have et : t₁ = 2 * x + z - t₀ - t₂ := by linarith
      have ey : y₁ = 2 * x + z - y₀ - y₂ := by linarith
      have e0 : y₀ = (1 - ν) * (s₀ + s₂ / 100) + ν * (t₀ + t₂ / 100) - y₂ / 100 := by linarith
      rw [hQ, hf, pic_vec hp hl hij hik hjk, pic_vec hp hl hij hik hjk, hhdef, hndef]
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      rw [es, et, ey, e0]
      linear_combination (2 * (((2 * x + z - ((1 - ν) * (s₀ + s₂ / 100) + ν * (t₀ + t₂ / 100) - y₂ / 100) - y₂)
          * (19 / 20) + ((1 - ν) * (s₀ + s₂ / 100) + ν * (t₀ + t₂ / 100) - y₂ / 100) / 100 - y₂) - 1 / 100)) * hr
    have hup : h < Q.2 := by
      have : 0 < Q.2 - h := by
        rw [hQ2]
        exact mul_pos (by linarith) htest
      linarith
    set σ := r / 100 * U + (1 + r * (19 / 20)) * (1 - U) with hσ
    have hlow : σ < h := by
      have e : h - σ = (2 * x + z - 1) - y₂ / 25 - r * (n - 1 / 50 + 19 / 20) + r * U * (19 / 20 - 1 / 100) := by
        have ey : y₁ = 2 * x + z - y₀ - y₂ := by linarith
        rw [hσ, hhdef, hU, ey]
        ring
      have hrn : r * (n - 1 / 50 + 19 / 20) ≤ 1 / 100 * 2 := by
        refine le_trans (mul_le_mul_of_nonneg_left (show n - 1 / 50 + 19 / 20 ≤ 2 by linarith) hr0.le) ?_
        linarith
      have hrU : 0 ≤ r * U * (19 / 20 - 1 / 100) := mul_nonneg (mul_nonneg hr0.le hU0.le) (by norm_num)
      linarith
    have hQσ : 0 < Q.2 - σ := by linarith
    set θ := (h - σ) / (Q.2 - σ) with hθ
    have hθ' : θ * (Q.2 - σ) = h - σ := div_mul_cancel₀ _ hQσ.ne'
    have hθ0 : 0 < θ := div_pos (by linarith) hQσ
    have hθ1 : θ < 1 := by rw [hθ, div_lt_one hQσ]; linarith
    refine tri Q hQK _ hP1 _ hP2 ((1 - θ) * U) ((1 - θ) * (1 - U)) (mul_pos (by linarith) hU0)
      (mul_pos (by linarith) (by linarith)) (by linarith) ?_ _ ?_
    · have e : (1 - Q.1) * (1 + r * (19 / 20) - Q.2) - (r / 100 - Q.2) * (0 - Q.1) = σ - Q.2 := by
        rw [hQ1, hσ]; ring
      change (1 - Q.1) * (1 + r * (19 / 20) - Q.2) - (r / 100 - Q.2) * (0 - Q.1) ≠ 0
      rw [e]
      intro h'
      linarith
    · refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, hQ1]
        ring
      · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
        rw [hσ] at hθ'
        linear_combination -hθ'
  -- the denominator of the chord `i k`
  set D := (x + pk + z / 100) - (z + (x - pi) / 100) with hD
  have hDlo : 2121 / 5000 ≤ D := by rw [hD]; linarith
  have hD0 : 0 < D := by linarith
  have hSpi : 0 < x - z - pi := by linarith
  have rowi : (z + (x - qi) / 100, x + qi + 19 / 20 * (x - qi)
      - r * (z / 100 + (x + qi) * (19 / 20) - (x - qi)) + r / 50) ∈ interior K := by
    set ν := (pi - qi) / 100 / D with hν
    have hν' : ν * D = (pi - qi) / 100 := div_mul_cancel₀ _ hD0.ne'
    have hν0 : 0 ≤ ν := div_nonneg (by linarith) hD0.le
    have hν1 : ν ≤ 1 := by rw [hν, div_le_one hD0]; linarith
    refine row z (x + pi) (x - pi) (x + pk) (x - pk) z z (x + qi) (x - qi) _ ν hAi hAk (by ring) (by ring)
      (by ring) hν0 hν1 rfl ?_ (by linarith) (by linarith) (by linarith) (by linarith) ?_
    · rw [hD] at hν'
      linear_combination -hν'
    · have e : x - qi - ((1 - ν) * (x - pi) + ν * z) = (pi - qi) + ν * (x - z - pi) := by ring
      have hE : -(185 / 1000) ≤ z / 100 + (x + qi) * (19 / 20) - (x - qi) - 1 / 100 := by linarith
      have hmul := mul_le_mul_of_nonneg_left hE (show (0 : ℝ) ≤ 2 * W by linarith)
      have := mul_nonneg hν0 hSpi.le
      rw [e]
      linarith
  have rowk : (x + qk + z / 100, x - qk + 19 / 20 * z
      - r * ((x + qk) / 100 + (x - qk) * (19 / 20) - z) + r / 50) ∈ interior K := by
    set τ := (pk - qk) / D with hτ
    have hτ' : τ * D = pk - qk := div_mul_cancel₀ _ hD0.ne'
    have hτ0 : 0 ≤ τ := div_nonneg hw hD0.le
    have hτ1 : τ ≤ 1 := by rw [hτ, div_le_one hD0]; linarith
    refine row z (x + pi) (x - pi) (x + pk) (x - pk) z (x + qk) (x - qk) z _ (1 - τ) hAi hAk (by ring) (by ring)
      (by ring) (by linarith) (by linarith) rfl ?_ (by linarith) (by linarith) (by linarith) (by linarith) ?_
    · rw [hD] at hτ'
      linear_combination hτ'
    · have e : z - ((1 - (1 - τ)) * (x - pi) + (1 - τ) * z) = -(τ * (x - z - pi)) := by ring
      have hE : 39 / 100 ≤ (x + qk) / 100 + (x - qk) * (19 / 20) - z - 1 / 100 := by linarith
      have hmul := mul_le_mul_of_nonneg_left hE (show (0 : ℝ) ≤ 2 * W by linarith)
      have hτS : τ * (x - z - pi) < 78 / 100 * W := by
        refine lt_of_mul_lt_mul_right ?_ hD0.le
        have e1 : τ * (x - z - pi) * D = (pk - qk) * (x - z - pi) := by rw [← hτ']; ring
        have e2 : (pk - qk) * (x - z - pi) ≤ W / 2 * (629 / 1000) :=
          mul_le_mul (by linarith) (by linarith) hSpi.le (by linarith)
        have e3 : 78 / 100 * W * (2121 / 5000) ≤ 78 / 100 * W * D :=
          mul_le_mul_of_nonneg_left hDlo (by linarith)
        rw [e1]
        linarith
      rw [e]
      linarith
  have rowj : (x - qj + (x + qj) / 100, z + 19 / 20 * (x + qj)
      - r * ((x - qj) / 100 + z * (19 / 20) - (x + qj)) + r / 50) ∈ interior K := by
    set U := x - qj + (x + qj) / 100 with hU
    set E' := (x - qj) / 100 + z * (19 / 20) - (x + qj) - 1 / 100 with hE'
    have hE : -(7 / 10) ≤ E' := by rw [hE']; linarith
    have hUi : z + (x - pi) / 100 ≤ U := by rw [hU]; linarith
    by_cases hcase : U ≤ x + pk + z / 100
    · set ν := (U - (z + (x - pi) / 100)) / D with hν
      have hν' : ν * D = U - (z + (x - pi) / 100) := div_mul_cancel₀ _ hD0.ne'
      have hν0 : 0 ≤ ν := div_nonneg (by linarith) hD0.le
      have hν1 : ν ≤ 1 := by rw [hν, div_le_one hD0, hD]; linarith
      refine row z (x + pi) (x - pi) (x + pk) (x - pk) z (x - qj) z (x + qj) _ ν hAi hAk (by ring) (by ring)
        (by ring) hν0 hν1 rfl ?_ (by linarith) (by linarith) (by linarith) (by linarith) ?_
      · rw [hD] at hν'
        linear_combination -hν'
      · have e : x + qj - ((1 - ν) * (x - pi) + ν * z) = qj + pi + ν * (x - z - pi) := by ring
        have hmul := mul_le_mul_of_nonneg_left hE (show (0 : ℝ) ≤ 2 * W by linarith)
        rw [e, ← hE']
        have main : 0 < qj + pi + ν * (x - z - pi) - 196 / 1000 := by
          refine pos_of_mul_pos_left ?_ hD0.le
          have e1 : (qj + pi + ν * (x - z - pi) - 196 / 1000) * D
              = (x - z + qj - 196 / 1000) * D - (x - z - pi) * (x + pk + z / 100 - U) := by
            have e0 : x + pk + z / 100 - U = D - ν * D := by rw [hν', hD]; ring
            rw [e0]; ring
          have e2 : (x - z - pi) * (x + pk + z / 100 - U) ≤ 629 / 1000 * (7 / 50) :=
            mul_le_mul (by linarith) (by rw [hU]; linarith) (by linarith) (by norm_num)
          have e3 : 234 / 1000 * (2121 / 5000) ≤ (x - z + qj - 196 / 1000) * D :=
            mul_le_mul (by linarith) hDlo (by norm_num) (by linarith)
          rw [e1]
          linarith
        linarith
    · set F := (x - pj + (x + pj) / 100) - (x + pk + z / 100) with hF
      have hUj : U ≤ x - pj + (x + pj) / 100 := by rw [hU]; linarith
      have hF0 : 0 < F := by rw [hF]; linarith
      have hF1 : F ≤ 147 / 1000 := by rw [hF]; linarith
      set ν := (U - (x + pk + z / 100)) / F with hν
      have hν' : ν * F = U - (x + pk + z / 100) := div_mul_cancel₀ _ hF0.ne'
      have hν0 : 0 ≤ ν := div_nonneg (by linarith) hF0.le
      have hν1 : ν ≤ 1 := by rw [hν, div_le_one hF0, hF]; linarith
      refine row (x + pk) (x - pk) z (x - pj) z (x + pj) (x - qj) z (x + qj) _ ν hAk hAj (by ring) (by ring)
        (by ring) hν0 hν1 rfl ?_ (by rw [hU]; linarith) (by rw [hU]; linarith) (by linarith) (by linarith) ?_
      · rw [hF] at hν'
        linear_combination -hν'
      · rw [← hE']
        have hmul := mul_le_mul_of_nonneg_left hE (show (0 : ℝ) ≤ 2 * W by linarith)
        have main : 0 < x + qj - ((1 - ν) * z + ν * (x + pj)) - W * (14 / 10) := by
          refine pos_of_mul_pos_left ?_ hF0.le
          have e1 : (x + qj - ((1 - ν) * z + ν * (x + pj)) - W * (14 / 10)) * F
              = W * (99 / 100 * (x - z + pj) - 4 / 10 * F) := by
            have e0 : ν * F = F - 99 / 100 * W := by rw [hν', hF, hU, hW]; ring
            have : (x + qj - ((1 - ν) * z + ν * (x + pj)) - W * (14 / 10)) * F
                = (x + qj - z - W * (14 / 10)) * F - (ν * F) * (x + pj - z) := by ring
            rw [this, e0, hW]
            ring
          rw [e1]
          exact mul_pos hpos (by linarith)
        linarith
  refine isRupert_of_contact_pivot p l hp hl i j k i' j' k' hij hik hjk hij' hik' hjk' (1 / 100) (19 / 20) r
    (by norm_num) (by norm_num) hr0 (by linarith) V hV (hmem 0 h0) (hmem _ (hbasis i)) (hmem _ (hbasis j)) ?_
  intro v hv hv0 hvi hvj
  have image : ∀ y₀ y₁ y₂ : ℝ, pic p l i' j' k' (1 / 100) (19 / 20) (-r) (vec p i' j' k' y₀ y₁ y₂)
      + (0, 2 * (1 / 100) * r)
      = (y₀ + y₂ / 100, y₁ + 19 / 20 * y₂ - r * (y₀ / 100 + y₁ * (19 / 20) - y₂) + r / 50) := by
    intro y₀ y₁ y₂
    rw [pic_vec hp hl hij' hik' hjk']
    exact Prod.ext (by simp only [Prod.fst_add]; ring) (by simp only [Prod.snd_add]; ring)
  change _ ∈ interior K
  rcases hin v hv hv0 hvi hvj with h | h | h | h
  · have e : v = vec p i' j' k' 0 0 1 := by simp [vec, h]
    rw [e, image]
    set γ := (19 / 20 + r + r / 50 - r / 10000) / (1 + r * (19 / 20)) with hγ
    have h1p : 0 < 1 + r * (19 / 20) := by linarith
    have hγ' : γ * (1 + r * (19 / 20)) = 19 / 20 + r + r / 50 - r / 10000 := div_mul_cancel₀ _ h1p.ne'
    have hγ0 : 0 < γ := div_pos (by linarith) h1p
    have hγ1 : γ < 99 / 100 := by rw [hγ, div_lt_iff₀ h1p]; linarith
    refine tri _ hP0 _ hP1 _ hP2 (1 / 100) γ (by norm_num) hγ0 (by linarith) ?_ _ ?_
    · change (1 - 0) * (1 + r * (19 / 20) - 0) - (r / 100 - 0) * (0 - 0) ≠ 0
      intro h'
      linarith
    · refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
        ring
      · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
        linear_combination -hγ'
  · rw [h, image]; exact rowi
  · rw [h, image]; exact rowj
  · rw [h, image]; exact rowk

/-- **Twists of the symmetric family are Rupert.** `p 0`, `p 1`, `p 2` are orthogonal vectors of length `l`. The solid has the vertices `0`,
`p m`, and `z p m + (x + d m) p (m+1) + (x - d m) p (m+2)`. For `d = 0` these are the solids of the symmetric family of the Septopert. If the
twists `d m` are not all equal, then the solid is Rupert. -/
theorem isRupert_of_unequal_twists (p : Fin 3 → ℝ³) (l x z : ℝ) (d : Fin 3 → ℝ) (hl : 0 < l)
    (hp : ∀ a b, ⟪p a, p b⟫ = if a = b then l ^ 2 else 0) (hx2 : x ≤ 809 / 1000)
    (hz1 : 1 / 4 ≤ z) (hS : 1 / 2 ≤ x - z) (hd : ∀ m, |d m| ≤ 7 / 100)
    (hne : ¬ (d 0 = d 1 ∧ d 1 = d 2)) :
    IsRupert ({0, p 0, p 1, p 2} ∪ Finset.univ.image fun m => z • p m + (x + d m) • p (m + 1) + (x - d m) • p (m + 2)) := by
  set V : Finset ℝ³ := {0, p 0, p 1, p 2}
    ∪ Finset.univ.image fun m => z • p m + (x + d m) • p (m + 1) + (x - d m) • p (m + 2) with hVdef
  have h0 : (0 : ℝ³) ∈ V := by simp [hVdef]
  have h1 : p 0 ∈ V := by simp [hVdef]
  have h2 : p 1 ∈ V := by simp [hVdef]
  have h3 : p 2 ∈ V := by simp [hVdef]
  have hbasis : ∀ m, p m ∈ V := fun m => by fin_cases m <;> assumption
  have hA : ∀ m, z • p m + (x + d m) • p (m + 1) + (x - d m) • p (m + 2) ∈ V := fun m => by
    rw [hVdef]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ m))
  -- the rows of the solid, at the places `i`, `i + 1`, `i + 2`
  have vertices : ∀ v ∈ V, ∀ i : Fin 3, v = 0 ∨ (∃ m, v = p m) ∨
      v = vec p i (i + 1) (i + 2) z (x + d i) (x - d i) ∨
      v = vec p i (i + 1) (i + 2) (x - d (i + 1)) z (x + d (i + 1)) ∨
      v = vec p i (i + 1) (i + 2) (x + d (i + 2)) (x - d (i + 2)) z := by
    intro v hv i
    rw [hVdef, Finset.mem_union] at hv
    rcases hv with hv | hv
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with h | h | h | h
      exacts [.inl h, .inr (.inl ⟨_, h⟩), .inr (.inl ⟨_, h⟩), .inr (.inl ⟨_, h⟩)]
    · obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hv
      have hm : m = i ∨ m = i + 1 ∨ m = i + 2 := by omega
      have c1 : i + 1 + 1 = i + 2 := by omega
      have c2 : i + 1 + 2 = i := by omega
      have c3 : i + 2 + 1 = i := by omega
      have c4 : i + 2 + 2 = i + 1 := by omega
      refine .inr (.inr ?_)
      rcases hm with rfl | rfl | rfl
      · exact .inl rfl
      · right; left; rw [c1, c2]; simp only [vec]; module
      · right; right; rw [c3, c4]; simp only [vec]; module
  -- `j` has the smallest twist
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ d ⟨0, Finset.mem_univ _⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j + 2, by omega⟩
  have hij : i ≠ i + 1 := by omega
  have hik : i ≠ i + 2 := by omega
  have hjk : i + 1 ≠ i + 2 := by omega
  have hm1 : d (i + 1) ≤ d i := hj i (Finset.mem_univ _)
  have hm2 : d (i + 1) ≤ d (i + 2) := hj _ (Finset.mem_univ _)
  have hne' : ¬ (d i = d (i + 1) ∧ d (i + 2) = d (i + 1)) := by
    rintro ⟨e1, e2⟩
    have all : ∀ m, d m = d (i + 1) := fun m => by
      have hm : m = i ∨ m = i + 1 ∨ m = i + 2 := by omega
      rcases hm with rfl | rfl | rfl
      exacts [e1, rfl, e2]
    exact hne ⟨(all 0).trans (all 1).symm, (all 1).trans (all 2).symm⟩
  have hAi : vec p i (i + 1) (i + 2) z (x + d i) (x - d i) ∈ V := hA i
  have hAj : vec p i (i + 1) (i + 2) (x - d (i + 1)) z (x + d (i + 1)) ∈ V := by
    have c1 : i + 1 + 1 = i + 2 := by omega
    have c2 : i + 1 + 2 = i := by omega
    convert hA (i + 1) using 1
    rw [c1, c2]; simp only [vec]; module
  have hAk : vec p i (i + 1) (i + 2) (x + d (i + 2)) (x - d (i + 2)) z ∈ V := by
    have c3 : i + 2 + 1 = i := by omega
    have c4 : i + 2 + 2 = i + 1 := by omega
    convert hA (i + 2) using 1
    rw [c3, c4]; simp only [vec]; module
  have hneg : ∀ m, |(-d m)| ≤ 7 / 100 := fun m => by rw [abs_neg]; exact hd m
  rcases le_or_gt (d (i + 2)) (d i) with hc | hc
  · -- the place `i` has the largest twist
    have hpos : 0 < d i - d (i + 1) := by
      refine sub_pos.2 (lt_of_le_of_ne hm1 fun e => hne' ⟨e.symm, ?_⟩)
      exact le_antisymm (hc.trans e.symm.le) hm2
    rcases le_or_gt (d (i + 2) - d (i + 1)) (d i - d (i + 2)) with hb | hb
    · refine core p l hp hl x z hx2 hz1 hS i (i + 1) (i + 2) (i + 2) i (i + 1) hij hik hjk hik.symm hjk.symm hij
        (d i) (d (i + 1)) (d (i + 2)) (d (i + 2)) (d i) (d (i + 1)) (hd _) (hd _) (hd _) (hd _) (hd _) (hd _)
        (by linarith) hb (by ring) hpos V h0 h1 h2 h3 hAi hAj hAk fun v hv hv0 hvi hvj => ?_
      rcases vertices v hv i with h | ⟨m, h⟩ | h | h | h
      · exact absurd h hv0
      · have hm : m = i ∨ m = i + 1 ∨ m = i + 2 := by omega
        rcases hm with rfl | rfl | rfl
        exacts [absurd h hvj, .inl h, absurd h hvi]
      · right; right; left; rw [h]; simp only [vec]; module
      · right; right; right; rw [h]; simp only [vec]; module
      · right; left; rw [h]; simp only [vec]; module
    · -- reversed: the places `i`, `j` are exchanged and the twists change their sign
      have hAi' : vec p (i + 1) i (i + 2) z (x + -d (i + 1)) (x - -d (i + 1)) ∈ V := by
        convert hAj using 1; simp only [vec]; module
      have hAj' : vec p (i + 1) i (i + 2) (x - -d i) z (x + -d i) ∈ V := by
        convert hAi using 1; simp only [vec]; module
      have hAk' : vec p (i + 1) i (i + 2) (x + -d (i + 2)) (x - -d (i + 2)) z ∈ V := by
        convert hAk using 1; simp only [vec]; module
      refine core p l hp hl x z hx2 hz1 hS (i + 1) i (i + 2) (i + 2) (i + 1) i hij.symm hjk hik hjk.symm
        hik.symm hij.symm (-d (i + 1)) (-d i) (-d (i + 2)) (-d (i + 2)) (-d (i + 1)) (-d i) (hneg _) (hneg _)
        (hneg _) (hneg _) (hneg _) (hneg _) (by linarith) (by linarith) (by ring) (by linarith) V h0 h1 h2 h3
        hAi' hAj' hAk' fun v hv hv0 hvi hvj => ?_
      rcases vertices v hv i with h | ⟨m, h⟩ | h | h | h
      · exact absurd h hv0
      · have hm : m = i ∨ m = i + 1 ∨ m = i + 2 := by omega
        rcases hm with rfl | rfl | rfl
        exacts [.inl h, absurd h hvj, absurd h hvi]
      · right; right; right; rw [h]; simp only [vec]; module
      · right; right; left; rw [h]; simp only [vec]; module
      · right; left; rw [h]; simp only [vec]; module
  · -- the place `k` has the largest twist
    have hpos : 0 < d (i + 2) - d (i + 1) := by linarith
    rcases le_or_gt (d (i + 2) - d i) (d i - d (i + 1)) with hb | hb
    · refine core p l hp hl x z hx2 hz1 hS i (i + 1) (i + 2) (i + 1) (i + 2) i hij hik hjk hjk hij.symm hik.symm
        (d i) (d (i + 1)) (d (i + 2)) (d (i + 1)) (d (i + 2)) (d i) (hd _) (hd _) (hd _) (hd _) (hd _) (hd _)
        (by linarith) hb (by ring) hpos V h0 h1 h2 h3 hAi hAj hAk fun v hv hv0 hvi hvj => ?_
      rcases vertices v hv i with h | ⟨m, h⟩ | h | h | h
      · exact absurd h hv0
      · have hm : m = i ∨ m = i + 1 ∨ m = i + 2 := by omega
        rcases hm with rfl | rfl | rfl
        exacts [.inl h, absurd h hvi, absurd h hvj]
      · right; right; right; rw [h]; simp only [vec]; module
      · right; left; rw [h]; simp only [vec]; module
      · right; right; left; rw [h]; simp only [vec]; module
    · have hAi' : vec p i (i + 2) (i + 1) z (x + -d i) (x - -d i) ∈ V := by
        convert hAi using 1; simp only [vec]; module
      have hAj' : vec p i (i + 2) (i + 1) (x - -d (i + 2)) z (x + -d (i + 2)) ∈ V := by
        convert hAk using 1; simp only [vec]; module
      have hAk' : vec p i (i + 2) (i + 1) (x + -d (i + 1)) (x - -d (i + 1)) z ∈ V := by
        convert hAj using 1; simp only [vec]; module
      refine core p l hp hl x z hx2 hz1 hS i (i + 2) (i + 1) (i + 2) (i + 1) i hik hij hjk.symm hjk.symm
        hik.symm hij.symm (-d i) (-d (i + 2)) (-d (i + 1)) (-d (i + 2)) (-d (i + 1)) (-d i) (hneg _) (hneg _)
        (hneg _) (hneg _) (hneg _) (hneg _) (by linarith) (by linarith) (by ring) (by linarith) V h0 h1 h2 h3
        hAi' hAj' hAk' fun v hv hv0 hvi hvj => ?_
      rcases vertices v hv i with h | ⟨m, h⟩ | h | h | h
      · exact absurd h hv0
      · have hm : m = i ∨ m = i + 1 ∨ m = i + 2 := by omega
        rcases hm with rfl | rfl | rfl
        exacts [.inl h, absurd h hvj, absurd h hvi]
      · right; right; right; rw [h]; simp only [vec]; module
      · right; right; left; rw [h]; simp only [vec]; module
      · right; left; rw [h]; simp only [vec]; module

/-- The shape of the Septopert, with the twists `(-0.058, 0, 0.058)`. -/
example : IsRupert ({0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1} ∪
    Finset.univ.image fun m : Fin 3 => (2 / 7 : ℝ) • (EuclideanSpace.single m 1 : ℝ³)
      + (11 / 14 + ![-(29 / 500), 0, 29 / 500] m : ℝ) • EuclideanSpace.single (m + 1) 1
      + (11 / 14 - ![-(29 / 500), 0, 29 / 500] m : ℝ) • EuclideanSpace.single (m + 2) 1) := by
  refine isRupert_of_unequal_twists (fun m => EuclideanSpace.single m 1) 1 (11 / 14) (2 / 7)
    ![-(29 / 500), 0, 29 / 500] one_pos (fun a b => ?_) (by norm_num) (by norm_num) (by norm_num)
    (fun m => ?_) ?_
  · rw [EuclideanSpace.inner_single_left, PiLp.single_apply]
    simp
  · fin_cases m <;> norm_num [abs_le]
  · norm_num

end MinimalityExtra.Twisted

namespace MinimalityExtra

theorem unequalTwistsOfSeptopertFamilyRupert : UnequalTwistsOfSeptopertFamilyRupert :=
  fun p l x z d hl hp hx hz hS hd hne => Twisted.isRupert_of_unequal_twists p l x z d hl hp hx hz hS hd hne

end MinimalityExtra
