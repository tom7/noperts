module

public import MinimalityExtra
public import MinimalityExtra.ContactPassage
public import MinimalityExtra.ContactSlide

/-!
# Two copies with one common corner and opposite tilts

Take a `2 × 3` screen matrix `H`, a vector `n` with `H n = 0`, and a vector `d` of the plane. The two screens `H - d nᵀ` and `H + d nᵀ` have the same row products, so they are two shadows of one solid, up to a common linear map of the
screen. If one point of the inner copy is put on a point of the outer shadow, and all others are inside, then a small translation gives a passage. For a right-angled solid the contact is the tip, and the conditions are thirty
determinants. The same two screens with any shift of the inner copy give a second test.
-/

@[expose] public section

namespace OppositeTilts

open scoped RealInnerProductSpace Topology
open Finset Matrix Filter MinimalityExtra
open SlideCore (area)

/-! ## The proofs -/

theorem _root_.MinimalityExtra.twoScreensWithOneContactPointGiveAPassage : TwoScreensWithOneContactPointGiveAPassage := by
  intro V P Q hPQ g hg b s hs hne h
  obtain ⟨M, hM, hgM⟩ := MinimalityExtra.ContactPassage.exists_matrix hg
  set K := convexHull ℝ ((fun y : ℝ³ => P *ᵥ y.ofLp) '' (V : Set ℝ³)) with hK
  have hKc : Convex ℝ K := convex_convexHull ℝ _
  obtain ⟨z, hz⟩ := hne
  have hev : ∀ x ∈ V, ∀ᶠ ε in 𝓝[>] (0 : ℝ), Q *ᵥ (g x).ofLp + b + ε • (z - s) ∈ interior K := by
    intro x hx
    rcases h x hx with h1 | h1
    · have hc : Continuous fun ε : ℝ => Q *ᵥ (g x).ofLp + b + ε • (z - s) := by fun_prop
      have h2 : Tendsto (fun ε : ℝ => Q *ᵥ (g x).ofLp + b + ε • (z - s)) (𝓝 0) (𝓝 (Q *ᵥ (g x).ofLp + b)) := by simpa using hc.tendsto 0
      exact (h2.eventually (isOpen_interior.mem_nhds h1)).filter_mono nhdsWithin_le_nhds
    · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
      rw [h1]
      exact hKc.add_smul_sub_mem_interior hs hz hε
  obtain ⟨ε, hε⟩ := ((eventually_all_finset V).2 hev).exists
  have hMM : M * Mᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1 hM
  have hG : P * Pᵀ = (Q * M) * (Q * M)ᵀ := by
    rw [hPQ, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc M, hMM, Matrix.one_mul]
  have he : ∀ i j : Fin 3, ⟪(EuclideanSpace.single i 1 : ℝ³), EuclideanSpace.single j 1⟫ = if i = j then 1 else 0 := fun i j => by
    simp [PiLp.inner_apply, eq_comm]
  have hc : ∀ (x : ℝ³) (k : Fin 3), ⟪(EuclideanSpace.single k 1 : ℝ³), x - 0⟫ = x.ofLp k := fun x k => by
    simp [EuclideanSpace.inner_single_left]
  have hr : Set.range (fun j : V => P *ᵥ (j : ℝ³).ofLp) = (fun y : ℝ³ => P *ᵥ y.ofLp) '' (V : Set ℝ³) := by
    ext w; simp
  have hV : univ.image (Subtype.val : V → ℝ³) = V := by ext; simp
  rw [← hV]
  refine ContactSlide.isRupert_of_frames (v := Subtype.val) (f := fun k => EuclideanSpace.single k 1) (g := fun k => EuclideanSpace.single k 1) (r := 1) he he
    (x₀ := 0) (y₀ := 0) (cin := fun i => (i : ℝ³).ofLp) (cout := fun i => (i : ℝ³).ofLp) (fun _ _ => hc _ _) (fun _ _ => hc _ _) hG
    (Q *ᵥ (g 0).ofLp + b + ε • (z - s)) fun i => ?_
  rw [hr, ← hK]
  have e : (Q * M) *ᵥ (i : ℝ³).ofLp + (Q *ᵥ (g 0).ofLp + b + ε • (z - s)) = Q *ᵥ (g i).ofLp + b + ε • (z - s) := by
    rw [hgM (i : ℝ³), WithLp.ofLp_add, mulVec_add, ← mulVec_mulVec, Matrix.ofLp_toLpLin]
    abel
  rw [e]
  exact hε i i.2

theorem products_of_opposite_tilts (H : Matrix (Fin 2) (Fin 3) ℝ) (n : Fin 3 → ℝ) (d : Fin 2 → ℝ) (h : H *ᵥ n = 0) :
    (H - vecMulVec d n) * (H - vecMulVec d n)ᵀ = (H + vecMulVec d n) * (H + vecMulVec d n)ᵀ := by
  have h' : ∀ a, H a 0 * n 0 + H a 1 * n 1 + H a 2 * n 2 = 0 := fun a => by
    have := congrFun h a
    simpa [mulVec, dotProduct, Fin.sum_univ_three] using this
  ext a b
  simp only [Matrix.mul_apply, transpose_apply, Matrix.sub_apply, Matrix.add_apply, vecMulVec_apply, Fin.sum_univ_three]
  linear_combination (-2 * d b) * h' a + (-2 * d a) * h' b

theorem _root_.MinimalityExtra.twoCopiesWithOppositeTiltsAndOneContactPointGiveAPassage : TwoCopiesWithOppositeTiltsAndOneContactPointGiveAPassage := by
  intro V H n d h g hg b s K hs hne hin
  exact twoScreensWithOneContactPointGiveAPassage V _ _ (products_of_opposite_tilts H n d h) g hg b s hs hne hin

/-- The picture of a point with the coordinates `x`, for the screen with the sign `σ` and the axes in the order `e`. -/
def tiltPic (L : Fin 3 → ℝ) (α β h s σ : ℝ) (e : Fin 3 → Fin 3) (x : Fin 3 → ℝ) : Fin 2 → ℝ :=
  ![L (e 0) * x (e 0) + α * (L (e 2) * x (e 2)) + σ * h * (α * (L (e 0) * x (e 0)) + β * (L (e 1) * x (e 1)) - L (e 2) * x (e 2)),
    L (e 1) * x (e 1) + β * (L (e 2) * x (e 2)) + σ * s * (α * (L (e 0) * x (e 0)) + β * (L (e 1) * x (e 1)) - L (e 2) * x (e 2))]

/-- The two screens of a right-angled solid with opposite tilts. They have the same row products. -/
theorem screens (p : Fin 3 → ℝ³) (L : Fin 3 → ℝ) (π : Equiv.Perm (Fin 3)) (i k j : Fin 3) (hik : i ≠ k) (hkj : k ≠ j) (hij : i ≠ j) (hL : ∀ l, L l ≠ 0)
    (hp : ∀ a b, ⟪p a, p b⟫ = if a = b then L a ^ 2 else 0) (α β h s : ℝ) :
    ∃ P Q : Matrix (Fin 2) (Fin 3) ℝ, P * Pᵀ = Q * Qᵀ ∧ (∀ x : Fin 3 → ℝ, P *ᵥ (∑ l, x l • p l).ofLp = tiltPic L α β h s (-1) ![i, k, j] x) ∧
      ∀ x : Fin 3 → ℝ, Q *ᵥ (∑ l, x l • p l).ofLp = tiltPic L α β h s 1 (π ∘ ![i, k, j]) x := by
  let X (x : Fin 3 → ℝ) : ℝ³ := ∑ l, x l • p l
  let pic := tiltPic L α β h s
  let F (e : Fin 3 → Fin 3) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun m a => p (e m) a / L (e m)
  have hF : ∀ (e : Fin 3 → Fin 3) (y : ℝ³) (m : Fin 3), (F e *ᵥ y.ofLp) m = ⟪p (e m), y⟫ / L (e m) := by
    intro e y m
    simp only [F, mulVec, dotProduct, of_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_div]
    exact sum_congr rfl fun a _ => by ring
  have hFF : ∀ e : Fin 3 → Fin 3, Function.Injective e → F e * (F e)ᵀ = 1 := by
    intro e he
    ext a b
    have h1 : (F e * (F e)ᵀ) a b = ⟪p (e a), p (e b)⟫ / (L (e a) * L (e b)) := by
      simp only [F, Matrix.mul_apply, transpose_apply, of_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_div]
      exact sum_congr rfl fun c _ => by ring
    rw [h1, hp, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      have := hL (e a)
      rw [ite_eq_left rfl, ite_eq_left rfl]; field_simp
    · rw [ite_eq_right (he.ne hab), ite_eq_right hab, zero_div]
  have hX : ∀ (e : Fin 3 → Fin 3) (x : Fin 3 → ℝ), F e *ᵥ (X x).ofLp = fun m => L (e m) * x (e m) := by
    intro e x; ext m
    have h1 : ⟪p (e m), X x⟫ = x (e m) * L (e m) ^ 2 := by
      simp only [X, inner_sum, real_inner_smul_right, hp, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
    have := hL (e m)
    rw [hF, h1]; field_simp
  let H : Matrix (Fin 2) (Fin 3) ℝ := !![1, 0, α; 0, 1, β]
  let n : Fin 3 → ℝ := ![α, β, -1]
  let d : Fin 2 → ℝ := ![h, s]
  have hHn : H *ᵥ n = 0 := by
    ext a; fin_cases a <;> simp [H, n, mulVec, dotProduct, Fin.sum_univ_three]
  have hpic : ∀ (σ : ℝ) (e : Fin 3 → Fin 3) (x : Fin 3 → ℝ), (H + σ • vecMulVec d n) *ᵥ (F e *ᵥ (X x).ofLp) = pic σ e x := by
    intro σ e x
    rw [hX]; ext a
    change _ = tiltPic L α β h s σ e x a
    unfold tiltPic
    simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    fin_cases a
    · change (1 + σ * (h * α)) * (L (e 0) * x (e 0)) + (0 + σ * (h * β)) * (L (e 1) * x (e 1)) + (α + σ * (h * -1)) * (L (e 2) * x (e 2)) =
        L (e 0) * x (e 0) + α * (L (e 2) * x (e 2)) + σ * h * (α * (L (e 0) * x (e 0)) + β * (L (e 1) * x (e 1)) - L (e 2) * x (e 2))
      ring
    · change (0 + σ * (s * α)) * (L (e 0) * x (e 0)) + (1 + σ * (s * β)) * (L (e 1) * x (e 1)) + (β + σ * (s * -1)) * (L (e 2) * x (e 2)) =
        L (e 1) * x (e 1) + β * (L (e 2) * x (e 2)) + σ * s * (α * (L (e 0) * x (e 0)) + β * (L (e 1) * x (e 1)) - L (e 2) * x (e 2))
      ring
  have inj : Function.Injective ![i, k, j] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first
      | rfl
      | exact absurd hab hik | exact absurd hab.symm hik
      | exact absurd hab hkj | exact absurd hab.symm hkj
      | exact absurd hab hij | exact absurd hab.symm hij
  let P := (H + (-1 : ℝ) • vecMulVec d n) * F ![i, k, j]
  let Q := (H + (1 : ℝ) • vecMulVec d n) * F (π ∘ ![i, k, j])
  have hP : ∀ x, P *ᵥ (X x).ofLp = pic (-1) ![i, k, j] x := fun x => by rw [← mulVec_mulVec, hpic]
  have hQ : ∀ x, Q *ᵥ (X x).ofLp = pic 1 (π ∘ ![i, k, j]) x := fun x => by rw [← mulVec_mulVec, hpic]
  have hPQ : P * Pᵀ = Q * Qᵀ := by
    have key : ∀ (A : Matrix (Fin 2) (Fin 3) ℝ) (e : Fin 3 → Fin 3), Function.Injective e → (A * F e) * (A * F e)ᵀ = A * Aᵀ := by
      intro A e he
      rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (F e), hFF e he, Matrix.one_mul]
    rw [key _ _ inj, key _ _ (π.injective.comp inj), neg_one_smul, one_smul, ← sub_eq_add_neg]
    exact products_of_opposite_tilts H n d hHn
  exact ⟨P, Q, hPQ, hP, hQ⟩

theorem _root_.MinimalityExtra.rightAngledSolidIsRupertByOppositeTiltsWithTheTipsTogether : RightAngledSolidIsRupertByOppositeTiltsWithTheTipsTogether := by
  intro p q L π i k j hik hkj hij hL hp t α β h s pic out inn c side hyp
  set V : Finset ℝ³ := {∑ l, t l • p l, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, q l m • p m with hVdef
  let X (x : Fin 3 → ℝ) : ℝ³ := ∑ l, x l • p l
  obtain ⟨P, Q, hPQ, hP, hQ⟩ : ∃ P Q : Matrix (Fin 2) (Fin 3) ℝ, P * Pᵀ = Q * Qᵀ ∧ (∀ x, P *ᵥ (X x).ofLp = pic (-1) ![i, k, j] x) ∧
      ∀ x, Q *ᵥ (X x).ofLp = pic 1 (π ∘ ![i, k, j]) x :=
    screens p L π i k j hik hkj hij hL hp α β h s
  have hsingle : ∀ l, X (Pi.single l 1) = p l := fun l => by
    simp [X]
  have hmemT : X t ∈ V := by simp [V, X]
  have hmemS : ∀ l, X (Pi.single l 1) ∈ V := fun l => by
    rw [hsingle]; fin_cases l <;> simp [V]
  have hmemA : ∀ l, X (q l) ∈ V := fun l => mem_union_right _ (mem_image.2 ⟨l, mem_univ _, rfl⟩)
  set K := convexHull ℝ ((fun y : ℝ³ => P *ᵥ y.ofLp) '' (V : Set ℝ³)) with hK
  have hKm : ∀ x, X x ∈ V → pic (-1) ![i, k, j] x ∈ K := fun x hx => subset_convexHull ℝ _ ⟨X x, hx, hP x⟩
  have hc : ∀ m, X (c m) ∈ V := fun m => by
    fin_cases m
    exacts [hmemT, hmemS i, hmemA k, hmemA i, hmemS k, hmemT]
  have inside : ∀ x, (∀ m : Fin 5, 0 < side (out (c m.castSucc)) (out (c m.succ)) (inn x)) → pic (-1) ![i, k, j] t + inn x ∈ interior K := by
    intro x hx
    refine ContactSlide.mem_interior_of_path (convex_convexHull ℝ _) (v := fun m => pic (-1) ![i, k, j] (c m)) (fun m => hKm _ (hc m)) rfl fun m => ?_
    have e : area (pic (-1) ![i, k, j] (c m.castSucc)) (pic (-1) ![i, k, j] (c m.succ)) (pic (-1) ![i, k, j] t + inn x) =
        side (out (c m.castSucc)) (out (c m.succ)) (inn x) := by
      simp only [area, side, out, Pi.add_apply, Pi.sub_apply]; ring
    rw [e]; exact hx m
  have shift : ∀ x, Q *ᵥ (X x).ofLp + (pic (-1) ![i, k, j] t - pic 1 (π ∘ ![i, k, j]) t) = pic (-1) ![i, k, j] t + inn x := fun x => by
    rw [hQ]; simp only [inn]; abel
  refine twoScreensWithOneContactPointGiveAPassage V P Q hPQ id isometry_id (pic (-1) ![i, k, j] t - pic 1 (π ∘ ![i, k, j]) t)
    (pic (-1) ![i, k, j] t) (hKm t hmemT) ⟨_, inside _ fun m => (hyp m 0).1⟩ fun y hy => ?_
  rw [← hK, id]
  rcases mem_union.1 hy with hy | hy
  · simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · right
      change Q *ᵥ (X t).ofLp + _ = _
      rw [shift]; simp [inn]
    all_goals
      left
      rw [← hsingle, shift]
      exact inside _ fun m => (hyp m _).1
  · obtain ⟨l, -, rfl⟩ := mem_image.1 hy
    left
    change Q *ᵥ (X (q l)).ofLp + _ ∈ _
    rw [shift]
    exact inside _ fun m => (hyp m l).2

theorem _root_.MinimalityExtra.rightAngledSolidIsRupertByOppositeTiltsWithAShift : RightAngledSolidIsRupertByOppositeTiltsWithAShift := by
  intro p q L π i k j hik hkj hij hL hp t α β h s c pic out inn o side hyp
  set V : Finset ℝ³ := {∑ l, t l • p l, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, q l m • p m with hVdef
  let X (x : Fin 3 → ℝ) : ℝ³ := ∑ l, x l • p l
  obtain ⟨P, Q, hPQ, hP, hQ⟩ : ∃ P Q : Matrix (Fin 2) (Fin 3) ℝ, P * Pᵀ = Q * Qᵀ ∧ (∀ x, P *ᵥ (X x).ofLp = out x) ∧
      ∀ x, Q *ᵥ (X x).ofLp + c = inn x := by
    obtain ⟨P, Q, hPQ, hP, hQ⟩ := screens p L π i k j hik hkj hij hL hp α β h s
    exact ⟨P, Q, hPQ, hP, fun x => by rw [hQ]; rfl⟩
  have hsingle : ∀ l, X (Pi.single l 1) = p l := fun l => by
    simp [X]
  have hmemT : X t ∈ V := by simp [V, X]
  have hmemS : ∀ l, X (Pi.single l 1) ∈ V := fun l => by
    rw [hsingle]; fin_cases l <;> simp [V]
  have hmemA : ∀ l, X (q l) ∈ V := fun l => mem_union_right _ (mem_image.2 ⟨l, mem_univ _, rfl⟩)
  set K := convexHull ℝ ((fun y : ℝ³ => P *ᵥ y.ofLp) '' (V : Set ℝ³)) with hK
  have hKm : ∀ x, X x ∈ V → out x ∈ K := fun x hx => subset_convexHull ℝ _ ⟨X x, hx, hP x⟩
  have hc : ∀ m, X (o m) ∈ V := fun m => by
    fin_cases m
    exacts [hmemT, hmemS i, hmemA k, hmemA i, hmemS k, hmemT]
  have inside : ∀ x, (∀ m : Fin 5, 0 < side (out (o m.castSucc)) (out (o m.succ)) (inn x)) → Q *ᵥ (X x).ofLp + c ∈ interior K := by
    intro x hx
    rw [hQ]
    exact ContactSlide.mem_interior_of_path (convex_convexHull ℝ _) (v := fun m => out (o m)) (fun m => hKm _ (hc m)) rfl hx
  have iT := inside t fun m => (hyp m).1
  refine twoScreensWithOneContactPointGiveAPassage V P Q hPQ id isometry_id c (out t) (hKm t hmemT) ⟨_, iT⟩ fun y hy => .inl ?_
  rw [← hK, id]
  rcases mem_union.1 hy with hy | hy
  · simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact iT
    all_goals
      rw [← hsingle]
      exact inside _ fun m => ((hyp m).2 _).1
  · obtain ⟨l, -, rfl⟩ := mem_image.1 hy
    exact inside _ fun m => ((hyp m).2 l).2

theorem solid_eq (L : Fin 3 → ℝ) (q : Fin 3 → Fin 3 → ℝ) :
    rightAngledSolidOnTheAxes L q = {∑ l, (0 : Fin 3 → ℝ) l • EuclideanSpace.single l (L l), EuclideanSpace.single 0 (L 0), EuclideanSpace.single 1 (L 1), EuclideanSpace.single 2 (L 2)} ∪
      Finset.univ.image fun l => ∑ m, q l m • EuclideanSpace.single m (L m) := by
  simp [rightAngledSolidOnTheAxes]

theorem axes (L : Fin 3 → ℝ) (a b : Fin 3) : ⟪(EuclideanSpace.single a (L a) : ℝ³), EuclideanSpace.single b (L b)⟫ = if a = b then L a ^ 2 else 0 := by
  by_cases h : a = b
  · subst h; simp [sq]
  · simp [EuclideanSpace.inner_single_left, h]

theorem _root_.MinimalityExtra.twoRightAngledSolidsWithUnequalAxesAreRupertByOppositeTilts : TwoRightAngledSolidsWithUnequalAxesAreRupertByOppositeTilts := by
  constructor
  · rw [solid_eq]
    refine rightAngledSolidIsRupertByOppositeTiltsWithTheTipsTogether _ _ ![1016396 / 1000000, 983611 / 1000000, 988347 / 1000000] (Equiv.swap 2 1) 2 0 1
      (by decide) (by decide) (by decide) (fun l => by fin_cases l <;> norm_num) (axes _) 0 (2 / 5) (13 / 20)
      (2 * (988347 / 983611 - 1) / (988347 / 983611 + 1)) (2 * (988347 / 983611 - 1) / (988347 / 983611 + 1) / 5) fun m l => ?_
    have e1 : Equiv.swap (2 : Fin 3) 1 2 = 1 := by decide
    have e2 : Equiv.swap (2 : Fin 3) 1 0 = 0 := by decide
    have e3 : Equiv.swap (2 : Fin 3) 1 1 = 2 := by decide
    fin_cases m <;> fin_cases l <;> norm_num [e1, e2, e3, Pi.single_apply, Fin.ext_iff]
  · rw [solid_eq]
    refine rightAngledSolidIsRupertByOppositeTiltsWithTheTipsTogether _ _ ![991927 / 1000000, 990954 / 1000000, 1016902 / 1000000] (Equiv.swap 0 1) 0 2 1
      (by decide) (by decide) (by decide) (fun l => by fin_cases l <;> norm_num) (axes _) 0 (2 / 5) (13 / 20)
      (2 * (991927 / 990954 - 1) / (991927 / 990954 + 1)) (2 * (991927 / 990954 - 1) / (991927 / 990954 + 1) / 5) fun m l => ?_
    have e1 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
    have e2 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
    have e3 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
    fin_cases m <;> fin_cases l <;> norm_num [e1, e2, e3, Pi.single_apply, Fin.ext_iff]

end OppositeTilts
