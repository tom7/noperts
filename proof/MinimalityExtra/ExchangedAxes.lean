module

public import MinimalityExtra
public import MinimalityExtra.ContactSlide

/-!
# A right-angled solid with unequal axes is Rupert by an exchange of the axes

The solid has the vertices `p 0`, `p 1`, `p 2` on three perpendicular axes, at the distances `L 0`, `L 1`, `L 2` from the origin, three more vertices `∑ m, q l m • p m`, and a tip in the tetrahedron of the origin and the
vertices `p l`. The inner copy is the solid itself with the names of the axes permuted by `π`. It is viewed along the axis `j`, and so is the outer copy. In the coordinates divided by `L i` and `L k`, the outer shadow
contains the quadrilateral `(0, 0)`, `(1, 0)`, `(q j i, q j k)`, `(0, 1)`. If no axis `i`, `k` is made longer and one is made shorter, then a small turn and a small translation move the inner copy into its interior.

* `Walls`: What the proof uses from the faces.
* `rows`: The coordinates of a lower vertex on two axes are inside the quadrilateral of another lower vertex.
* `scaled`: A point of one quadrilateral, scaled down, is inside another one.
* `isRupert_of_exchange`: The passage.
* `rightAngledSolidIsRupertByAnExchangeOfAxes`, `rightAngledSolidWithCyclicCoordinatesIsRupert`, `septopertFamilyWithAnyUnequalAxesIsRupert`: The theorems.
* `Example.isRupert`: Cyclic coordinates with two different numbers off the diagonal, and the lengths 1, 2, 3.
-/

@[expose] public section

open scoped RealInnerProductSpace Matrix Topology
open Finset Filter Minimality

namespace ExchangedAxes

/-- What the passage uses from the faces: The coordinates are positive (faces at the tip), the face through `p i`, `p k` and the lower vertex `j`, and, if it is needed, the face through `p i` and the two other lower vertices. -/
structure Walls (q : Fin 3 → Fin 3 → ℝ) : Prop where
  pos : ∀ l m, 0 < q l m
  low : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → ∀ l, l ≠ j → q l i + q l k + (1 - q j i - q j k) / q j j * q l j < 1
  high : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → 1 < q j i + q j k → ∃ u v : ℝ, 0 < u ∧ 0 < v ∧
    q j i + u * q j j + v * q j k = 1 ∧ q k i + u * q k j + v * q k k = 1 ∧ q i i + u * q i j + v * q i k ≤ 1

/-- The point `(X, Y)` is inside the quadrilateral `(0, 0)`, `(1, 0)`, `(x, y)`, `(0, 1)`. -/
def Inner (x y X Y : ℝ) : Prop := 0 < X ∧ 0 < Y ∧ (X + Y < 1 ∨ 1 < x + y ∧ (1 - x) * Y < y * (1 - X) ∧ (1 - y) * X < x * (1 - Y))

/-- The convex hull of the four corners. -/
def quad (x y : ℝ) : Set (Fin 2 → ℝ) := convexHull ℝ {![0, 0], ![1, 0], ![x, y], ![0, 1]}

theorem other {i j k l : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hl : l ≠ j) : l = i ∨ l = k := by
  have : ∀ i j k l : Fin 3, i ≠ j → j ≠ k → i ≠ k → l ≠ j → l = i ∨ l = k := by decide
  exact this i j k l hij hjk hik hl

/-- One upper side. -/
theorem side {q : Fin 3 → Fin 3 → ℝ} (W : Walls q) {i j k l : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hl : l ≠ j) (hs : 1 < q j i + q j k) :
    q j i < 1 ∧ (1 - q j i) * q l k < q j k * (1 - q l i) := by
  obtain ⟨u, v, u0, v0, e1, e2, e3⟩ := W.high i j k hij hjk hik hs
  have f := W.low i j k hij hjk hik l hl
  have hh : q l i + u * q l j + v * q l k ≤ 1 := by
    obtain rfl | rfl := other hij hjk hik hl
    exacts [e3, e2.le]
  have x0 := W.pos j i
  have y0 := W.pos j k
  have z0 := W.pos j j
  obtain ⟨c, hc⟩ : ∃ c, c * q j j = 1 - q j i - q j k := ⟨_, div_mul_cancel₀ _ z0.ne'⟩
  have ec : (1 - q j i - q j k) / q j j = c := by rw [← hc, mul_div_cancel_right₀ _ z0.ne']
  rw [ec] at f
  have cn : c < 0 := neg_of_mul_neg_left (by linarith : c * q j j < 0) z0.le
  -- the combination of the two faces in which the coordinate of the axis `j` cancels
  have key : (u - c * v) * q j k = (u - c) * (1 - q j i) := by linear_combination (-c) * e1 + u * hc
  have mpos : 0 < u - c * v := by nlinarith [mul_pos (neg_pos.2 cn) v0]
  have dpos : 0 < u - c := by linarith
  have x1 : q j i < 1 := by
    have : 0 < (u - c) * (1 - q j i) := key ▸ mul_pos mpos y0
    linarith [pos_of_mul_pos_right this dpos.le]
  have w : (u - c) * q l i + (u - c * v) * q l k < u - c := by
    nlinarith [mul_lt_mul_of_pos_left f u0, mul_le_mul_of_nonneg_left hh (neg_pos.2 cn).le]
  refine ⟨x1, lt_of_mul_lt_mul_left ?_ dpos.le⟩
  have := mul_lt_mul_of_pos_right w y0
  have e : (u - c * v) * q j k * q l k = (u - c) * (1 - q j i) * q l k := by rw [key]
  have : (u - c) * ((1 - q j i) * q l k) < (u - c) * (q j k * (1 - q l i)) := by linarith
  linarith

/-- The coordinates of a lower vertex are inside the quadrilateral of another one. -/
theorem rows {q : Fin 3 → Fin 3 → ℝ} (W : Walls q) {i j k l : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hl : l ≠ j) : Inner (q j i) (q j k) (q l i) (q l k) := by
  refine ⟨W.pos _ _, W.pos _ _, ?_⟩
  by_cases hs : 1 < q j i + q j k
  · refine .inr ⟨hs, (side W hij hjk hik hl hs).2, ?_⟩
    have := (side W hjk.symm hij.symm hik.symm hl (by linarith)).2
    linarith
  · have f := W.low i j k hij hjk hik l hl
    have c0 : 0 ≤ (1 - q j i - q j k) / q j j := div_nonneg (by linarith) (W.pos j j).le
    exact .inl (by linarith [mul_nonneg c0 (W.pos l j).le])

theorem corners_mem (x y : ℝ) : ![0, 0] ∈ quad x y ∧ ![1, 0] ∈ quad x y ∧ ![x, y] ∈ quad x y ∧ ![0, 1] ∈ quad x y := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact subset_convexHull ℝ _ (by simp)

/-- A point of the lower triangle is inside. -/
theorem triangle_mem {K : Set (Fin 2 → ℝ)} (hK : Convex ℝ K) (h0 : ![0, 0] ∈ K) (h1 : ![1, 0] ∈ K) (h2 : ![0, 1] ∈ K) {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) (h : X + Y < 1) : ![X, Y] ∈ interior K := by
  refine ContactSlide.mem_interior_of_path hK (M := 2) (v := ![![0, 0], ![1, 0], ![0, 1], ![0, 0]]) (fun n => ?_) rfl (fun n => ?_)
  · fin_cases n
    exacts [h0, h1, h2, h0]
  · fin_cases n <;> simp [SlideCore.area] <;> linarith

theorem inner_mem {x y X Y : ℝ} (h : Inner x y X Y) : ![X, Y] ∈ interior (quad x y) := by
  obtain ⟨c0, c1, c2, c3⟩ := corners_mem x y
  obtain ⟨hX, hY, h | ⟨-, h1, h2⟩⟩ := h
  · exact triangle_mem (convex_convexHull ℝ _) c0 c1 c3 hX hY h
  · refine ContactSlide.mem_interior_of_path (convex_convexHull ℝ _) (M := 3) (v := ![![0, 0], ![1, 0], ![x, y], ![0, 1], ![0, 0]]) (fun n => ?_) rfl (fun n => ?_)
    · fin_cases n
      exacts [c0, c1, c2, c3, c0]
    · fin_cases n <;> simp [SlideCore.area] <;> linarith

/-- A point of one quadrilateral, scaled down, is inside another one if the scaled corner is. -/
theorem scaled {x y x' y' X Y a b : ℝ} (a0 : 0 < a) (a1 : a ≤ 1) (b0 : 0 < b) (b1 : b ≤ 1) (h : Inner x' y' X Y) (hP : Inner x y (a * x') (b * y')) : ![a * X, b * Y] ∈ interior (quad x y) := by
  obtain ⟨c0, c1, -, c3⟩ := corners_mem x y
  have hK : Convex ℝ (quad x y) := convex_convexHull ℝ _
  let M : (Fin 2 → ℝ) ≃ₜ (Fin 2 → ℝ) := Homeomorph.piCongrRight fun n => Homeomorph.mulLeft₀ (![a, b] n) (by fin_cases n; exacts [a0.ne', b0.ne'])
  let N : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := LinearMap.pi fun n => ![a, b] n • LinearMap.proj n
  have MN : ⇑M = ⇑N := by
    funext z n
    rfl
  have ev : ∀ u v : ℝ, M ![u, v] = ![a * u, b * v] := fun u v => by
    funext n; fin_cases n <;> rfl
  have sub : quad x' y' ⊆ M ⁻¹' quad x y := by
    refine convexHull_min ?_ (MN ▸ hK.linear_preimage N)
    have ax : ![a, 0] ∈ quad x y := by
      have := hK c0 c1 (sub_nonneg.2 a1) a0.le (by ring)
      simpa using this
    have ay : ![0, b] ∈ quad x y := by
      have := hK c0 c3 (sub_nonneg.2 b1) b0.le (by ring)
      simpa using this
    rintro _ (rfl | rfl | rfl | rfl) <;> rw [Set.mem_preimage, ev]
    · simpa using c0
    · simpa using ax
    · exact interior_subset (inner_mem hP)
    · simpa using ay
  have := interior_mono sub (inner_mem h)
  rw [← M.preimage_interior, Set.mem_preimage, ev] at this
  exact this

/-! ## The passage -/

/-- The screen in coordinates divided by `L i` and `L k`, with a turn of the axis `i` or `k` towards the axis `j`. -/
noncomputable def screen (L : Fin 3 → ℝ) (i j k : Fin 3) (c s c' s' : ℝ) : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![fun m => if m = i then c / L i else if m = j then s / L i else 0, fun m => if m = k then c' / L k else if m = j then s' / L k else 0]

theorem sum_three (f : Fin 3 → ℝ) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : ∑ m, f m = f i + f j + f k := by
  have : (univ : Finset (Fin 3)) = {i, j, k} := by revert i j k; decide
  rw [this, sum_insert (by simp [hij, hik]), sum_pair hjk, add_assoc]

section

variable {L : Fin 3 → ℝ} {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)

include hij hjk hik

theorem screen_mulVec (c s c' s' : ℝ) (w : Fin 3 → ℝ) : screen L i j k c s c' s' *ᵥ w = ![(c * w i + s * w j) / L i, (c' * w k + s' * w j) / L k] := by
  funext n
  fin_cases n <;> simp only [screen, Matrix.mulVec, dotProduct] <;> rw [sum_three _ hij hjk hik] <;> simp [hij, hij.symm, hjk, hjk.symm, hik, hik.symm] <;> ring

theorem screen_gram {c s c' s' : ℝ} (h : c ^ 2 + s ^ 2 = 1) (h' : c' ^ 2 + s' ^ 2 = 1) (h0 : s * s' = 0) :
    screen L i j k 1 0 1 0 * (screen L i j k 1 0 1 0)ᵀ = screen L i j k c s c' s' * (screen L i j k c s c' s')ᵀ := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [sum_three _ hij hjk hik, sum_three _ hij hjk hik]
  have e0 : s / L i * (s' / L k) = 0 := by rw [div_mul_div_comm, h0, zero_div]
  have e1 : s' / L k * (s / L i) = 0 := by rw [mul_comm, e0]
  fin_cases a <;> fin_cases b <;> simp [screen, hij, hij.symm, hjk, hjk.symm, hik, hik.symm, e0, e1]
  · linear_combination (-(L i)⁻¹ ^ 2) * h
  · linear_combination (-(L k)⁻¹ ^ 2) * h'

end

/-- A point of the closed lower triangle without the slanted side moves inside by a small translation. -/
theorem eventually_low {K : Set (Fin 2 → ℝ)} (hK : Convex ℝ K) (h0 : ![0, 0] ∈ K) (h1 : ![1, 0] ∈ K) (h2 : ![0, 1] ∈ K) {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (h : X + Y < 1) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ![X, Y] + ![τ, τ] ∈ interior K := by
  have s : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ < (1 - X - Y) / 2 := nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
  filter_upwards [s, self_mem_nhdsWithin] with τ h3 (h4 : 0 < τ)
  have e : ![X, Y] + ![τ, τ] = ![X + τ, Y + τ] := by simp
  rw [e]
  exact triangle_mem hK h0 h1 h2 (by linarith) (by linarith) (by linarith)

theorem eventually_inner {K : Set (Fin 2 → ℝ)} {z : Fin 2 → ℝ} (h : z ∈ interior K) : ∀ᶠ τ in 𝓝[>] (0 : ℝ), z + ![τ, τ] ∈ interior K := by
  have c : Continuous fun τ : ℝ => z + ![τ, τ] := by fun_prop
  have : z + ![(0 : ℝ), 0] = z := by
    funext n; fin_cases n <;> simp
  exact nhdsWithin_le_nhds (c.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (this.symm ▸ h)))

/-- **The passage.** The inner copy is the solid with the axes permuted by `π`. -/
theorem isRupert_of_exchange {p : Fin 3 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {L : Fin 3 → ℝ} {π : Equiv.Perm (Fin 3)} {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hL : ∀ l, 0 < L l) (hp : ∀ a b, ⟪p a, p b⟫ = if a = b then L a ^ 2 else 0) (W : Walls q) (ha : L (π i) ≤ L i) (hb : L (π k) ≤ L k) (hne : L (π i) ≠ L i ∨ L (π k) ≠ L k)
    (hP : Inner (q j i) (q j k) (L (π i) / L i * q (π j) (π i)) (L (π k) / L k * q (π j) (π k))) {t : Fin 3 → ℝ} (t0 : ∀ l, 0 ≤ t l) (t1 : ∑ l, t l ≤ 1) :
    IsRupert ({∑ l, t l • p l, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, q l m • p m) := by
  -- the vertices in the coordinates of the axes
  let κ : Unit ⊕ Fin 3 ⊕ Fin 3 → Fin 3 → ℝ := Sum.elim (fun _ => t) (Sum.elim (fun l => Pi.single l 1) q)
  let v : Unit ⊕ Fin 3 ⊕ Fin 3 → ℝ³ := fun n => ∑ m, κ n m • p m
  have hv : univ.image v = ({∑ l, t l • p l, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, q l m • p m) := by
    have h1 : ∀ l, v (.inr (.inl l)) = p l := fun l => by simp [v, κ, Pi.single_apply, ite_smul]
    have h0 : v (.inl ()) = ∑ l, t l • p l := rfl
    have h2 : ∀ l, v (.inr (.inr l)) = ∑ m, q l m • p m := fun l => rfl
    ext z
    simp only [mem_image, mem_univ, true_and, mem_union, mem_insert, mem_singleton]
    constructor
    · rintro ⟨u | l | l, rfl⟩
      · exact .inl (.inl h0)
      · rw [h1]
        fin_cases l <;> simp
      · exact .inr ⟨l, rfl⟩
    · rintro ((rfl | rfl | rfl | rfl) | ⟨l, rfl⟩)
      exacts [⟨.inl (), h0⟩, ⟨.inr (.inl 0), h1 0⟩, ⟨.inr (.inl 1), h1 1⟩, ⟨.inr (.inl 2), h1 2⟩, ⟨.inr (.inr l), h2 l⟩]
  rw [← hv]
  let e : Fin 3 → ℝ³ := fun l => (L l)⁻¹ • p l
  have he : ∀ a b, ⟪e a, e b⟫ = if a = b then 1 else 0 := by
    intro a b
    simp only [e, real_inner_smul_left, real_inner_smul_right, hp]
    have := (hL a).ne'
    split_ifs with h
    · subst h; field_simp
    · simp
  have hco : ∀ n m, ⟪e m, v n - 0⟫ = κ n m * L m := by
    intro n m
    simp only [sub_zero, v, e, inner_sum, real_inner_smul_left, real_inner_smul_right, hp, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
    have := (hL m).ne'
    field_simp
  -- the turn
  let C : ℝ → ℝ := fun θ => (1 - θ ^ 2) / (1 + θ ^ 2)
  let S : ℝ → ℝ := fun θ => 2 * θ / (1 + θ ^ 2)
  let c : ℝ → ℝ := fun θ => if L (π i) = L i then C θ else 1
  let s : ℝ → ℝ := fun θ => if L (π i) = L i then S θ else 0
  let c' : ℝ → ℝ := fun θ => if L (π k) = L k then C θ else 1
  let s' : ℝ → ℝ := fun θ => if L (π k) = L k then S θ else 0
  have d0 : ∀ θ : ℝ, 1 + θ ^ 2 ≠ 0 := fun θ => by positivity
  have CS : ∀ θ, C θ ^ 2 + S θ ^ 2 = 1 := fun θ => by
    have := d0 θ; simp only [C, S]; field_simp; ring
  have cont : Continuous C ∧ Continuous S := ⟨Continuous.div (by fun_prop) (by fun_prop) d0, Continuous.div (by fun_prop) (by fun_prop) d0⟩
  have cc : Continuous c ∧ Continuous s ∧ Continuous c' ∧ Continuous s' := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [c, s, c', s'] <;> split_ifs <;> first | exact cont.1 | exact cont.2 | exact continuous_const
  have z0 : c 0 = 1 ∧ s 0 = 0 ∧ c' 0 = 1 ∧ s' 0 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [c, s, c', s', C, S]
  have Li := hL i
  have Lk := hL k
  obtain ⟨a, hae⟩ : ∃ a, a = L (π i) / L i := ⟨_, rfl⟩
  obtain ⟨b, hbe⟩ : ∃ b, b = L (π k) / L k := ⟨_, rfl⟩
  rw [← hae, ← hbe] at hP
  have a0 : 0 < a := hae ▸ div_pos (hL _) Li
  have b0 : 0 < b := hbe ▸ div_pos (hL _) Lk
  have a1 : a ≤ 1 := hae ▸ (div_le_one Li).2 ha
  have b1 : b ≤ 1 := hbe ▸ (div_le_one Lk).2 hb
  -- the three lower vertices of the inner copy
  let K : Set (Fin 2 → ℝ) := quad (q j i) (q j k)
  have hK : Convex ℝ K := convex_convexHull ℝ _
  let low : Fin 3 → ℝ → Fin 2 → ℝ := fun r θ =>
    ![c θ * (a * q (π r) (π i)) + s θ * (q (π r) (π j) * L (π j) / L i), c' θ * (b * q (π r) (π k)) + s' θ * (q (π r) (π j) * L (π j) / L k)]
  have low0 : ∀ r, low r 0 ∈ interior K := by
    intro r
    have E : low r 0 = ![a * q (π r) (π i), b * q (π r) (π k)] := by simp [low, z0]
    rw [E]
    by_cases hr : r = j
    · subst hr; exact inner_mem hP
    · refine scaled a0 a1 b0 b1 (rows W (π.injective.ne hij) (π.injective.ne hjk) (π.injective.ne hik) (π.injective.ne hr)) hP
  -- the size of the turn
  have ev : ∀ᶠ θ in 𝓝[>] (0 : ℝ), (∀ r, low r θ ∈ interior K) ∧ θ < 1 ∧ S θ * (L (π j) / L i) < 1 ∧ S θ * (L (π j) / L k) < 1 := by
    refine nhdsWithin_le_nhds (Filter.Eventually.and (eventually_all.2 fun r => ?_) (Filter.Eventually.and (Iio_mem_nhds one_pos) (Filter.Eventually.and ?_ ?_)))
    · have : Continuous (low r) := by
        obtain ⟨h1, h2, h3, h4⟩ := cc
        refine continuous_pi fun n => ?_
        fin_cases n <;> simp [low] <;> fun_prop
      exact this.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (low0 r))
    all_goals
      refine ContinuousAt.eventually_lt (by have := cont.2; fun_prop) continuousAt_const ?_
      simp [S]
  obtain ⟨θ, ⟨hlow, θ1, sj, sk⟩, (θ0 : 0 < θ)⟩ := (ev.and self_mem_nhdsWithin).exists
  have C0 : 0 < C θ := div_pos (by nlinarith) (by positivity)
  have C1 : C θ < 1 := (div_lt_one (by positivity)).2 (by nlinarith)
  have S0 : 0 < S θ := div_pos (by linarith) (by positivity)
  have ss : s θ * s' θ = 0 := by
    simp only [s, s']
    split_ifs with h h'
    · exact absurd h (hne.resolve_right (not_not_intro h'))
    all_goals simp
  have cs : c θ ^ 2 + s θ ^ 2 = 1 := by
    simp only [c, s]; split_ifs
    exacts [CS θ, by norm_num]
  have cs' : c' θ ^ 2 + s' θ ^ 2 = 1 := by
    simp only [c', s']; split_ifs
    exacts [CS θ, by norm_num]
  have ca : 0 ≤ c θ * a ∧ c θ * a < 1 := by
    simp only [c]; split_ifs with h
    · have : a = 1 := by rw [hae, h, div_self Li.ne']
      rw [this, mul_one]; exact ⟨C0.le, C1⟩
    · rw [one_mul]; exact ⟨a0.le, hae ▸ (div_lt_one Li).2 (lt_of_le_of_ne ha h)⟩
  have cb : 0 ≤ c' θ * b ∧ c' θ * b < 1 := by
    simp only [c']; split_ifs with h
    · have : b = 1 := by rw [hbe, h, div_self Lk.ne']
      rw [this, mul_one]; exact ⟨C0.le, C1⟩
    · rw [one_mul]; exact ⟨b0.le, hbe ▸ (div_lt_one Lk).2 (lt_of_le_of_ne hb h)⟩
  -- all vertices of the inner copy except the tip
  let P := screen L i j k 1 0 1 0
  let Q := screen L i j k (c θ) (s θ) (c' θ) (s' θ)
  let cin : Unit ⊕ Fin 3 ⊕ Fin 3 → Fin 3 → ℝ := fun n m => κ n (π m) * L (π m)
  let cout : Unit ⊕ Fin 3 ⊕ Fin 3 → Fin 3 → ℝ := fun n m => κ n m * L m
  let H : Set (Fin 2 → ℝ) := convexHull ℝ (Set.range fun n => P *ᵥ cout n)
  have hH : Convex ℝ H := convex_convexHull ℝ _
  have out : ∀ n, P *ᵥ cout n = ![κ n i, κ n k] := fun n => by
    rw [screen_mulVec hij hjk hik]
    simp only [cout, one_mul, zero_mul, add_zero, mul_div_cancel_right₀ _ Li.ne', mul_div_cancel_right₀ _ Lk.ne']
  have mem : ∀ n, ![κ n i, κ n k] ∈ H := fun n => out n ▸ subset_convexHull ℝ _ (Set.mem_range_self n)
  have m0 : ![0, 0] ∈ H := by simpa [κ, hij, hjk.symm] using mem (.inr (.inl j))
  have m1 : ![1, 0] ∈ H := by simpa [κ, hik.symm] using mem (.inr (.inl i))
  have m2 : ![0, 1] ∈ H := by simpa [κ, hik] using mem (.inr (.inl k))
  have m3 : ![q j i, q j k] ∈ H := mem (.inr (.inr j))
  have KH : K ⊆ H := by
    refine convexHull_min ?_ hH
    rintro _ (rfl | rfl | rfl | rfl)
    exacts [m0, m1, m3, m2]
  have inK : ∀ {z}, z ∈ interior K → ∀ᶠ τ in 𝓝[>] (0 : ℝ), z + ![τ, τ] ∈ interior H := fun h => eventually_inner (interior_mono KH h)
  have Alow : ∀ r, Q *ᵥ cin (.inr (.inr (π r))) = low r θ := fun r => by
    rw [screen_mulVec hij hjk hik]
    funext n; fin_cases n <;> simp [cin, κ, low, hae, hbe] <;> ring
  have base : ∀ r, ∀ᶠ τ in 𝓝[>] (0 : ℝ), Q *ᵥ cin (.inr (.inl (π r))) + ![τ, τ] ∈ interior H := by
    intro r
    rw [screen_mulVec hij hjk hik]
    have hr : r = i ∨ r = j ∨ r = k := by
      by_cases h : r = j
      exacts [.inr (.inl h), (other hij hjk hik h).imp_right .inr]
    have z : ∀ m, cin (.inr (.inl (π r))) m = if m = r then L (π r) else 0 := fun m => by
      simp only [cin, κ, Sum.elim_inr, Sum.elim_inl, Pi.single_apply, π.injective.eq_iff]
      split_ifs with h
      · rw [h, one_mul]
      · rw [zero_mul]
    simp only [z]
    rcases hr with rfl | rfl | rfl
    · have E : ![(c θ * L (π r) + s θ * 0) / L r, (c' θ * 0 + s' θ * 0) / L k] = ![c θ * a, 0] := by
        rw [hae]; simp [mul_div_assoc]
      simp only [ite_true, ite_eq_right hij.symm, ite_eq_right hik.symm]
      rw [E]
      exact eventually_low hH m0 m1 m2 ca.1 le_rfl (by linarith [ca.2])
    · simp only [ite_eq_right hij, ite_eq_right hjk.symm, ite_true, mul_zero, zero_add]
      have sL : 0 ≤ s θ * L (π r) / L i ∧ s θ * L (π r) / L i < 1 := by
        rw [mul_div_assoc]
        simp only [s]; split_ifs
        · exact ⟨mul_nonneg S0.le (div_pos (hL _) Li).le, sj⟩
        · simp
      have sL' : 0 ≤ s' θ * L (π r) / L k ∧ s' θ * L (π r) / L k < 1 := by
        rw [mul_div_assoc]
        simp only [s']; split_ifs
        · exact ⟨mul_nonneg S0.le (div_pos (hL _) Lk).le, sk⟩
        · simp
      refine eventually_low hH m0 m1 m2 sL.1 sL'.1 ?_
      rcases mul_eq_zero.1 ss with h | h
      · rw [h, zero_mul, zero_div, zero_add]; exact sL'.2
      · rw [h, zero_mul, zero_div, add_zero]; exact sL.2
    · have E : ![(c θ * 0 + s θ * 0) / L i, (c' θ * L (π r) + s' θ * 0) / L r] = ![0, c' θ * b] := by
        rw [hbe]; simp [mul_div_assoc]
      simp only [ite_true, ite_eq_right hik, ite_eq_right hjk]
      rw [E]
      exact eventually_low hH m0 m1 m2 le_rfl cb.1 (by linarith [cb.2])
  have origin : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ![τ, τ] ∈ interior H := by
    filter_upwards [eventually_low hH m0 m1 m2 le_rfl le_rfl (by norm_num : (0 : ℝ) + 0 < 1)] with τ h
    have E : ![(0 : ℝ), 0] + ![τ, τ] = ![τ, τ] := by simp
    rwa [E] at h
  have all : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ![τ, τ] ∈ interior H ∧ (∀ r, Q *ᵥ cin (.inr (.inl (π r))) + ![τ, τ] ∈ interior H) ∧ ∀ r, Q *ᵥ cin (.inr (.inr (π r))) + ![τ, τ] ∈ interior H :=
    origin.and ((eventually_all.2 base).and (eventually_all.2 fun r => (Alow r).symm ▸ inK (hlow r)))
  obtain ⟨τ, o, hB, hA⟩ := all.exists
  refine ContactSlide.isRupert_of_frames (v := v) (f := fun m => e (π m)) (g := e) (r := 1) (x₀ := 0) (y₀ := 0) (cin := cin) (cout := cout) (P₁ := P) (P₂ := Q)
    (fun a b => by rw [he]; simp only [π.injective.eq_iff]) he (fun n m => hco n (π m)) hco (screen_gram hij hjk hik cs cs' ss) ![τ, τ] ?_
  rintro (u | l | l)
  · -- the tip is in the tetrahedron of the origin and the vertices on the axes
    have E : Q *ᵥ cin (.inl u) + ![τ, τ] = ∑ n : Fin 4, (Fin.cons (1 - ∑ l, t l) t : Fin 4 → ℝ) n •
        (Fin.cons ![τ, τ] (fun l => Q *ᵥ cin (.inr (.inl l)) + ![τ, τ]) : Fin 4 → Fin 2 → ℝ) n := by
      have lin : cin (.inl u) = ∑ l, t l • cin (.inr (.inl l)) := by
        funext m
        simp [cin, κ, Finset.sum_apply, Pi.single_apply]
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, smul_add, sum_add_distrib, ← sum_smul]
      rw [lin, Matrix.mulVec_sum]
      simp only [Matrix.mulVec_smul]
      module
    rw [E]
    refine hH.interior.sum_mem (fun n _ => ?_) ?_ (fun n _ => ?_)
    · refine Fin.cases ?_ (fun l => ?_) n
      · simpa using t1
      · simpa using t0 l
    · rw [Fin.sum_univ_succ]; simp
    · refine Fin.cases o (fun l => ?_) n
      simpa using hB (π.symm l)
  · simpa using hB (π.symm l)
  · simpa using hA (π.symm l)

/-! ## The faces -/

/-- The faces give `Walls`. -/
theorem walls_of_faces {p : Fin 3 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {x : Fin 7 → ℝ³} (hx : x = ![p 0, p 1, p 2, ∑ m, q 0 m • p m, ∑ m, q 1 m • p m, ∑ m, q 2 m • p m, 0])
    (hf : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, MinimalityExtra.IsOuterNormal x t m)
    (hs : ∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, MinimalityExtra.IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) : Walls q := by
  -- the seven points
  let B : Fin 3 → Fin 7 := ![0, 1, 2]
  let A : Fin 3 → Fin 7 := ![3, 4, 5]
  have xB : ∀ l, x (B l) = p l := fun l => by subst hx; fin_cases l <;> rfl
  have xA : ∀ l, x (A l) = ∑ m, q l m • p m := fun l => by subst hx; fin_cases l <;> rfl
  have x6 : x 6 = 0 := by subst hx; rfl
  have val : ∀ (m : ℝ³) l, ⟪m, x (A l)⟫ = ∑ n, q l n * ⟪m, p n⟫ := fun m l => by
    rw [xA, inner_sum]; simp only [real_inner_smul_right]
  -- what a face says
  have face : ∀ (t : Finset (Fin 7)) (m : ℝ³), MinimalityExtra.IsOuterNormal x t m → ∀ a ∈ t, (∀ b ∈ t, ⟪m, x b⟫ = ⟪m, x a⟫) ∧ (∀ b ∉ t, ⟪m, x b⟫ < ⟪m, x a⟫) :=
    fun t m h a ha => ⟨fun b hb => (h a ha b).1 hb, fun b hb => (h a ha b).2 hb⟩
  -- the faces at the tip
  have tip : ∀ i : Fin 3, ∃ m : ℝ³, (∀ n, n ≠ i → ⟪m, p n⟫ = 0) ∧ ⟪m, p i⟫ < 0 ∧ ∀ l, ⟪m, x (A l)⟫ < 0 := by
    intro i
    have key : ∃ t : Finset (Fin 7), (∃ m, MinimalityExtra.IsOuterNormal x t m) ∧ 6 ∈ t ∧ (∀ n, n ≠ i → B n ∈ t) ∧ B i ∉ t ∧ ∀ l, A l ∉ t := by
      fin_cases i
      · exact ⟨{1, 2, 6}, hf _ (by simp), by decide, by decide, by decide, by decide⟩
      · exact ⟨{0, 2, 6}, hf _ (by simp), by decide, by decide, by decide, by decide⟩
      · exact ⟨{0, 1, 6}, hf _ (by simp), by decide, by decide, by decide, by decide⟩
    obtain ⟨t, ⟨m, hm⟩, h6, hB, hBi, hA⟩ := key
    obtain ⟨on, off⟩ := face t m hm 6 h6
    rw [x6, inner_zero_right] at on off
    exact ⟨m, fun n hn => xB n ▸ on _ (hB n hn), xB i ▸ off _ hBi, fun l => off _ (hA l)⟩
  have pos : ∀ l i, 0 < q l i := by
    intro l i
    obtain ⟨m, h0, hi, hA⟩ := tip i
    have h := hA l
    rw [val, sum_eq_single i (fun n _ hn => by rw [h0 n hn, mul_zero]) (by simp)] at h
    exact pos_of_mul_neg_left h hi.le
  refine ⟨pos, fun i j k hij hjk hik l hl => ?_, fun i j k hij hjk hik _ => ?_⟩
  · have key : ∃ t : Finset (Fin 7), (∃ m, MinimalityExtra.IsOuterNormal x t m) ∧ (6 : Fin 7) ∉ t ∧ (∀ n, n ≠ j → B n ∈ t) ∧ A j ∈ t ∧ ∀ l, l ≠ j → A l ∉ t := by
      clear hij hjk hik hl
      fin_cases j
      · exact ⟨{1, 2, 3}, hf _ (by simp), by decide, by decide, by decide, by decide⟩
      · exact ⟨{0, 2, 4}, hf _ (by simp), by decide, by decide, by decide, by decide⟩
      · exact ⟨{0, 1, 5}, hf _ (by simp), by decide, by decide, by decide, by decide⟩
    obtain ⟨t, ⟨m, hm⟩, h6, hB, hAj, hA⟩ := key
    obtain ⟨on, off⟩ := face t m hm (A j) hAj
    have h0 := off 6 h6
    rw [x6, inner_zero_right] at h0
    obtain ⟨H, hH⟩ : ∃ H, H = ⟪m, x (A j)⟫ := ⟨_, rfl⟩
    rw [← hH] at on off h0
    have pi : ⟪m, p i⟫ = H := xB i ▸ on _ (hB i hij)
    have pk : ⟪m, p k⟫ = H := xB k ▸ on _ (hB k hjk.symm)
    have ej := hH
    rw [val, sum_three _ hij hjk hik, pi, pk] at ej
    have el := off _ (hA l hl)
    rw [val, sum_three _ hij hjk hik, pi, pk] at el
    have z0 := pos j j
    have w : ⟪m, p j⟫ = (1 - q j i - q j k) / q j j * H := by
      rw [div_mul_eq_mul_div, eq_div_iff z0.ne']; linear_combination -ej
    rw [w] at el
    refine lt_of_mul_lt_mul_right (a := H) ?_ h0.le
    linear_combination el
  · have key : ∃ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), (∃ m, MinimalityExtra.IsOuterNormal x t m) ∧ (6 : Fin 7) ∉ t ∧ B i ∈ t ∧ (∀ l, l ≠ i → A l ∈ t) ∧ A i ∉ t := by
      clear hij hjk hik
      fin_cases i
      · exact ⟨{0, 4, 5}, by simp, hf _ (by simp), by decide, by decide, by decide, by decide⟩
      · exact ⟨{1, 3, 5}, by simp, hf _ (by simp), by decide, by decide, by decide, by decide⟩
      · exact ⟨{2, 3, 4}, by simp, hf _ (by simp), by decide, by decide, by decide, by decide⟩
    obtain ⟨t, ht, ⟨m, hm⟩, h6, hBi, hA, hAi⟩ := key
    obtain ⟨on, off⟩ := face t m hm (B i) hBi
    have h0 := off 6 h6
    have sign : ∀ n, 0 < ⟪m, p n⟫ := fun n => by
      have h := hs t ht m hm (B n) (by fin_cases n <;> decide)
      rwa [x6, sub_zero, xB] at h
    rw [x6, inner_zero_right] at h0
    rw [xB] at on off h0
    obtain ⟨H, hH⟩ : ∃ H, H = ⟪m, p i⟫ := ⟨_, rfl⟩
    rw [← hH] at on off h0
    have h0' := h0.ne'
    have row : ∀ l, ∑ n, q l n * ⟪m, p n⟫ = (q l i + ⟪m, p j⟫ / H * q l j + ⟪m, p k⟫ / H * q l k) * H := fun l => by
      rw [sum_three _ hij hjk hik, ← hH]; field_simp
    have one : ∀ l, l ≠ i → q l i + ⟪m, p j⟫ / H * q l j + ⟪m, p k⟫ / H * q l k = 1 := fun l hl => by
      have h := on _ (hA l hl)
      rw [val, row] at h
      exact mul_right_cancel₀ h0' (h.trans (one_mul H).symm)
    refine ⟨⟪m, p j⟫ / H, ⟪m, p k⟫ / H, div_pos (sign j) h0, div_pos (sign k) h0, one j hij.symm, one k hik.symm, ?_⟩
    have h := off _ hAi
    rw [val, row] at h
    exact (lt_of_mul_lt_mul_right (h.trans_eq (one_mul H).symm) h0.le).le

end ExchangedAxes

namespace MinimalityExtra

open ExchangedAxes

/-- `RightAngledSolidIsRupertByAnExchangeOfAxes` is true. -/
theorem rightAngledSolidIsRupertByAnExchangeOfAxes : RightAngledSolidIsRupertByAnExchangeOfAxes := by
  intro p q L π i j k hij hjk hik hL hp x hx hf hs ha hb hne hP t t0 t1
  have W := walls_of_faces hx hf hs
  refine isRupert_of_exchange hij hjk hik hL hp W ha hb hne ⟨mul_pos (div_pos (hL _) (hL _)) (W.pos _ _), mul_pos (div_pos (hL _) (hL _)) (W.pos _ _), ?_⟩ t0 t1
  refine hP.imp_right fun ⟨h, h1, h2⟩ => ⟨h, ?_, ?_⟩ <;> linarith

/-- The case of cyclic coordinates, with `Walls` instead of the faces. -/
theorem _root_.ExchangedAxes.isRupert_of_cyclic {p : Fin 3 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {L : Fin 3 → ℝ} (hL : ∀ l, 0 < L l) (hp : ∀ a b, ⟪p a, p b⟫ = if a = b then L a ^ 2 else 0) (W : Walls q)
    (c1 : q 0 1 = q 1 2) (c2 : q 1 2 = q 2 0) (c3 : q 1 0 = q 2 1) (c4 : q 2 1 = q 0 2) (hne : ∃ a b, L a ≠ L b) {t : Fin 3 → ℝ} (t0 : ∀ l, 0 ≤ t l) (t1 : ∑ l, t l ≤ 1) :
    IsRupert ({∑ l, t l • p l, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, q l m • p m) := by
  obtain ⟨k, hk⟩ := Finite.exists_max L
  obtain ⟨j, hj⟩ := Finite.exists_min L
  obtain ⟨a, b, hab⟩ := hne
  have hlt : L j < L k := by
    refine lt_of_not_ge fun h => hab ?_
    linarith [hk a, hk b, hj a, hj b]
  have hjk : j ≠ k := by rintro rfl; exact lt_irrefl _ hlt
  obtain ⟨i, hij, hik⟩ : ∃ i, i ≠ j ∧ i ≠ k := by clear hk hj hlt; revert j k; decide
  have cyc : ∀ a b d : Fin 3, a ≠ b → q (a + d) (b + d) = q a b := by
    intro a b d h
    have c5 := c1.trans c2
    have c6 := c3.trans c4
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | (fin_cases d <;> simp [← c1, ← c5, ← c3, ← c6])
  obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin 3), π = Equiv.addRight (j - i) := ⟨_, rfl⟩
  have e : π i = j ∧ π j = k ∧ π k = i := by
    subst hπ; simp only [Equiv.coe_addRight]; clear hk hj hlt cyc; revert i j k; decide
  obtain ⟨ei, ej, ek⟩ := e
  have qx : q (π j) (π i) = q j i := by rw [hπ]; exact cyc j i _ hij.symm
  have qy : q (π j) (π k) = q j k := by rw [hπ]; exact cyc j k _ hjk
  have a1 : L (π i) / L i ≤ 1 := by rw [ei]; exact (div_le_one (hL i)).2 (hj i)
  have b1 : L (π k) / L k ≤ 1 := by rw [ek]; exact (div_le_one (hL k)).2 (hk i)
  have hne' : L (π i) ≠ L i ∨ L (π k) ≠ L k := by
    rw [ei, ek]
    refine not_and_or.1 fun ⟨h1, h2⟩ => hlt.ne (h1.trans h2)
  have ab : L (π i) / L i < 1 ∨ L (π k) / L k < 1 := by
    refine hne'.imp (fun h => (div_lt_one (hL i)).2 (lt_of_le_of_ne ?_ h)) (fun h => (div_lt_one (hL k)).2 (lt_of_le_of_ne ?_ h))
    · exact (div_le_one (hL i)).1 a1
    · exact (div_le_one (hL k)).1 b1
  refine isRupert_of_exchange (π := π) (i := i) (j := j) (k := k) hij hjk hik hL hp W ((div_le_one (hL i)).1 a1) ((div_le_one (hL k)).1 b1) hne' ?_ t0 t1
  rw [qx, qy]
  have a0 : 0 < L (π i) / L i := div_pos (hL _) (hL _)
  have b0 : 0 < L (π k) / L k := div_pos (hL _) (hL _)
  generalize L (π i) / L i = a at *
  generalize L (π k) / L k = b at *
  have x0 := W.pos j i
  have y0 := W.pos j k
  refine ⟨mul_pos a0 x0, mul_pos b0 y0, ?_⟩
  by_cases hs : 1 < q j i + q j k
  · have x1 := (side W (l := i) hij hjk hik hij hs).1
    have y1 := (side W (l := i) hjk.symm hij.symm hik.symm hij (by linarith)).1
    have key : ∀ x y a b : ℝ, 0 < x → x < 1 → 0 < y → a ≤ 1 → b ≤ 1 → a < 1 ∨ b < 1 → (1 - x) * (b * y) < y * (1 - a * x) := by
      intro x y a b x0 x1 y0 a1 b1 ab
      have h : (1 - x) * b < 1 - a * x := by
        rcases ab with h | h
        · nlinarith [mul_pos (sub_pos.2 h) x0, mul_nonneg (sub_pos.2 x1).le (sub_nonneg.2 b1)]
        · nlinarith [mul_pos (sub_pos.2 x1) (sub_pos.2 h), mul_nonneg x0.le (sub_nonneg.2 a1)]
      nlinarith [mul_lt_mul_of_pos_right h y0]
    exact .inr ⟨hs, key _ _ a b x0 x1 y0 a1 b1 ab, key _ _ b a y0 y1 x0 b1 a1 ab.symm⟩
  · refine .inl (lt_of_lt_of_le ?_ (not_lt.1 hs))
    have h1 := mul_le_mul_of_nonneg_right a1 x0.le
    have h2 := mul_le_mul_of_nonneg_right b1 y0.le
    rcases ab with h | h
    · have := mul_lt_mul_of_pos_right h x0; linarith
    · have := mul_lt_mul_of_pos_right h y0; linarith

/-- `RightAngledSolidWithCyclicCoordinatesIsRupert` is true. -/
theorem rightAngledSolidWithCyclicCoordinatesIsRupert : RightAngledSolidWithCyclicCoordinatesIsRupert := by
  intro p q L hL hp x hx hf hs c1 c2 c3 c4 hne t t0 t1
  exact isRupert_of_cyclic hL hp (walls_of_faces hx hf hs) c1 c2 c3 c4 hne t0 t1

/-- `SeptopertFamilyWithAnyUnequalAxesIsRupert` is true. -/
theorem septopertFamilyWithAnyUnequalAxesIsRupert : SeptopertFamilyWithAnyUnequalAxesIsRupert := by
  intro p z x L hL hp z0 zx x1 s hne t t0 t1
  have x0 : 0 < x := z0.trans zx
  have key : (z - x) * (z + 2 * x - 1) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
  have W : Walls fun a b : Fin 3 => if a = b then z else x := by
    refine ⟨fun l m => by split_ifs <;> assumption, fun i j k hij hjk hik l hl => ?_, fun i j k hij hjk hik _ => ?_⟩
    · have h : x + z + (1 - x - x) / z * x < 1 := by
        have e : x + z + (1 - x - x) / z * x = 1 + (z - x) * (z + 2 * x - 1) / z := by field_simp; ring
        rw [e]; linarith [div_neg_of_neg_of_pos key z0]
      obtain rfl | rfl := other hij hjk hik hl
      · simp only [ite_eq_right hij, ite_eq_right hik, ite_eq_right hij.symm, ite_eq_right hjk, ite_true]; linarith
      · simp only [ite_eq_right hik.symm, ite_eq_right hjk.symm, ite_eq_right hij.symm, ite_eq_right hjk, ite_true]; linarith
    · have xz : 0 < x + z := by linarith
      have un : 0 < (1 - x) / (x + z) := div_pos (by linarith) xz
      have one : x + (1 - x) / (x + z) * z + (1 - x) / (x + z) * x = 1 := by field_simp; ring
      have le : z + (1 - x) / (x + z) * x + (1 - x) / (x + z) * x ≤ 1 := by
        have e : z + (1 - x) / (x + z) * x + (1 - x) / (x + z) * x = 1 + (z - x) * (z + 2 * x - 1) / (x + z) := by field_simp; ring
        rw [e]; linarith [div_neg_of_neg_of_pos key xz]
      refine ⟨_, _, un, un, ?_, ?_, ?_⟩
      · simp only [ite_eq_right hij.symm, ite_eq_right hjk, ite_true]; exact one
      · simp only [ite_eq_right hik.symm, ite_eq_right hjk.symm, ite_true]; linarith
      · simp only [ite_eq_right hij, ite_eq_right hik, ite_true]; exact le
  exact isRupert_of_cyclic hL hp W (by simp) (by simp) (by simp) (by simp) hne t0 t1

end MinimalityExtra

namespace ExchangedAxes.Example

/-- The lengths of the three axes. -/
noncomputable def L : Fin 3 → ℝ := ![1, 2, 3]
/-- The three vertices on the axes. -/
noncomputable def p (l : Fin 3) : ℝ³ := L l • EuclideanSpace.single l 1
/-- Cyclic coordinates: 4/5 and 3/4 off the diagonal, 3/10 on it. -/
noncomputable def q : Fin 3 → Fin 3 → ℝ := ![![3 / 10, 4 / 5, 3 / 4], ![3 / 4, 3 / 10, 4 / 5], ![4 / 5, 3 / 4, 3 / 10]]
/-- The seven points. -/
noncomputable def x : Fin 7 → ℝ³ := ![p 0, p 1, p 2, ∑ m, q 0 m • p m, ∑ m, q 1 m • p m, ∑ m, q 2 m • p m, 0]
/-- The vector with the product `∑ l, n l * y l` with the point with the coordinates `y`. -/
noncomputable def normal (n : Fin 3 → ℝ) : ℝ³ := WithLp.toLp 2 fun l => n l / L l

theorem Lpos (l : Fin 3) : 0 < L l := by fin_cases l <;> norm_num [L]

theorem hp (a b : Fin 3) : ⟪p a, p b⟫ = if a = b then L a ^ 2 else 0 := by
  simp only [p, real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_left, PiLp.single_apply, map_one, one_mul]
  split_ifs with h
  · subst h; ring
  · simp

theorem normal_p (n : Fin 3 → ℝ) (l : Fin 3) : ⟪normal n, p l⟫ = n l := by
  have := (Lpos l).ne'
  simp [normal, p, real_inner_smul_right, EuclideanSpace.inner_single_right]
  field_simp

/-- The coordinates of the seven points. -/
noncomputable def co : Fin 7 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], q 0, q 1, q 2, ![0, 0, 0]]

theorem normal_x (n : Fin 3 → ℝ) (r : Fin 7) : ⟪normal n, x r⟫ = n 0 * co r 0 + n 1 * co r 1 + n 2 * co r 2 := by
  fin_cases r <;> simp [x, co, normal_p, inner_add_right, real_inner_smul_right, Fin.sum_univ_three] <;> ring

theorem faces : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, MinimalityExtra.IsOuterNormal x t m := by
  have check : ∀ (t : Finset (Fin 7)) (n : Fin 3 → ℝ) (H : ℝ), (∀ r ∈ t, n 0 * co r 0 + n 1 * co r 1 + n 2 * co r 2 = H) → (∀ r ∉ t, n 0 * co r 0 + n 1 * co r 1 + n 2 * co r 2 < H) →
      ∃ m, MinimalityExtra.IsOuterNormal x t m := fun t n H on off =>
    ⟨normal n, fun a ha b => by
      simp only [normal_x]
      exact ⟨fun hb => (on b hb).trans (on a ha).symm, fun hb => (off b hb).trans_eq (on a ha).symm⟩⟩
  intro t ht
  simp only [mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine check _ ![-1, 0, 0] 0 ?_ ?_ <;> intro r <;> fin_cases r <;> simp [co, q]
  · refine check _ ![0, -1, 0] 0 ?_ ?_ <;> intro r <;> fin_cases r <;> simp [co, q]
  · refine check _ ![0, 0, -1] 0 ?_ ?_ <;> intro r <;> fin_cases r <;> simp [co, q]
  · refine check _ ![-11 / 6, 1, 1] 1 ?_ ?_ <;> intro r <;> fin_cases r <;> simp [co, q] <;> norm_num
  · refine check _ ![1, -11 / 6, 1] 1 ?_ ?_ <;> intro r <;> fin_cases r <;> simp [co, q] <;> norm_num
  · refine check _ ![1, 1, -11 / 6] 1 ?_ ?_ <;> intro r <;> fin_cases r <;> simp [co, q] <;> norm_num
  · refine check _ ![1, 1 / 6, 1 / 4] 1 ?_ ?_ <;> intro r <;> fin_cases r <;> simp [co, q] <;> norm_num
  · refine check _ ![1 / 4, 1, 1 / 6] 1 ?_ ?_ <;> intro r <;> fin_cases r <;> simp [co, q] <;> norm_num
  · refine check _ ![1 / 6, 1 / 4, 1] 1 ?_ ?_ <;> intro r <;> fin_cases r <;> simp [co, q] <;> norm_num

theorem signs : ∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, MinimalityExtra.IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫ := by
  intro t ht m hm i hi
  have x6 : x 6 = 0 := rfl
  have xA : ∀ l : Fin 3, ⟪m, ∑ n, q l n • p n⟫ = q l 0 * ⟪m, x 0⟫ + q l 1 * ⟪m, x 1⟫ + q l 2 * ⟪m, x 2⟫ := fun l => by
    simp only [Fin.sum_univ_three, inner_add_right, real_inner_smul_right]
    rfl
  have x3 : ⟪m, x 3⟫ = _ := xA 0
  have x4 : ⟪m, x 4⟫ = _ := xA 1
  have x5 : ⟪m, x 5⟫ = _ := xA 2
  simp only [q, Matrix.cons_val] at x3 x4 x5
  rw [x6, sub_zero]
  simp only [mem_insert, mem_singleton] at ht hi
  rcases ht with rfl | rfl | rfl
  · have h4 := (hm 0 (by decide) 4).1 (by decide)
    have h5 := (hm 0 (by decide) 5).1 (by decide)
    have h6 := (hm 0 (by decide) 6).2 (by decide)
    rw [x6, inner_zero_right] at h6
    rcases hi with rfl | rfl | rfl <;> linarith
  · have h3 := (hm 1 (by decide) 3).1 (by decide)
    have h5 := (hm 1 (by decide) 5).1 (by decide)
    have h6 := (hm 1 (by decide) 6).2 (by decide)
    rw [x6, inner_zero_right] at h6
    rcases hi with rfl | rfl | rfl <;> linarith
  · have h3 := (hm 2 (by decide) 3).1 (by decide)
    have h4 := (hm 2 (by decide) 4).1 (by decide)
    have h6 := (hm 2 (by decide) 6).2 (by decide)
    rw [x6, inner_zero_right] at h6
    rcases hi with rfl | rfl | rfl <;> linarith

/-- The hypotheses of the theorems can hold: the lengths are 1, 2, 3, and the two numbers off the diagonal are different. -/
theorem isRupert : IsRupert ({∑ l : Fin 3, (0 : ℝ) • p l, p 0, p 1, p 2} ∪ univ.image fun l => ∑ m, q l m • p m) :=
  MinimalityExtra.rightAngledSolidWithCyclicCoordinatesIsRupert p q L Lpos hp x rfl faces signs
    (by simp [q]) (by simp [q]) (by simp [q]) (by simp [q]) ⟨0, 1, by norm_num [L]⟩ (fun _ => 0) (fun _ => le_rfl) (by simp)

end ExchangedAxes.Example
