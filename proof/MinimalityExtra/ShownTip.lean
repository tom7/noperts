module

public import MinimalityExtra.ExchangedAxes
public import MinimalityExtra.CappedOctahedron.Statements2

/-!
# A right-angled solid is Rupert by an exchange of the axes in which the outer copy shows its tip

The solid has the tip `0`, the vertices `p 0`, `p 1`, `p 2` on three perpendicular axes, at the distances `L 0`, `L 1`, `L 2` from the tip, and three more vertices `∑ m, q l m • p m`. So the tip is the right-angled point itself. The inner
copy is the solid with the names of the axes permuted by `π`, viewed along the axis `j`. The outer copy is turned from this view about the axis `i`, until its axis `k` is as short in the picture as the inner one. Then the tip is a vertex of the
outline of the outer copy, and the corner of the outline at the vertex on the side of the axis `j` has moved outwards.

* `Inner.eventually`: The quadrilateral conditions are open.
* `isRupert_of_shownTip`: The passage.
* `rightAngledSolidIsRupertByShowingTheTip`: With the faces of the type of the Septopert.
* `rightAngledSolidWithEntriesInBoxRupert`: For coordinates in a small box, a bound on two differences against the two lengths.
* `ShownTipExample.isRupert`: An example, with all faces.
-/

@[expose] public section

open scoped RealInnerProductSpace Matrix Topology
open Finset Filter Minimality

namespace ExchangedAxes

/-- The conditions of `Inner` are open. -/
theorem Inner.eventually {α : Type*} {l : Filter α} {x y₀ X₀ Y₀ : ℝ} {y X Y : α → ℝ} (hy : Tendsto y l (𝓝 y₀)) (hX : Tendsto X l (𝓝 X₀)) (hY : Tendsto Y l (𝓝 Y₀)) (h : Inner x y₀ X₀ Y₀) :
    ∀ᶠ u in l, Inner x (y u) (X u) (Y u) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine (hX.eventually_const_lt h1).and ((hY.eventually_const_lt h2).and ?_)
  rcases h3 with h | ⟨h4, h5, h6⟩
  · exact ((hX.add hY).eventually_lt_const h).mono fun _ => Or.inl
  · have a := (tendsto_const_nhds.add hy : Tendsto (fun u => x + y u) l (𝓝 (x + y₀))).eventually_const_lt h4
    have b := Tendsto.eventually_lt (hY.const_mul (1 - x)) (hy.mul (hX.const_sub 1)) h5
    have c := Tendsto.eventually_lt ((hy.const_sub 1).mul hX) ((hY.const_sub 1).const_mul x) h6
    exact (a.and (b.and c)).mono fun _ h => Or.inr h

/-- **The passage.** The inner copy is the solid with the axes permuted by `π`. The outer copy shows its tip. -/
theorem isRupert_of_shownTip {p : Fin 3 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {L : Fin 3 → ℝ} {π : Equiv.Perm (Fin 3)} {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hL : ∀ l, 0 < L l) (hp : ∀ a b, ⟪p a, p b⟫ = if a = b then L a ^ 2 else 0) (ha : L (π i) ≤ L i) (hb : L (π k) < L k)
    (hrows : ∀ r, r ≠ j → Inner (q (π j) (π i)) (q (π j) (π k)) (q (π r) (π i)) (q (π r) (π k)))
    (hP : Inner (q j i) (q j k + L j / L (π k) * √(1 - (L (π k) / L k) ^ 2) * q j j) (L (π i) / L i * q (π j) (π i)) (q (π j) (π k))) :
    IsRupert ({0, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, q l m • p m) := by
  -- the vertices in the coordinates of the axes
  let κ : Unit ⊕ Fin 3 ⊕ Fin 3 → Fin 3 → ℝ := Sum.elim (fun _ => 0) (Sum.elim (fun l => Pi.single l 1) q)
  let v : Unit ⊕ Fin 3 ⊕ Fin 3 → ℝ³ := fun n => ∑ m, κ n m • p m
  have hv : univ.image v = ({0, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, q l m • p m) := by
    have h1 : ∀ l, v (.inr (.inl l)) = p l := fun l => by simp [v, κ, Pi.single_apply, ite_smul]
    have h0 : v (.inl ()) = 0 := by simp [v, κ]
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
  have Li := hL i
  have Lk := hL k
  obtain ⟨a, hae⟩ : ∃ a, a = L (π i) / L i := ⟨_, rfl⟩
  obtain ⟨b, hbe⟩ : ∃ b, b = L (π k) / L k := ⟨_, rfl⟩
  rw [← hae, ← hbe] at hP
  have a0 : 0 < a := hae ▸ div_pos (hL _) Li
  have b0 : 0 < b := hbe ▸ div_pos (hL _) Lk
  have a1 : a ≤ 1 := hae ▸ (div_le_one Li).2 ha
  have b1 : b < 1 := hbe ▸ (div_lt_one Lk).2 hb
  -- the turn of the outer copy: `u` is the cosine, a little larger than `b`
  let T : ℝ → ℝ := fun u => √(1 - u ^ 2)
  let Y : ℝ → ℝ := fun u => (u * q j k + T u * q j j * (L j / L k)) / u
  have cT : Continuous T := by fun_prop
  have hY : Tendsto Y (𝓝[>] b) (𝓝 (q j k + L j / L (π k) * √(1 - b ^ 2) * q j j)) := by
    have c : ContinuousAt Y b := ContinuousAt.div (by fun_prop) continuousAt_id b0.ne'
    have E : Y b = q j k + L j / L (π k) * √(1 - b ^ 2) * q j j := by
      have e : L (π k) = b * L k := by rw [hbe, div_mul_cancel₀ _ Lk.ne']
      have := b0.ne'
      have := Lk.ne'
      simp only [Y, T]
      rw [e]
      field_simp
    exact E ▸ c.tendsto.mono_left nhdsWithin_le_nhds
  have hbu : Tendsto (fun u => b / u * q (π j) (π k)) (𝓝[>] b) (𝓝 (q (π j) (π k))) := by
    have c : ContinuousAt (fun u => b / u * q (π j) (π k)) b := (continuousAt_const.div continuousAt_id b0.ne').mul continuousAt_const
    have E : b / b * q (π j) (π k) = q (π j) (π k) := by rw [div_self b0.ne', one_mul]
    have t : Tendsto (fun u => b / u * q (π j) (π k)) (𝓝[>] b) (𝓝 (b / b * q (π j) (π k))) := c.tendsto.mono_left nhdsWithin_le_nhds
    rwa [E] at t
  have s1 : ∀ᶠ u in 𝓝[>] b, u < 1 := nhdsWithin_le_nhds (Iio_mem_nhds b1)
  obtain ⟨u, hu, u1, (bu : b < u)⟩ := ((Inner.eventually hY tendsto_const_nhds hbu hP).and (s1.and self_mem_nhdsWithin)).exists
  have u0 : 0 < u := b0.trans bu
  have T2 : u ^ 2 + T u ^ 2 = 1 := by
    simp only [T]
    rw [Real.sq_sqrt (by nlinarith)]
    ring
  have bu0 : 0 < b / u := div_pos b0 u0
  have bu1 : b / u < 1 := (div_lt_one u0).2 bu
  -- the outer shadow, in coordinates in which the second one is divided by `u`
  let P := screen L i j k 1 0 u (T u)
  let cin : Unit ⊕ Fin 3 ⊕ Fin 3 → Fin 3 → ℝ := fun n m => κ n (π m) * L (π m)
  let cout : Unit ⊕ Fin 3 ⊕ Fin 3 → Fin 3 → ℝ := fun n m => κ n m * L m
  let H : Set (Fin 2 → ℝ) := convexHull ℝ (Set.range fun n => P *ᵥ cout n)
  have hH : Convex ℝ H := convex_convexHull ℝ _
  let M : (Fin 2 → ℝ) ≃ₜ (Fin 2 → ℝ) := Homeomorph.piCongrRight fun n => Homeomorph.mulLeft₀ (![1, u] n) (by fin_cases n; exacts [one_ne_zero, u0.ne'])
  let N : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := LinearMap.pi fun n => ![1, u] n • LinearMap.proj n
  have MN : ⇑M = ⇑N := by
    funext z n
    rfl
  have ev : ∀ c d : ℝ, M ![c, d] = ![c, u * d] := fun c d => by
    funext n
    fin_cases n
    exacts [one_mul c, rfl]
  let K : Set (Fin 2 → ℝ) := M ⁻¹' H
  have hK : Convex ℝ K := by
    simp only [K, MN]
    exact hH.linear_preimage N
  have out : ∀ n, P *ᵥ cout n = ![κ n i, u * κ n k + T u * (κ n j * L j / L k)] := fun n => by
    rw [screen_mulVec hij hjk hik]
    have := Li.ne'
    have := Lk.ne'
    congr 1
    · simp only [cout]; field_simp; ring
    · congr 1; simp only [cout]; field_simp
  have mem : ∀ n, ![κ n i, u * κ n k + T u * (κ n j * L j / L k)] ∈ H := fun n => out n ▸ subset_convexHull ℝ _ (Set.mem_range_self n)
  have m0 : ![0, 0] ∈ K := by
    have h : ![0, 0] ∈ H := by simpa [κ] using mem (.inl ())
    simpa only [K, Set.mem_preimage, ev, mul_zero] using h
  have m1 : ![1, 0] ∈ K := by
    have h : ![1, 0] ∈ H := by simpa [κ, hik.symm, hij.symm] using mem (.inr (.inl i))
    simpa only [K, Set.mem_preimage, ev, mul_zero] using h
  have m2 : ![0, 1] ∈ K := by
    have h : ![0, u] ∈ H := by simpa [κ, hik, hjk] using mem (.inr (.inl k))
    simpa only [K, Set.mem_preimage, ev, mul_one] using h
  have m3 : ![q j i, Y u] ∈ K := by
    have h := mem (.inr (.inr j))
    have E : u * κ (.inr (.inr j)) k + T u * (κ (.inr (.inr j)) j * L j / L k) = u * Y u := by
      simp only [κ, Sum.elim_inr, Y, mul_div_assoc]
      rw [mul_div_cancel₀ _ u0.ne']
      ring
    rw [E] at h
    have h' : ![q j i, u * Y u] ∈ H := h
    simpa only [K, Set.mem_preimage, ev] using h'
  have sub : quad (q j i) (Y u) ⊆ K := by
    refine convexHull_min ?_ hK
    rintro _ (rfl | rfl | rfl | rfl)
    exacts [m0, m1, m3, m2]
  -- the three lower vertices of the inner copy
  let low : Fin 3 → ℝ → Fin 2 → ℝ := fun r σ =>
    ![√(1 - σ ^ 2) * (a * q (π r) (π i)) + σ * (q (π r) (π j) * L (π j) / L i), b / u * q (π r) (π k)]
  have low0 : ∀ r, low r 0 ∈ interior K := by
    intro r
    have E : low r 0 = ![a * q (π r) (π i), b / u * q (π r) (π k)] := by simp [low]
    rw [E]
    refine interior_mono sub ?_
    by_cases hr : r = j
    · subst hr; exact inner_mem hu
    · exact scaled a0 a1 bu0 bu1.le (hrows r hr) hu
  -- the turn of the inner copy, which is needed if `a = 1`
  let c : ℝ → ℝ := fun σ => if a = 1 then √(1 - σ ^ 2) else 1
  let s : ℝ → ℝ := fun σ => if a = 1 then σ else 0
  have E0 : ∀ᶠ σ in 𝓝[>] (0 : ℝ), (∀ r, low r σ ∈ interior K) ∧ σ < 1 ∧ σ * (L (π j) / L i) < 1 := by
    refine nhdsWithin_le_nhds (Filter.Eventually.and (eventually_all.2 fun r => ?_) (Filter.Eventually.and (Iio_mem_nhds one_pos) ?_))
    · have : Continuous (low r) := by
        refine continuous_pi fun n => ?_
        fin_cases n <;> simp [low] <;> fun_prop
      exact this.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (low0 r))
    · refine ContinuousAt.eventually_lt (by fun_prop) continuousAt_const ?_
      simp
  obtain ⟨σ, ⟨hlow, σ1, sj⟩, (σ0 : 0 < σ)⟩ := (E0.and self_mem_nhdsWithin).exists
  have cs : c σ ^ 2 + s σ ^ 2 = 1 := by
    simp only [c, s]; split_ifs
    · rw [Real.sq_sqrt (by nlinarith)]; ring
    · norm_num
  have ca : 0 ≤ c σ * a ∧ c σ * a < 1 := by
    simp only [c]; split_ifs with h
    · rw [h, mul_one]
      refine ⟨Real.sqrt_nonneg _, (Real.sqrt_lt' one_pos).2 ?_⟩
      nlinarith [mul_pos σ0 σ0]
    · rw [one_mul]; exact ⟨a0.le, lt_of_le_of_ne a1 h⟩
  have sL : 0 ≤ s σ * L (π j) / L i ∧ s σ * L (π j) / L i < 1 := by
    rw [mul_div_assoc]
    simp only [s]; split_ifs
    · exact ⟨mul_nonneg σ0.le (div_pos (hL _) Li).le, sj⟩
    · simp
  let Q := screen L i j k (c σ) (s σ) 1 0
  let low' : Fin 3 → Fin 2 → ℝ := fun r =>
    ![c σ * (a * q (π r) (π i)) + s σ * (q (π r) (π j) * L (π j) / L i), b / u * q (π r) (π k)]
  have hlow' : ∀ r, low' r ∈ interior K := fun r => by
    by_cases h : a = 1
    · have E : low' r = low r σ := by simp [low', low, c, s, h]
      exact E ▸ hlow r
    · have E : low' r = low r 0 := by simp [low', low, c, s, h]
      exact E ▸ low0 r
  -- the pictures of the inner copy
  have Alow : ∀ r, Q *ᵥ cin (.inr (.inr (π r))) = M (low' r) := fun r => by
    rw [screen_mulVec hij hjk hik, ev]
    have := Li.ne'
    have := Lk.ne'
    have := u0.ne'
    congr 1
    · simp only [cin, κ, Sum.elim_inr, hae]; field_simp
    · congr 1; simp only [cin, κ, Sum.elim_inr, hbe]; field_simp; ring
  have trans : ∀ z : Fin 2 → ℝ, (∀ᶠ τ in 𝓝[>] (0 : ℝ), z + ![τ, τ] ∈ interior K) → ∀ᶠ τ in 𝓝[>] (0 : ℝ), M z + ![τ, u * τ] ∈ interior H := by
    intro z h
    refine h.mono fun τ h => ?_
    have E : M z + ![τ, u * τ] = M (z + ![τ, τ]) := by
      rw [MN, map_add, ← MN, ev]
    rw [E]
    have h' : z + ![τ, τ] ∈ M ⁻¹' interior H := by rw [M.preimage_interior]; exact h
    exact h'
  have base : ∀ r, ∀ᶠ τ in 𝓝[>] (0 : ℝ), Q *ᵥ cin (.inr (.inl (π r))) + ![τ, u * τ] ∈ interior H := by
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
    · have E : ![(c σ * L (π r) + s σ * 0) / L r, (1 * 0 + 0 * 0) / L k] = M ![c σ * a, 0] := by
        rw [ev, hae]; simp [mul_div_assoc]
      simp only [ite_true, ite_eq_right hij.symm, ite_eq_right hik.symm]
      rw [E]
      exact trans _ (eventually_low hK m0 m1 m2 ca.1 le_rfl (by linarith [ca.2]))
    · have E : ![(c σ * 0 + s σ * L (π r)) / L i, (1 * 0 + 0 * L (π r)) / L k] = M ![s σ * L (π r) / L i, 0] := by
        rw [ev]; simp
      simp only [ite_eq_right hij, ite_eq_right hjk.symm, ite_true]
      rw [E]
      exact trans _ (eventually_low hK m0 m1 m2 sL.1 le_rfl (by linarith [sL.2]))
    · have E : ![(c σ * 0 + s σ * 0) / L i, (1 * L (π r) + 0 * 0) / L r] = M ![0, b / u] := by
        have e : u * (b / u) = L (π r) / L r := by rw [mul_div_cancel₀ _ u0.ne', hbe]
        rw [ev, e]; simp
      simp only [ite_true, ite_eq_right hik, ite_eq_right hjk]
      rw [E]
      exact trans _ (eventually_low hK m0 m1 m2 le_rfl bu0.le (by linarith))
  have origin : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ![τ, u * τ] ∈ interior H := by
    have h := trans ![0, 0] (eventually_low hK m0 m1 m2 le_rfl le_rfl (by norm_num : (0 : ℝ) + 0 < 1))
    have E : M ![0, 0] = 0 := by rw [ev]; simp
    simpa only [E, zero_add] using h
  have all : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ![τ, u * τ] ∈ interior H ∧ (∀ r, Q *ᵥ cin (.inr (.inl (π r))) + ![τ, u * τ] ∈ interior H) ∧ ∀ r, Q *ᵥ cin (.inr (.inr (π r))) + ![τ, u * τ] ∈ interior H :=
    origin.and ((eventually_all.2 base).and (eventually_all.2 fun r => (Alow r).symm ▸ trans _ (eventually_inner (hlow' r))))
  obtain ⟨τ, o, hB, hA⟩ := all.exists
  have gram : P * Pᵀ = Q * Qᵀ :=
    (screen_gram (L := L) hij hjk hik (c := 1) (s := 0) (c' := u) (s' := T u) (by norm_num) T2 (zero_mul _)).symm.trans
      (screen_gram (L := L) hij hjk hik cs (by norm_num : (1 : ℝ) ^ 2 + 0 ^ 2 = 1) (mul_zero _))
  refine ContactSlide.isRupert_of_frames (v := v) (f := fun m => e (π m)) (g := e) (r := 1) (x₀ := 0) (y₀ := 0) (cin := cin) (cout := cout) (P₁ := P) (P₂ := Q)
    (fun a b => by rw [he]; simp only [π.injective.eq_iff]) he (fun n m => hco n (π m)) hco gram ![τ, u * τ] ?_
  rintro (w | l | l)
  · have E : cin (.inl w) = 0 := by funext m; simp [cin, κ]
    rw [E, Matrix.mulVec_zero, zero_add]
    exact o
  · simpa using hB (π.symm l)
  · simpa using hA (π.symm l)

end ExchangedAxes

namespace MinimalityExtra

open ExchangedAxes

/-- `RightAngledSolidIsRupertByShowingTheTip` is true. -/
theorem rightAngledSolidIsRupertByShowingTheTip : RightAngledSolidIsRupertByShowingTheTip := by
  intro p q L π i j k hij hjk hik hL hp x hx hf hs ha hb h y X Z eh ey eX eZ hP
  have W := walls_of_faces hx hf hs
  refine isRupert_of_shownTip (π := π) hij hjk hik hL hp ha hb
    (fun r hr => rows W (π.injective.ne hij) (π.injective.ne hjk) (π.injective.ne hik) (π.injective.ne hr)) ?_
  subst eh ey eX eZ
  exact ⟨mul_pos (div_pos (hL _) (hL _)) (W.pos _ _), W.pos _ _, hP⟩

/-- A point with one coordinate at most `0.31` and both at most `0.82` is inside a quadrilateral with a corner in the box. -/
theorem _root_.ExchangedAxes.inner_of_box {x y X Y : ℝ} (hx : 19 / 25 ≤ x ∧ x ≤ 41 / 50) (hy : 19 / 25 ≤ y ∧ y ≤ 41 / 50) (X0 : 0 < X) (Y0 : 0 < Y)
    (h : X ≤ 31 / 100 ∧ Y ≤ 41 / 50 ∨ X ≤ 41 / 50 ∧ Y ≤ 31 / 100) : Inner x y X Y := by
  obtain ⟨x0, x1⟩ := hx
  obtain ⟨y0, y1⟩ := hy
  have h1 : (1 - x) * Y ≤ 6 / 25 * Y := mul_le_mul_of_nonneg_right (by linarith) Y0.le
  have h2 : (1 - y) * X ≤ 6 / 25 * X := mul_le_mul_of_nonneg_right (by linarith) X0.le
  refine ⟨X0, Y0, .inr ⟨by linarith, ?_, ?_⟩⟩
  · rcases h with ⟨hX, hY⟩ | ⟨hX, hY⟩
    · have := mul_le_mul y0 (by linarith : 69 / 100 ≤ 1 - X) (by norm_num) (by linarith)
      linarith
    · have := mul_le_mul y0 (by linarith : 9 / 50 ≤ 1 - X) (by norm_num) (by linarith)
      linarith
  · rcases h with ⟨hX, hY⟩ | ⟨hX, hY⟩
    · have := mul_le_mul x0 (by linarith : 9 / 50 ≤ 1 - Y) (by norm_num) (by linarith)
      linarith
    · have := mul_le_mul x0 (by linarith : 69 / 100 ≤ 1 - Y) (by norm_num) (by linarith)
      linarith

/-- The inequalities for the corner, in the box. -/
theorem _root_.ExchangedAxes.corner_of_box {x y z h U V : ℝ} (hx : 19 / 25 ≤ x ∧ x ≤ 41 / 50) (hy : 19 / 25 ≤ y ∧ y ≤ 41 / 50) (hz : 1 / 4 ≤ z ∧ z ≤ 31 / 100) (h0 : 0 < h) (h1 : h ≤ 1)
    (U0 : 0 < U) (V0 : 0 < V) (V1 : V < 1) (dU : 32 * (U - x) < h) (dV : 32 * (V - y) < h) : Inner x (y + h * z) U V := by
  obtain ⟨x0, x1⟩ := hx
  obtain ⟨y0, y1⟩ := hy
  obtain ⟨z0, z1⟩ := hz
  have hz0 : h * (1 / 4) ≤ h * z := mul_le_mul_of_nonneg_left z0 h0.le
  have hz1 : h * z ≤ h * (31 / 100) := mul_le_mul_of_nonneg_left z1 h0.le
  obtain ⟨Y, hY⟩ : ∃ Y, Y = y + h * z := ⟨_, rfl⟩
  rw [← hY]
  have Y0 : 0 < Y := by linarith
  have Y1 : Y ≤ 113 / 100 := by linarith
  have dU' : U - x ≤ h / 32 := by linarith
  have dV' : V - y ≤ h / 32 := by linarith
  have gain : 9 / 50 * (h * (1 / 4)) ≤ (1 - x) * (h * z) := mul_le_mul (by linarith) hz0 (by positivity) (by linarith)
  refine ⟨U0, V0, .inr ⟨by linarith, ?_, ?_⟩⟩
  · have a := mul_le_mul_of_nonneg_left dU' Y0.le
    have b := mul_le_mul_of_nonneg_left dV' (by linarith : 0 ≤ 1 - x)
    have c : (Y + (1 - x)) * h ≤ 137 / 100 * h := mul_le_mul_of_nonneg_right (by linarith) h0.le
    have e : Y * (1 - U) - (1 - x) * V = (1 - x) * (h * z) - Y * (U - x) - (1 - x) * (V - y) := by rw [hY]; ring
    linarith
  · by_cases hY1 : Y ≤ 1
    · have a := mul_le_mul_of_nonneg_left dU' (by linarith : 0 ≤ 1 - Y)
      have b := mul_le_mul_of_nonneg_left dV' (by linarith : 0 ≤ x)
      have c : (1 - Y + x) * h ≤ 2 * h := mul_le_mul_of_nonneg_right (by linarith) h0.le
      have g : 19 / 25 * (h * (1 / 4)) ≤ x * (h * z) := mul_le_mul x0 hz0 (by positivity) (by linarith)
      have e : x * (1 - V) - (1 - Y) * U = x * (h * z) - (1 - Y) * (U - x) - x * (V - y) := by rw [hY]; ring
      linarith
    · have a : (1 - Y) * U ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) U0.le
      have b : 0 < x * (1 - V) := mul_pos (by linarith) (by linarith)
      linarith

/-- `RightAngledSolidWithEntriesInBoxRupert` is true. -/
theorem rightAngledSolidWithEntriesInBoxRupert : RightAngledSolidWithEntriesInBoxRupert := by
  intro p q L i j k hij hjk hik hL hp off dg lt dU dV
  obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin 3), π = Equiv.swap j k := ⟨_, rfl⟩
  have ei : π i = i := hπ ▸ Equiv.swap_apply_of_ne_of_ne hij hik
  have ej : π j = k := hπ ▸ Equiv.swap_apply_left _ _
  have ek : π k = j := hπ ▸ Equiv.swap_apply_right _ _
  have pos : ∀ l m, 0 < q l m := fun l m => by
    by_cases h : l = m
    · subst h; linarith [(dg l).1]
    · linarith [(off l m h).1]
  refine isRupert_of_shownTip (π := π) hij hjk hik hL hp (ei.symm ▸ le_rfl) (ek.symm ▸ lt) (fun r hr => ?_) ?_
  · have er : π r = i ∨ π r = j := by
      rcases other hij hjk hik hr with rfl | rfl
      exacts [.inl ei, .inr ek]
    rw [ei, ej, ek]
    refine inner_of_box (off k i hik.symm) (off k j hjk.symm) (pos _ _) (pos _ _) ?_
    rcases er with h | h <;> rw [h]
    · exact .inl ⟨(dg i).2, (off i j hij).2⟩
    · exact .inr ⟨(off j i hij.symm).2, (dg j).2⟩
  · rw [ei, ej, ek, div_self (hL i).ne', one_mul, div_self (hL j).ne', one_mul]
    have b0 : 0 < L j / L k := div_pos (hL j) (hL k)
    have b1 : L j / L k < 1 := (div_lt_one (hL k)).2 lt
    have h0 : 0 < √(1 - (L j / L k) ^ 2) := Real.sqrt_pos.2 (by nlinarith)
    have h1 : √(1 - (L j / L k) ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith [sq_nonneg (L j / L k)])
    exact corner_of_box (off j i hij.symm) (off j k hjk) (dg j) h0 h1 (pos _ _) (pos _ _) (by linarith [(off k j hjk.symm).2]) dU dV

end MinimalityExtra

namespace ShownTipExample

/-- The lengths of the three axes. -/
noncomputable def L : Fin 3 → ℝ := ![101 / 100, 99 / 101, 1]
/-- The three vertices on the axes. -/
noncomputable def p (l : Fin 3) : ℝ³ := L l • EuclideanSpace.single l 1
/-- The coordinates of the three lower vertices. -/
noncomputable def q : Fin 3 → Fin 3 → ℝ := ![![283 / 1000, 800 / 1000, 785 / 1000], ![794 / 1000, 294 / 1000, 776 / 1000], ![806 / 1000, 785 / 1000, 260 / 1000]]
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
  · refine check _ ![-585 / 283, 1, 1] 1 ?_ ?_ <;> intro r <;> fin_cases r <;> simp [co, q] <;> norm_num
  · refine check _ ![1, -95 / 49, 1] 1 ?_ ?_ <;> intro r <;> fin_cases r <;> simp [co, q] <;> norm_num
  · refine check _ ![1, 1, -591 / 260] 1 ?_ ?_ <;> intro r <;> fin_cases r <;> simp [co, q] <;> norm_num
  · refine check _ ![1, 12123 / 66590, 52337 / 266360] 1 ?_ ?_ <;> intro r <;> fin_cases r <;> simp [co, q] <;> norm_num
  · refine check _ ![23355 / 111826, 1, 20071 / 111826] 1 ?_ ?_ <;> intro r <;> fin_cases r <;> simp [co, q] <;> norm_num
  · refine check _ ![57995 / 275999, 53659 / 275999, 1] 1 ?_ ?_ <;> intro r <;> fin_cases r <;> simp [co, q] <;> norm_num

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

/-- The hypotheses of `RightAngledSolidIsRupertByShowingTheTip` can hold: with the exchange of the axes `1` and `2`, `h = 20 / 101`. -/
theorem isRupert : IsRupert ({0, p 0, p 1, p 2} ∪ univ.image fun l => ∑ m, q l m • p m) := by
  have e1 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  have e2 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
  have e3 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
  have h : √(1 - (L 1 / L 2) ^ 2) = 20 / 101 := by
    rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num [L]
  refine MinimalityExtra.rightAngledSolidIsRupertByShowingTheTip p q L (Equiv.swap 1 2) 0 1 2 (by decide) (by decide) (by decide) Lpos hp x rfl faces signs
    (by rw [e1]) (by rw [e3]; norm_num [L]) (20 / 101) (q 1 2 + 20 / 101 * q 1 1) (q 2 0) (q 2 1)
    (by rw [e3, h]) (by rw [e3, div_self (Lpos 1).ne', one_mul]) (by rw [e1, e2, div_self (Lpos 0).ne', one_mul]) (by rw [e2, e3]) (.inr ?_)
  norm_num [q]

end ShownTipExample
