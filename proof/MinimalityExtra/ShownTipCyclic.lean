module

public import MinimalityExtra.ExchangedAxes
public import MinimalityExtra.CappedOctahedron.Statements2

/-!
# Three different lengths: a cyclic exchange of the axes with the tip in the outline

The solid has the tip `0`, the vertices `p 0`, `p 1`, `p 2` on three perpendicular axes, at the distances `L 0`, `L 1`, `L 2` from the tip, and three more vertices `∑ m, q l m • p m` with coordinates in a small box. The inner copy is the
solid with the names of the axes permuted cyclically. The outer copy is turned about two axes at once and shows its tip, and the inner copy gets a correction which is linear in the difference of the lengths.

* `gram_eq`: The two screens have the same Gram matrix.
* `rightAngledSolidWithThreeLengthsIsRupert`: The theorem.
* `ShownTipCyclicExample.isRupert`: An example.
-/

@[expose] public section

open scoped RealInnerProductSpace Matrix Topology
open Finset Filter Minimality

namespace ExchangedAxes

/-- The screen of the outer copy: the coordinates of the axes `i` and `k`, each plus `σ` times the coordinate of the axis `j`. -/
noncomputable def shownScreen (L : Fin 3 → ℝ) (i j k : Fin 3) (σ : ℝ) : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![fun m => if m = i then 1 / L i else if m = j then σ else 0, fun m => if m = k then 1 / L k else if m = j then σ else 0]

/-- The screen of the inner copy: the coordinates of the axes `i` and `k`, divided by the lengths, each plus `lam` times their weighted mean. -/
noncomputable def correctedScreen (L : Fin 3 → ℝ) (i k : Fin 3) (lam : ℝ) : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![fun m => if m = i then (1 + lam * (L i ^ 2 / (L i ^ 2 + L k ^ 2))) / L i else if m = k then lam * (L k ^ 2 / (L i ^ 2 + L k ^ 2)) / L k else 0,
    fun m => if m = i then lam * (L i ^ 2 / (L i ^ 2 + L k ^ 2)) / L i else if m = k then (1 + lam * (L k ^ 2 / (L i ^ 2 + L k ^ 2))) / L k else 0]

section

variable {L : Fin 3 → ℝ} {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)

include hij hjk hik

theorem shownScreen_mulVec (σ : ℝ) (w : Fin 3 → ℝ) : shownScreen L i j k σ *ᵥ w = ![w i / L i + σ * w j, w k / L k + σ * w j] := by
  funext n
  fin_cases n <;> simp only [shownScreen, Matrix.mulVec, dotProduct] <;> rw [sum_three _ hij hjk hik] <;> simp [hij, hij.symm, hjk, hjk.symm, hik, hik.symm] <;> ring

theorem correctedScreen_mulVec (lam : ℝ) (w : Fin 3 → ℝ) : correctedScreen L i k lam *ᵥ w =
    ![w i / L i + lam * (L i ^ 2 / (L i ^ 2 + L k ^ 2) * (w i / L i) + L k ^ 2 / (L i ^ 2 + L k ^ 2) * (w k / L k)),
      w k / L k + lam * (L i ^ 2 / (L i ^ 2 + L k ^ 2) * (w i / L i) + L k ^ 2 / (L i ^ 2 + L k ^ 2) * (w k / L k))] := by
  funext n
  fin_cases n <;> simp only [correctedScreen, Matrix.mulVec, dotProduct] <;> rw [sum_three _ hij hjk hik] <;> simp [hij.symm, hjk, hik.symm] <;> ring

theorem gram_eq (Li : 0 < L i) (Lk : 0 < L k) {lam σ : ℝ} (h : σ ^ 2 * (L i ^ 2 + L k ^ 2) = lam * (2 + lam)) :
    shownScreen L i j k σ * (shownScreen L i j k σ)ᵀ = correctedScreen L i k lam * (correctedScreen L i k lam)ᵀ := by
  have N : L i ^ 2 + L k ^ 2 ≠ 0 := by positivity
  have s : σ ^ 2 = lam * (2 + lam) / (L i ^ 2 + L k ^ 2) := (eq_div_iff N).2 h
  have := Li.ne'
  have := Lk.ne'
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [sum_three _ hij hjk hik, sum_three _ hij hjk hik]
  fin_cases a <;> fin_cases b <;> simp [shownScreen, correctedScreen, hij, hij.symm, hjk, hjk.symm, hik, hik.symm]
  all_goals
    rw [← sq σ, s]
    field_simp
    ring

end

/-- A point of the closed quadrant below the two upper sides moves inside by a small translation. -/
theorem eventually_quad {x y X Y : ℝ} (s : 1 < x + y) (X0 : 0 ≤ X) (Y0 : 0 ≤ Y) (h1 : (1 - x) * Y < y * (1 - X)) (h2 : (1 - y) * X < x * (1 - Y)) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ![X, Y] + ![τ, τ] ∈ interior (quad x y) := by
  have c : ∀ a : ℝ, Tendsto (fun τ => a + τ) (𝓝[>] (0 : ℝ)) (𝓝 a) := fun a => by
    have h : Tendsto (fun τ => a + τ) (𝓝 (0 : ℝ)) (𝓝 (a + 0)) := (continuous_const.add continuous_id).tendsto _
    rw [add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have a := Tendsto.eventually_lt (((c Y).const_mul (1 - x))) (((c X).const_sub 1).const_mul y) h1
  have b := Tendsto.eventually_lt (((c X).const_mul (1 - y))) (((c Y).const_sub 1).const_mul x) h2
  filter_upwards [a, b, self_mem_nhdsWithin] with τ a b (t : 0 < τ)
  have E : ![X, Y] + ![τ, τ] = ![X + τ, Y + τ] := by simp
  rw [E]
  exact inner_mem ⟨by linarith, by linarith, .inr ⟨s, a, b⟩⟩

/-- A point of the closed quadrant below the lines `19 U + 6 V = 19` and `6 U + 19 V = 19` moves inside the quadrilateral. -/
theorem upper {X Y : ℝ} (U V : ℝ) (X0 : 19 / 25 ≤ X) (Y0 : 19 / 25 ≤ Y) (U0 : 0 ≤ U) (V0 : 0 ≤ V) (h1 : 19 * U + 6 * V < 19) (h2 : 6 * U + 19 * V < 19) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ![U, V] + ![τ, τ] ∈ interior (quad X Y) := by
  refine eventually_quad (by linarith) U0 V0 ?_ ?_
  · have m1 := mul_le_mul_of_nonneg_right (by linarith : 1 - X ≤ 6 / 25) V0
    have m2 := mul_le_mul_of_nonneg_right Y0 (by linarith : 0 ≤ 1 - U)
    linarith
  · have m1 := mul_le_mul_of_nonneg_right (by linarith : 1 - Y ≤ 6 / 25) U0
    have m2 := mul_le_mul_of_nonneg_right X0 (by linarith : 0 ≤ 1 - V)
    linarith

/-- The vertices on the axes stay below the two sides. -/
theorem onaxis {lam c s : ℝ} (l0 : 0 < lam) (l1 : lam ≤ 67 / 1000) (c0 : 0 < c) (cl : c * (1 + lam) ≤ 1) (s0 : 0 ≤ s) (s1 : s ≤ 564 / 1000) :
    19 * (c + lam * (s * c)) + 6 * (lam * (s * c)) < 19 ∧ 6 * (c + lam * (s * c)) + 19 * (lam * (s * c)) < 19 := by
  have c1 : c ≤ 1 := by nlinarith [mul_pos c0 l0]
  have ls : lam * s ≤ 67 / 1000 * (564 / 1000) := mul_le_mul l1 s1 s0 (by norm_num)
  have m := mul_le_mul_of_nonneg_right ls c0.le
  have m' : lam * s * c ≤ lam * (564 / 1000) * c := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s1 l0.le) c0.le
  have p := mul_pos l0 c0
  exact ⟨by linarith, by linarith⟩

/-- A lower vertex with a coordinate from the diagonal. -/
theorem lower_diag {X Y lam w w' U V : ℝ} (X0 : 19 / 25 ≤ X) (Y0 : 19 / 25 ≤ Y) (l0 : 0 < lam) (l1 : lam ≤ 67 / 1000) (ww : w + w' = 1) (w0 : 0 ≤ w) (w0' : 0 ≤ w')
    (U0 : 0 ≤ U) (V0 : 0 ≤ V) (h : U ≤ 31 / 100 ∧ V ≤ 41 / 50 ∨ U ≤ 41 / 50 ∧ V ≤ 31 / 100) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ![U + lam * (w * U + w' * V), V + lam * (w * U + w' * V)] + ![τ, τ] ∈ interior (quad X Y) := by
  have UV : U ≤ 41 / 50 ∧ V ≤ 41 / 50 := by
    rcases h with h | h <;> exact ⟨by linarith, by linarith⟩
  have mean : w * U + w' * V ≤ 41 / 50 := by
    have h1 := mul_le_mul_of_nonneg_left UV.1 w0
    have h2 := mul_le_mul_of_nonneg_left UV.2 w0'
    have e : w * (41 / 50) + w' * (41 / 50) = 41 / 50 := by rw [← add_mul, ww, one_mul]
    linarith
  have mean0 : 0 ≤ w * U + w' * V := add_nonneg (mul_nonneg w0 U0) (mul_nonneg w0' V0)
  have add := mul_le_mul l1 mean mean0 (by norm_num : (0 : ℝ) ≤ 67 / 1000)
  have add0 := mul_nonneg l0.le mean0
  refine upper _ _ X0 Y0 (by linarith) (by linarith) ?_ ?_ <;> rcases h with h | h <;> linarith [h.1, h.2]

/-- A point below `(m, m)` is below an upper side, if `m` is smaller than both coordinates of the corner. -/
theorem below_side {m x y U V : ℝ} (x1 : x < 1) (y0 : 0 < y) (mx : m < x) (my : m < y) (Um : U ≤ m) (Vm : V ≤ m) : (1 - x) * V < y * (1 - U) := by
  have h1 := mul_le_mul_of_nonneg_left Vm (by linarith : 0 ≤ 1 - x)
  have h2 := mul_le_mul_of_nonneg_left Um y0.le
  have h3 : (1 - x) * m < y * (1 - m) := by
    rcases le_total x y with h | h
    · nlinarith [mul_lt_mul_of_pos_left mx (by linarith : 0 < 1 - x + y), mul_nonneg (sub_nonneg.2 h) (sub_pos.2 x1).le]
    · nlinarith [mul_lt_mul_of_pos_left my (by linarith : 0 < 1 - x + y), mul_nonneg (sub_nonneg.2 h) y0.le]
  linarith

/-- The lower vertex of the side of the axis `j`: both coordinates stay below the bound `m` of the coordinates before the two ratios. -/
theorem lower_corner {X Y lam δ a b w w' s t m : ℝ} (a0 : 0 < a) (b0 : 0 < b) (ad : a ≤ 1 - δ) (bd : b ≤ 1 - δ) (l0 : 0 < lam) (el : lam * (1 - δ) = δ) (ww : w + w' = 1) (w0 : 0 ≤ w) (w0' : 0 ≤ w')
    (s0 : 0 ≤ s) (t0 : 0 ≤ t) (sm : s ≤ m) (tm : t ≤ m) (mX : m < X) (mY : m < Y) (X0 : 19 / 25 ≤ X) (X1 : X ≤ 91 / 100) (Y0 : 19 / 25 ≤ Y) (Y1 : Y ≤ 91 / 100) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ![a * s + lam * (w * (a * s) + w' * (b * t)), b * t + lam * (w * (a * s) + w' * (b * t))] + ![τ, τ] ∈ interior (quad X Y) := by
  have m0 : 0 ≤ m := s0.trans sm
  have U0 : 0 ≤ a * s := mul_nonneg a0.le s0
  have V0 : 0 ≤ b * t := mul_nonneg b0.le t0
  have Um : a * s ≤ (1 - δ) * m := (mul_le_mul_of_nonneg_left sm a0.le).trans (mul_le_mul_of_nonneg_right ad m0)
  have Vm : b * t ≤ (1 - δ) * m := (mul_le_mul_of_nonneg_left tm b0.le).trans (mul_le_mul_of_nonneg_right bd m0)
  obtain ⟨S, hS⟩ : ∃ S, S = w * (a * s) + w' * (b * t) := ⟨_, rfl⟩
  rw [← hS]
  have S0 : 0 ≤ S := hS ▸ add_nonneg (mul_nonneg w0 U0) (mul_nonneg w0' V0)
  have Sm : S ≤ (1 - δ) * m := by
    have h1 := mul_le_mul_of_nonneg_left Um w0
    have h2 := mul_le_mul_of_nonneg_left Vm w0'
    have e : w * ((1 - δ) * m) + w' * ((1 - δ) * m) = (1 - δ) * m := by rw [← add_mul, ww, one_mul]
    linarith
  have lS : lam * S ≤ δ * m := by
    have h := mul_le_mul_of_nonneg_left Sm l0.le
    have e : lam * ((1 - δ) * m) = δ * m := by rw [← mul_assoc, el]
    linarith
  have U1 : a * s + lam * S ≤ m := by linarith
  have V1 : b * t + lam * S ≤ m := by linarith
  have lS0 := mul_nonneg l0.le S0
  exact eventually_quad (by linarith) (by linarith) (by linarith) (below_side (by linarith) (by linarith) mX mY U1 V1)
    (below_side (by linarith) (by linarith) mY mX V1 U1)

/-- The sizes of the correction `lam` and of the advance `g` of the outline. -/
theorem sizes {Li Lj Lk δ lam σ : ℝ} (Lj0 : 0 < Lj) (ji : Lj < Li) (ik : Li < Lk) (near : 22 / 25 * Lk ≤ Lj) (δ0 : 0 < δ) (d1 : δ ≤ 1 - Lj / Li) (d2 : δ ≤ 1 - Li / Lk)
    (hlam : lam * (1 - δ) = δ) (σ0 : 0 ≤ σ) (hσ : σ ^ 2 * (Li ^ 2 + Lk ^ 2) = lam * (2 + lam)) :
    δ < 1 ∧ 0 < lam ∧ lam ≤ 67 / 1000 ∧ 22 / 25 * √δ ≤ σ * Lj ∧ σ * Lj ≤ 27 / 100 := by
  have Li0 : 0 < Li := Lj0.trans ji
  have Lk0 : 0 < Lk := Li0.trans ik
  have a1 : Lj / Li ≤ 1 - δ := by linarith
  have b1 : Li / Lk ≤ 1 - δ := by linarith
  have a0 : 0 < Lj / Li := div_pos Lj0 Li0
  have d3 : δ < 1 := by linarith
  have ab : 22 / 25 ≤ (1 - δ) * (1 - δ) := by
    have e : Lj / Li * (Li / Lk) = Lj / Lk := by field_simp
    have h : 22 / 25 ≤ Lj / Lk := (le_div_iff₀ Lk0).2 near
    exact (e ▸ h).trans (mul_le_mul a1 b1 (div_pos Li0 Lk0).le (by linarith))
  have d4 : δ ≤ 62 / 1000 := by
    by_contra hc
    have := mul_le_mul (by linarith : 1 - δ ≤ 938 / 1000) (by linarith : 1 - δ ≤ 938 / 1000) (by linarith) (by norm_num)
    linarith
  have l0 : 0 < lam := pos_of_mul_pos_left (hlam ▸ δ0) (by linarith)
  have l1 : lam ≤ 67 / 1000 := by nlinarith [mul_le_mul_of_nonneg_left (by linarith : 938 / 1000 ≤ 1 - δ) l0.le]
  have l2 : δ ≤ lam := by nlinarith [mul_pos l0 δ0]
  have N0 : 0 < Li ^ 2 + Lk ^ 2 := by positivity
  have g0 : 0 ≤ σ * Lj := mul_nonneg σ0 Lj0.le
  have gN : (σ * Lj) ^ 2 * (Li ^ 2 + Lk ^ 2) = lam * (2 + lam) * Lj ^ 2 := by linear_combination Lj ^ 2 * hσ
  refine ⟨d3, l0, l1, ?_, ?_⟩
  · have n1 : 22 / 25 * Lk * (22 / 25 * Lk) ≤ Lj * Lj := mul_le_mul near near (by positivity) Lj0.le
    have n2 : Li ^ 2 ≤ Lk ^ 2 := pow_le_pow_left₀ Li0.le ik.le 2
    have h : (22 / 25) ^ 2 * δ * (Li ^ 2 + Lk ^ 2) ≤ (σ * Lj) ^ 2 * (Li ^ 2 + Lk ^ 2) := by
      rw [gN]
      have m1 : (22 / 25) ^ 2 * δ * (Li ^ 2 + Lk ^ 2) ≤ 2 * δ * ((22 / 25) ^ 2 * Lk ^ 2) := by
        nlinarith [mul_le_mul_of_nonneg_left n2 δ0.le]
      have m2 : 2 * δ * ((22 / 25) ^ 2 * Lk ^ 2) ≤ lam * (2 + lam) * Lj ^ 2 :=
        mul_le_mul (by nlinarith [mul_pos l0 l0]) (by linarith) (by positivity) (by positivity)
      exact m1.trans m2
    have := le_of_mul_le_mul_right h N0
    refine (sq_le_sq₀ (by positivity) g0).1 ?_
    rwa [mul_pow, Real.sq_sqrt δ0.le]
  · have n1 : 2 * Lj ^ 2 ≤ Li ^ 2 + Lk ^ 2 := by
      have h1 := pow_le_pow_left₀ Lj0.le ji.le 2
      have h2 := pow_le_pow_left₀ Lj0.le (ji.trans ik).le 2
      linarith
    have h : (σ * Lj) ^ 2 * (Li ^ 2 + Lk ^ 2) ≤ (27 / 100) ^ 2 * (Li ^ 2 + Lk ^ 2) := by
      rw [gN]
      have m1 : lam * (2 + lam) ≤ 139 / 1000 := by
        have := mul_le_mul l1 (by linarith : 2 + lam ≤ 2067 / 1000) (by linarith) (by norm_num)
        linarith
      have m2 := mul_le_mul_of_nonneg_right m1 (sq_nonneg Lj)
      nlinarith [sq_nonneg Lj]
    exact (sq_le_sq₀ g0 (by norm_num)).1 (le_of_mul_le_mul_right h N0)

end ExchangedAxes

namespace MinimalityExtra

open ExchangedAxes

/-- `RightAngledSolidWithThreeLengthsIsRupert` is true. -/
theorem rightAngledSolidWithThreeLengthsIsRupert : RightAngledSolidWithThreeLengthsIsRupert := by
  intro p q L i j k hij hjk hik hL hp off dg ji ik near diff
  obtain ⟨π, pi, pj, pk⟩ : ∃ π : Equiv.Perm (Fin 3), π i = j ∧ π j = k ∧ π k = i := by
    have : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → ∃ π : Equiv.Perm (Fin 3), π i = j ∧ π j = k ∧ π k = i := by decide
    exact this i j k hij hjk hik
  have Li := hL i
  have Lj := hL j
  have Lk := hL k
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
  -- the sizes
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (1 - L j / L i) (1 - L i / L k) := ⟨_, rfl⟩
  rw [← hδ] at diff
  have aj : L j / L i < 1 := (div_lt_one Li).2 ji
  have ai : L i / L k < 1 := (div_lt_one Lk).2 ik
  have δ0 : 0 < δ := hδ ▸ lt_min (by linarith) (by linarith)
  have d1 : δ ≤ 1 - L j / L i := hδ ▸ min_le_left _ _
  have d2 : δ ≤ 1 - L i / L k := hδ ▸ min_le_right _ _
  have d3 : 0 < 1 - δ := by linarith [div_pos Lj Li]
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = δ / (1 - δ) := ⟨_, rfl⟩
  have el : lam * (1 - δ) = δ := by rw [hlam, div_mul_cancel₀ _ d3.ne']
  have l00 : 0 ≤ lam := hlam ▸ (div_pos δ0 d3).le
  have N0 : 0 < L i ^ 2 + L k ^ 2 := by positivity
  obtain ⟨σ, σ0, hσ⟩ : ∃ σ, 0 ≤ σ ∧ σ ^ 2 * (L i ^ 2 + L k ^ 2) = lam * (2 + lam) := by
    refine ⟨√(lam * (2 + lam) / (L i ^ 2 + L k ^ 2)), Real.sqrt_nonneg _, ?_⟩
    rw [Real.sq_sqrt (div_nonneg (mul_nonneg l00 (by linarith)) N0.le), div_mul_cancel₀ _ N0.ne']
  obtain ⟨-, l0, l1, g0, g1⟩ := sizes Lj ji ik near δ0 d1 d2 el σ0 hσ
  obtain ⟨g, hg⟩ : ∃ g, g = σ * L j := ⟨_, rfl⟩
  rw [← hg] at g0 g1
  have g00 : 0 ≤ g := hg ▸ mul_nonneg σ0 Lj.le
  -- the weights and the ratios of the lengths
  obtain ⟨w, hw⟩ : ∃ w, w = L i ^ 2 / (L i ^ 2 + L k ^ 2) := ⟨_, rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w', w' = L k ^ 2 / (L i ^ 2 + L k ^ 2) := ⟨_, rfl⟩
  have ww : w + w' = 1 := by rw [hw, hw', ← add_div, div_self N0.ne']
  have w0 : 0 ≤ w := hw ▸ (div_pos (by positivity) N0).le
  have w0' : 0 ≤ w' := hw' ▸ (div_pos (by positivity) N0).le
  have w1' : w' ≤ 564 / 1000 := by
    rw [hw', div_le_iff₀ N0]
    have n1 : 22 / 25 * L k * (22 / 25 * L k) ≤ L i * L i := mul_le_mul (by linarith) (by linarith) (by positivity) Li.le
    nlinarith [sq_nonneg (L k)]
  have w1 : w ≤ 564 / 1000 := by
    have : w ≤ w' := hw ▸ hw' ▸ div_le_div_of_nonneg_right (pow_le_pow_left₀ Li.le ik.le 2) N0.le
    linarith
  obtain ⟨a, hae⟩ : ∃ a, a = L j / L i := ⟨_, rfl⟩
  obtain ⟨b, hbe⟩ : ∃ b, b = L i / L k := ⟨_, rfl⟩
  have a0 : 0 < a := hae ▸ div_pos Lj Li
  have b0 : 0 < b := hbe ▸ div_pos Li Lk
  have al : a * (1 + lam) ≤ 1 := by
    have h : a ≤ 1 - δ := by linarith
    have := mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ 1 + lam)
    linarith
  have bl : b * (1 + lam) ≤ 1 := by
    have h : b ≤ 1 - δ := by linarith
    have := mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ 1 + lam)
    linarith
  have a1 : a ≤ 1 := by linarith
  have b1 : b ≤ 1 := by linarith
  -- the corner of the outline
  obtain ⟨X, hX⟩ : ∃ X, X = q j i + g * q j j := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = q j k + g * q j j := ⟨_, rfl⟩
  have G0 : 22 / 100 * √δ ≤ g * q j j := by
    have := mul_le_mul g0 (dg j).1 (by norm_num) g00
    linarith
  have G1 : g * q j j ≤ 9 / 100 := by
    have := mul_le_mul g1 (dg j).2 (by linarith [(dg j).1]) (by norm_num)
    linarith
  have G00 : 0 ≤ g * q j j := mul_nonneg g00 (by linarith [(dg j).1])
  have xb := off j i hij.symm
  have yb := off j k hjk
  have X0 : 19 / 25 ≤ X := by linarith [xb.1]
  have X1 : X ≤ 91 / 100 := by linarith [xb.2]
  have Y0 : 19 / 25 ≤ Y := by linarith [yb.1]
  have Y1 : Y ≤ 91 / 100 := by linarith [yb.2]
  -- the two pictures
  let P := shownScreen L i j k σ
  let Q := correctedScreen L i k lam
  let cin : Unit ⊕ Fin 3 ⊕ Fin 3 → Fin 3 → ℝ := fun n m => κ n (π m) * L (π m)
  let cout : Unit ⊕ Fin 3 ⊕ Fin 3 → Fin 3 → ℝ := fun n m => κ n m * L m
  let H : Set (Fin 2 → ℝ) := convexHull ℝ (Set.range fun n => P *ᵥ cout n)
  have hH : Convex ℝ H := convex_convexHull ℝ _
  have out : ∀ n, P *ᵥ cout n = ![κ n i + g * κ n j, κ n k + g * κ n j] := fun n => by
    rw [shownScreen_mulVec hij hjk hik]
    have := Li.ne'
    have := Lk.ne'
    simp only [cout, mul_div_cancel_right₀ _ Li.ne', mul_div_cancel_right₀ _ Lk.ne', hg]
    congr 1
    · ring
    · congr 1; ring
  have mem : ∀ n, ![κ n i + g * κ n j, κ n k + g * κ n j] ∈ H := fun n => out n ▸ subset_convexHull ℝ _ (Set.mem_range_self n)
  have m0 : ![0, 0] ∈ H := by simpa [κ] using mem (.inl ())
  have m1 : ![1, 0] ∈ H := by simpa [κ, hik.symm, hij.symm] using mem (.inr (.inl i))
  have m2 : ![0, 1] ∈ H := by simpa [κ, hik, hjk] using mem (.inr (.inl k))
  have m3 : ![X, Y] ∈ H := by
    rw [hX, hY]
    exact mem (.inr (.inr j))
  have KH : ExchangedAxes.quad X Y ⊆ H := by
    refine convexHull_min ?_ hH
    rintro _ (rfl | rfl | rfl | rfl)
    exacts [m0, m1, m3, m2]
  have inH : ∀ z : Fin 2 → ℝ, (∀ᶠ τ in 𝓝[>] (0 : ℝ), z + ![τ, τ] ∈ interior (ExchangedAxes.quad X Y)) → ∀ᶠ τ in 𝓝[>] (0 : ℝ), z + ![τ, τ] ∈ interior H :=
    fun z h => h.mono fun _ h => interior_mono KH h
  have pic : ∀ n, Q *ᵥ cin n =
      ![cin n i / L i + lam * (w * (cin n i / L i) + w' * (cin n k / L k)), cin n k / L k + lam * (w * (cin n i / L i) + w' * (cin n k / L k))] := fun n => by
    rw [correctedScreen_mulVec hij hjk hik, hw, hw']
  have lw : lam * w ≤ 67 / 1000 * (564 / 1000) := mul_le_mul l1 w1 w0 (by norm_num)
  have lw' : lam * w' ≤ 67 / 1000 * (564 / 1000) := mul_le_mul l1 w1' w0' (by norm_num)
  have lw0 : 0 ≤ lam * w := mul_nonneg l0.le w0
  have lw0' : 0 ≤ lam * w' := mul_nonneg l0.le w0'
  have base : ∀ r, ∀ᶠ τ in 𝓝[>] (0 : ℝ), Q *ᵥ cin (.inr (.inl (π r))) + ![τ, τ] ∈ interior H := by
    intro r
    refine inH _ ?_
    rw [pic]
    have hr : r = i ∨ r = j ∨ r = k := by
      by_cases h : r = j
      exacts [.inr (.inl h), (other hij hjk hik h).imp_right .inr]
    have z : ∀ m, cin (.inr (.inl (π r))) m = if m = r then L (π r) else 0 := fun m => by
      simp only [cin, κ, Sum.elim_inr, Sum.elim_inl, Pi.single_apply, π.injective.eq_iff]
      split_ifs with h
      · rw [h, one_mul]
      · rw [zero_mul]
    simp only [z]
    rcases hr with h | h | h <;> rw [h]
    · simp only [ite_true, ite_eq_right hik.symm, pi, zero_div, mul_zero, add_zero, zero_add, ← hae]
      obtain ⟨h1, h2⟩ := onaxis l0 l1 a0 al w0 w1
      exact upper _ _ X0 Y0 (by linarith [mul_nonneg lw0 a0.le]) (by linarith [mul_nonneg lw0 a0.le]) h1 h2
    · simp only [ite_eq_right hij, ite_eq_right hjk.symm, zero_div, mul_zero, add_zero]
      exact upper 0 0 X0 Y0 le_rfl le_rfl (by norm_num) (by norm_num)
    · simp only [ite_true, ite_eq_right hik, pk, zero_div, mul_zero, zero_add, ← hbe]
      obtain ⟨h1, h2⟩ := onaxis l0 l1 b0 bl w0' w1'
      exact upper _ _ X0 Y0 (by linarith [mul_nonneg lw0' b0.le]) (by linarith [mul_nonneg lw0' b0.le]) (by linarith) (by linarith)
  have origin : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ![τ, τ] ∈ interior H := by
    refine (inH 0 ?_).mono fun τ h => by rwa [zero_add] at h
    have E : (0 : Fin 2 → ℝ) = ![0, 0] := by
      funext n; fin_cases n <;> simp
    rw [E]
    exact upper 0 0 X0 Y0 le_rfl le_rfl (by norm_num) (by norm_num)
  -- the three lower vertices
  have lower : ∀ r, ∀ᶠ τ in 𝓝[>] (0 : ℝ), Q *ᵥ cin (.inr (.inr (π r))) + ![τ, τ] ∈ interior H := by
    intro r
    refine inH _ ?_
    have ci : cin (.inr (.inr (π r))) i / L i = a * q (π r) j := by
      simp only [cin, κ, Sum.elim_inr, pi, hae]; ring
    have ck : cin (.inr (.inr (π r))) k / L k = b * q (π r) i := by
      simp only [cin, κ, Sum.elim_inr, pk, hbe]; ring
    rw [pic, ci, ck]
    by_cases hr : r = j
    · rw [hr, pj]
      have kj := off k j hjk.symm
      have ki := off k i hik.symm
      have h1 := min_le_left (q j i) (q j k)
      have h2 := min_le_right (q j i) (q j k)
      exact lower_corner a0 b0 (by linarith) (by linarith) l0 el ww w0 w0' (by linarith [kj.1]) (by linarith [ki.1]) (le_max_left _ _) (le_max_right _ _)
        (by linarith) (by linarith) X0 X1 Y0 Y1
    · rcases other hij hjk hik hr with h | h <;> rw [h]
      · rw [pi]
        have h1 := dg j
        have h2 := off j i hij.symm
        exact lower_diag X0 Y0 l0 l1 ww w0 w0' (mul_nonneg a0.le (by linarith [h1.1])) (mul_nonneg b0.le (by linarith [h2.1]))
          (.inl ⟨(mul_le_of_le_one_left (by linarith [h1.1]) a1).trans h1.2, (mul_le_of_le_one_left (by linarith [h2.1]) b1).trans h2.2⟩)
      · rw [pk]
        have h1 := off i j hij
        have h2 := dg i
        exact lower_diag X0 Y0 l0 l1 ww w0 w0' (mul_nonneg a0.le (by linarith [h1.1])) (mul_nonneg b0.le (by linarith [h2.1]))
          (.inr ⟨(mul_le_of_le_one_left (by linarith [h1.1]) a1).trans h1.2, (mul_le_of_le_one_left (by linarith [h2.1]) b1).trans h2.2⟩)
  have all : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ![τ, τ] ∈ interior H ∧ (∀ r, Q *ᵥ cin (.inr (.inl (π r))) + ![τ, τ] ∈ interior H) ∧ ∀ r, Q *ᵥ cin (.inr (.inr (π r))) + ![τ, τ] ∈ interior H :=
    origin.and ((eventually_all.2 base).and (eventually_all.2 lower))
  obtain ⟨τ, o, hB, hA⟩ := all.exists
  refine ContactSlide.isRupert_of_frames (v := v) (f := fun m => e (π m)) (g := e) (r := 1) (x₀ := 0) (y₀ := 0) (cin := cin) (cout := cout) (P₁ := P) (P₂ := Q)
    (fun a b => by rw [he]; simp only [π.injective.eq_iff]) he (fun n m => hco n (π m)) hco (gram_eq hij hjk hik Li Lk hσ) ![τ, τ] ?_
  rintro (u | l | l)
  · have E : cin (.inl u) = 0 := by funext m; simp [cin, κ]
    rw [E, Matrix.mulVec_zero, zero_add]
    exact o
  · simpa using hB (π.symm l)
  · simpa using hA (π.symm l)

end MinimalityExtra

namespace ShownTipCyclicExample

/-- The lengths of the three axes, with `t = 1 / 100`. -/
noncomputable def L : Fin 3 → ℝ := ![(9999 / 10000) ^ 2, 9999 / 10000, 1]
/-- The three vertices on the axes. -/
noncomputable def p (l : Fin 3) : ℝ³ := L l • EuclideanSpace.single l 1
/-- The coordinates of the three lower vertices. -/
noncomputable def q : Fin 3 → Fin 3 → ℝ := ![![2 / 7, 11 / 14, 11 / 14], ![11 / 14 + 1 / 1000, 2 / 7, 11 / 14 + 1 / 1000], ![11 / 14 + 1 / 500, 11 / 14 + 1 / 500, 2 / 7]]

theorem Lpos (l : Fin 3) : 0 < L l := by fin_cases l <;> norm_num [L]

theorem hp (a b : Fin 3) : ⟪p a, p b⟫ = if a = b then L a ^ 2 else 0 := by
  simp only [p, real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_left, PiLp.single_apply, map_one, one_mul]
  split_ifs with h
  · subst h; ring
  · simp

/-- The hypotheses of `RightAngledSolidWithThreeLengthsIsRupert` can hold. -/
theorem isRupert : IsRupert ({0, p 0, p 1, p 2} ∪ univ.image fun l => ∑ m, q l m • p m) := by
  have off : ∀ l m, l ≠ m → 19 / 25 ≤ q l m ∧ q l m ≤ 41 / 50 := by
    intro l m h
    fin_cases l <;> fin_cases m <;> first | exact absurd rfl h | norm_num [q]
  have dg : ∀ l, 1 / 4 ≤ q l l ∧ q l l ≤ 31 / 100 := by
    intro l
    fin_cases l <;> norm_num [q]
  refine MinimalityExtra.rightAngledSolidWithThreeLengthsIsRupert p q L 1 0 2 (by decide) (by decide) (by decide) Lpos hp off dg
    (by norm_num [L]) (by norm_num [L]) (by norm_num [L]) ?_
  have h : (1 / 100 : ℝ) ≤ √(min (1 - L 0 / L 1) (1 - L 1 / L 2)) := by
    refine Real.le_sqrt_of_sq_le (le_min ?_ ?_) <;> norm_num [L]
  have e : max (q 2 0) (q 2 1) - min (q 0 1) (q 0 2) = 1 / 500 := by norm_num [q]
  linarith

end ShownTipCyclicExample
