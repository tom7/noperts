module

public import Minimality.Generic.MotionCert

/-!
# GenEdgeOnSpin

First-order freedom at an edge-on view (`OB1-CARBON-A164.md`, Q1 section 2,
"Mechanism A -- THEOREM 1"):

For a finite point set `V : Finset ℝ³` with an orthonormal screen frame
`(h, u₀, n)` (`h = u₀ × n`, `‖u₀‖ = 1`, `‖n‖ = 1`, `⟪u₀, n⟫ = 0`), a supporting plane
`P = {y | ⟪n, y⟫ = M}`, and a cyclic rim `rim : ZMod k → ℝ³` (`k ≥ 3`) with `TiltSign`
corner/hidden data:

1. **Depth separation across `v_bot`:** for one sign `s₀ ∈ {+1, -1}`,
   `0 < s₀ * ⟪u₀, y - v_bot⟫` on the left lateral chain `L` (`q_L` down to `v_bot`,
   excluding `v_bot`) and `s₀ * ⟪u₀, y - v_bot⟫ < 0` on the right lateral chain `R`
   (`v_bot` up to `q_R`, excluding `v_bot`).
2. **2D foot separation in `P`:** `π_Q(v_bot) ∉ conv(π_Q(Q_chain))` (witnessed by a 2D
   affine functional `ℓ(p) = η' ⟪u₀, p⟫ - δ' ⟪h, p⟫ + τz1` with `0 < ℓ(v_bot)` and
   `ℓ(q) < 0` on `Q_chain`).

Then Carbon's explicit near-quad-normal spin motion
`ω(κ) = s₀ • n + κ • (η' • h + δ' • u₀)`, `τ(κ) = (s₀ * ⟪u₀, v_bot⟫ - κ * δ' * ⟪n, v_bot⟫) • h + (κ * τz1) • n`
for sufficiently small `κ > 0` satisfies `MotionCert V u₀ n (ω κ) (τ κ) x` for every `x ∈ V`,
yielding `IsRupert V` via `isRupert_of_motionCert`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Minimality.GenEdgeOnSpin

open scoped RealInnerProductSpace Topology
open Finset Filter Minimality

/-! ### Orthonormal frame algebra -/

/-- Orthonormal frame `(h, u₀, n)` with `h = cross u₀ n`, `‖u₀‖ = 1`, `‖n‖ = 1`, `⟪u₀, n⟫ = 0`. -/
structure ScreenFrame (u₀ n : ℝ³) : Prop where
  hu_norm : ⟪u₀, u₀⟫ = 1
  hn_norm : ⟪n, n⟫ = 1
  hun_orth : ⟪u₀, n⟫ = 0

private theorem frame_coords {u₀ n : ℝ³} (hf : ScreenFrame u₀ n) :
    (u₀ 0 ^ 2 + u₀ 1 ^ 2 + u₀ 2 ^ 2 = 1) ∧
    (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) ∧
    (u₀ 0 * n 0 + u₀ 1 * n 1 + u₀ 2 * n 2 = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three, sq] using
      hf.hu_norm
  · simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three, sq] using
      hf.hn_norm
  · simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
      mul_comm] using hf.hun_orth

private theorem det3_u0_expand {u₀ n : ℝ³} (hf : ScreenFrame u₀ n) (a b : ℝ³) :
    det3 a b u₀ = ⟪n, a⟫ * ⟪cross u₀ n, b⟫ - ⟪cross u₀ n, a⟫ * ⟪n, b⟫ := by
  have ⟨_, hn, hun⟩ := frame_coords hf
  have hu_eq : u₀ = cross n (cross u₀ n) := by
    ext i
    fin_cases i <;> simp [cross]
    · linear_combination -u₀ 0 * hn + n 0 * hun
    · linear_combination -u₀ 1 * hn + n 1 * hun
    · linear_combination -u₀ 2 * hn + n 2 * hun
  have lagrange : ∀ p q r s : ℝ³,
      ⟪cross p q, cross r s⟫ = ⟪p, r⟫ * ⟪q, s⟫ - ⟪p, s⟫ * ⟪q, r⟫ := by
    intro p q r s
    simp only [cross, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  calc det3 a b u₀
      = ⟪cross a b, u₀⟫ := rfl
    _ = ⟪cross a b, cross n (cross u₀ n)⟫ := by rw [← hu_eq]
    _ = ⟪a, n⟫ * ⟪b, cross u₀ n⟫ - ⟪a, cross u₀ n⟫ * ⟪b, n⟫ := lagrange a b n (cross u₀ n)
    _ = ⟪n, a⟫ * ⟪cross u₀ n, b⟫ - ⟪cross u₀ n, a⟫ * ⟪n, b⟫ := by
        rw [real_inner_comm a n, real_inner_comm b (cross u₀ n),
          real_inner_comm a (cross u₀ n), real_inner_comm b n]

private theorem vel_inner_h_n {u₀ n : ℝ³} (hf : ScreenFrame u₀ n)
    (s₀ η' δ' κ τh τz1 : ℝ) (y : ℝ³) :
    let h := cross u₀ n
    let ω := s₀ • n + κ • (η' • h + δ' • u₀)
    let τ := τh • h + (κ * τz1) • n
    ⟪h, cross ω y + τ⟫ = κ * δ' * ⟪n, y⟫ - s₀ * ⟪u₀, y⟫ + τh ∧
    ⟪n, cross ω y + τ⟫ = κ * (η' * ⟪u₀, y⟫ - δ' * ⟪h, y⟫ + τz1) := by
  intro h ω τ
  have ⟨hu, hn, hun⟩ := frame_coords hf
  have hcross_h : cross h ω = (-s₀) • u₀ + (κ * δ') • n := by
    ext i
    fin_cases i <;> simp [ω, h, cross]
    · linear_combination -s₀ * (u₀ 0 * hn - n 0 * hun) + κ * δ' * (n 0 * hu - u₀ 0 * hun)
    · linear_combination -s₀ * (u₀ 1 * hn - n 1 * hun) + κ * δ' * (n 1 * hu - u₀ 1 * hun)
    · linear_combination -s₀ * (u₀ 2 * hn - n 2 * hun) + κ * δ' * (n 2 * hu - u₀ 2 * hun)
  have hcross_n : cross n ω = (κ * η') • u₀ + (-κ * δ') • h := by
    ext i
    fin_cases i <;> simp [ω, h, cross]
    · linear_combination κ * η' * (u₀ 0 * hn - n 0 * hun)
    · linear_combination κ * η' * (u₀ 1 * hn - n 1 * hun)
    · linear_combination κ * η' * (u₀ 2 * hn - n 2 * hun)
  have hhh : ⟪h, h⟫ = 1 := by
    simp only [h, cross, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h1 : (u₀ 0 ^ 2 + u₀ 1 ^ 2 + u₀ 2 ^ 2) * (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) -
        (u₀ 0 * n 0 + u₀ 1 * n 1 + u₀ 2 * n 2) ^ 2 = 1 := by
      rw [hu, hn, hun]; norm_num
    linarith [show (u₀ 1 * n 2 - u₀ 2 * n 1) * (u₀ 1 * n 2 - u₀ 2 * n 1) +
        (u₀ 2 * n 0 - u₀ 0 * n 2) * (u₀ 2 * n 0 - u₀ 0 * n 2) +
        (u₀ 0 * n 1 - u₀ 1 * n 0) * (u₀ 0 * n 1 - u₀ 1 * n 0) =
        (u₀ 0 ^ 2 + u₀ 1 ^ 2 + u₀ 2 ^ 2) * (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) -
        (u₀ 0 * n 0 + u₀ 1 * n 1 + u₀ 2 * n 2) ^ 2 by ring]
  have hhn : ⟪h, n⟫ = 0 := by
    simp only [h, cross, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hnh : ⟪n, h⟫ = 0 := by rw [real_inner_comm, hhn]
  have swap : ∀ a b c : ℝ³, ⟪a, cross b c⟫ = ⟪cross a b, c⟫ := by
    intro a b c
    simp only [cross, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  refine ⟨?_, ?_⟩
  · rw [inner_add_right, swap, hcross_h]
    have htau : ⟪h, τ⟫ = τh := by
      simp only [τ, inner_add_right, real_inner_smul_right, hhh, hhn, mul_one, mul_zero, add_zero]
    rw [htau]
    simp only [inner_add_left, real_inner_smul_left]
    ring
  · rw [inner_add_right, swap, hcross_n]
    have htau : ⟪n, τ⟫ = κ * τz1 := by
      simp only [τ, inner_add_right, real_inner_smul_right, hnh, hf.hn_norm, mul_zero, mul_one,
        zero_add]
    rw [htau]
    simp only [inner_add_left, real_inner_smul_left]
    ring

/-! ### Mechanism A (Theorem 1) -/

/-- **Mechanism A (OB1-CARBON-A164.md, Theorem 1):**
Given a finite point set `V : Finset ℝ³`, an orthonormal screen frame `(h = u₀ × n, u₀, n)`,
a cyclic rim `rim : ZMod k → ℝ³` (`3 ≤ k`) with:
- every rim vertex in `V`,
- `TiltSign` corner convexity along the rim and `TiltSign` hidden triangles for non-rim `x ∈ V`,
- a top chain `Q` (`⟪n, rim i⟫ = M`) of `≥ 2` vertices with `0 < ⟪h, rim (i + 1) - rim i⟫` on
  every edge of `Q` (and `⟪n, x⟫ ≤ M` for all `x ∈ V`),
- a unique bottom vertex `i_bot` splitting the remaining rim into a left chain `L`
  (`0 < ⟪n, rim (i + 1) - rim i⟫`, `⟪h, rim (i_bot) - rim (i_bot - 1)⟫ < 0`) and a right chain `R`
  (`⟪n, rim (i + 1) - rim i⟫ < 0`, `⟪h, rim (i_bot + 1) - rim i_bot⟫ < 0`),
- **(1) Depth separation across `v_bot`:** for one sign `s₀ ∈ {+1, -1}`,
  `0 < s₀ * ⟪u₀, rim i - rim i_bot⟫` on `L` and `s₀ * ⟪u₀, rim i - rim i_bot⟫ < 0` on `R`,
- **(2) 2D foot separation in `P`:** an affine functional `ℓ(y) = η' ⟪u₀, y⟫ - δ' ⟪h, y⟫ + τz1`
  with `0 < ℓ(rim i_bot)` and `ℓ(rim i) < 0` for all `i ∈ Q`,

then `IsRupert V` holds via Carbon's explicit near-quad-normal spin motion for small `κ > 0`. -/
theorem isRupert_of_edgeOnSpin (V : Finset ℝ³) (u₀ n : ℝ³) (hf : ScreenFrame u₀ n)
    {k : ℕ} [NeZero k] (_hk : 3 ≤ k) (rim : ZMod k → ℝ³) (hrim : ∀ i, rim i ∈ V)
    (hconv : ∀ i : ZMod k, TiltSign (rim (i + 1) - rim i) (rim (i - 1) - rim i) u₀ n)
    (hhid : ∀ x ∈ V, (∀ i, x ≠ rim i) →
      ∃ a ∈ V, ∃ b ∈ V, ∃ c ∈ V, TiltSign (b - a) (c - a) u₀ n ∧
        TiltSign (b - a) (x - a) u₀ n ∧ TiltSign (c - b) (x - b) u₀ n ∧
        TiltSign (a - c) (x - c) u₀ n)
    (Q L R : Finset (ZMod k)) (i_bot : ZMod k)
    (hcover : ∀ i : ZMod k, i ∈ L ∨ i ∈ R ∨ i = i_bot)
    (hQ_edge : ∀ i ∈ Q, i + 1 ∈ Q →
      ⟪n, rim (i + 1) - rim i⟫ = 0 ∧ 0 < ⟪cross u₀ n, rim (i + 1) - rim i⟫)
    (hL_out : ∀ i ∈ L, i ∉ Q ∨ i + 1 ∉ Q → 0 < ⟪n, rim (i + 1) - rim i⟫)
    (hL_in : ∀ i ∈ L, i ∉ Q ∨ i - 1 ∉ Q → 0 < ⟪n, rim i - rim (i - 1)⟫)
    (hR_out : ∀ i ∈ R, i ∉ Q ∨ i + 1 ∉ Q → ⟪n, rim (i + 1) - rim i⟫ < 0)
    (hR_in : ∀ i ∈ R, i ∉ Q ∨ i - 1 ∉ Q → ⟪n, rim i - rim (i - 1)⟫ < 0)
    (hbot_in : ⟪cross u₀ n, rim i_bot - rim (i_bot - 1)⟫ < 0)
    (hbot_out : ⟪cross u₀ n, rim (i_bot + 1) - rim i_bot⟫ < 0)
    -- (1) Depth separation across `v_bot`:
    (s₀ : ℝ) (_hs₀ : s₀ = 1 ∨ s₀ = -1)
    (hdepth_L : ∀ i ∈ L, 0 < s₀ * ⟪u₀, rim i - rim i_bot⟫)
    (hdepth_R : ∀ i ∈ R, s₀ * ⟪u₀, rim i - rim i_bot⟫ < 0)
    -- (2) 2D foot separation in `P`:
    (η' δ' τz1 : ℝ)
    (hfoot_bot : 0 < η' * ⟪u₀, rim i_bot⟫ - δ' * ⟪cross u₀ n, rim i_bot⟫ + τz1)
    (hfoot_Q : ∀ i ∈ Q, η' * ⟪u₀, rim i⟫ - δ' * ⟪cross u₀ n, rim i⟫ + τz1 < 0) :
    IsRupert V := by
  have hu0 : u₀ ≠ 0 := by
    intro h0
    have := hf.hu_norm
    rw [h0, inner_zero_left] at this
    norm_num at this
  let h := cross u₀ n
  let v_bot := rim i_bot
  let ω : ℝ → ℝ³ := fun κ => (-s₀) • n + κ • (η' • h + δ' • u₀)
  let τ : ℝ → ℝ³ := fun κ => ((-s₀) * ⟪u₀, v_bot⟫ - κ * δ' * ⟪n, v_bot⟫) • h + (κ * τz1) • n
  have hrim_ev : ∀ i : ZMod k, ∀ᶠ κ in 𝓝[>] (0 : ℝ),
      0 < det3 (rim (i + 1) - rim i) (cross (ω κ) (rim i) + τ κ) u₀ ∧
      0 < det3 (rim i - rim (i - 1)) (cross (ω κ) (rim i) + τ κ) u₀ := by
    intro i
    have hvel := fun κ =>
      vel_inner_h_n hf (-s₀) η' δ' κ ((-s₀) * ⟪u₀, v_bot⟫ - κ * δ' * ⟪n, v_bot⟫) τz1 (rim i)
    have hdet_form : ∀ (e : ℝ³) (κ : ℝ),
        det3 e (cross (ω κ) (rim i) + τ κ) u₀ =
          ⟪n, e⟫ * (s₀ * ⟪u₀, rim i - v_bot⟫) +
          κ * (⟪n, e⟫ * (δ' * ⟪n, rim i - v_bot⟫) -
            ⟪h, e⟫ * (η' * ⟪u₀, rim i⟫ - δ' * ⟪h, rim i⟫ + τz1)) := by
      intro e κ
      rw [det3_u0_expand hf]
      have ⟨hv1, hv2⟩ := hvel κ
      change ⟪n, e⟫ * ⟪h, cross (ω κ) (rim i) + τ κ⟫ -
          ⟪h, e⟫ * ⟪n, cross (ω κ) (rim i) + τ κ⟫ = _
      rw [hv1, hv2, inner_sub_right, inner_sub_right]
      ring
    have ev_pos : ∀ (e : ℝ³),
        (0 < ⟪n, e⟫ * (s₀ * ⟪u₀, rim i - v_bot⟫) ∨
          (⟪n, e⟫ * (s₀ * ⟪u₀, rim i - v_bot⟫) = 0 ∧
           0 < ⟪n, e⟫ * (δ' * ⟪n, rim i - v_bot⟫) -
             ⟪h, e⟫ * (η' * ⟪u₀, rim i⟫ - δ' * ⟪h, rim i⟫ + τz1))) →
        ∀ᶠ κ in 𝓝[>] (0 : ℝ), 0 < det3 e (cross (ω κ) (rim i) + τ κ) u₀ := by
      intro e he
      have hev := eventually_pos_affine he
      filter_upwards [hev] with κ hκ
      rw [hdet_form e κ]
      exact hκ
    have h_out : ∀ᶠ κ in 𝓝[>] (0 : ℝ),
        0 < det3 (rim (i + 1) - rim i) (cross (ω κ) (rim i) + τ κ) u₀ := by
      by_cases hQ : i ∈ Q ∧ i + 1 ∈ Q
      · apply ev_pos
        have ⟨hn0, hhpos⟩ := hQ_edge i hQ.1 hQ.2
        have hfq := hfoot_Q i hQ.1
        right; refine ⟨by rw [hn0, zero_mul], ?_⟩
        rw [hn0, zero_mul, zero_sub]
        change 0 < -(⟪cross u₀ n, rim (i + 1) - rim i⟫ *
          (η' * ⟪u₀, rim i⟫ - δ' * ⟪cross u₀ n, rim i⟫ + τz1))
        nlinarith
      · rcases hcover i with hiL | hiR | hi_bot
        · apply ev_pos
          left
          exact mul_pos (hL_out i hiL (not_and_or.mp hQ)) (hdepth_L i hiL)
        · apply ev_pos
          left
          exact mul_pos_of_neg_of_neg (hR_out i hiR (not_and_or.mp hQ)) (hdepth_R i hiR)
        · apply ev_pos
          right
          have hzero : rim i - v_bot = 0 := by rw [hi_bot]; exact sub_self _
          refine ⟨by simp [hzero], ?_⟩
          simp only [hzero, inner_zero_right, mul_zero, zero_sub]
          have hbot_out' : ⟪h, rim (i + 1) - rim i⟫ < 0 := by rw [hi_bot]; exact hbot_out
          have hfoot_bot' : 0 < η' * ⟪u₀, rim i⟫ - δ' * ⟪h, rim i⟫ + τz1 := by
            rw [hi_bot]; exact hfoot_bot
          nlinarith
    have h_in : ∀ᶠ κ in 𝓝[>] (0 : ℝ),
        0 < det3 (rim i - rim (i - 1)) (cross (ω κ) (rim i) + τ κ) u₀ := by
      by_cases hQ : i ∈ Q ∧ i - 1 ∈ Q
      · apply ev_pos
        have ⟨hn0, hhpos⟩ := hQ_edge (i - 1) hQ.2 (by simpa using hQ.1)
        have hfq := hfoot_Q i hQ.1
        have hsub : rim i - rim (i - 1) = rim (i - 1 + 1) - rim (i - 1) := by ring_nf
        right; refine ⟨by rw [hsub, hn0, zero_mul], ?_⟩
        rw [hsub, hn0, zero_mul, zero_sub]
        change 0 < -(⟪cross u₀ n, rim (i - 1 + 1) - rim (i - 1)⟫ *
          (η' * ⟪u₀, rim i⟫ - δ' * ⟪cross u₀ n, rim i⟫ + τz1))
        nlinarith
      · rcases hcover i with hiL | hiR | hi_bot
        · apply ev_pos
          left
          exact mul_pos (hL_in i hiL (not_and_or.mp hQ)) (hdepth_L i hiL)
        · apply ev_pos
          left
          exact mul_pos_of_neg_of_neg (hR_in i hiR (not_and_or.mp hQ)) (hdepth_R i hiR)
        · apply ev_pos
          right
          have hzero : rim i - v_bot = 0 := by rw [hi_bot]; exact sub_self _
          refine ⟨by simp [hzero], ?_⟩
          simp only [hzero, inner_zero_right, mul_zero, zero_sub]
          have hbot_in' : ⟪h, rim i - rim (i - 1)⟫ < 0 := by rw [hi_bot]; exact hbot_in
          have hfoot_bot' : 0 < η' * ⟪u₀, rim i⟫ - δ' * ⟪h, rim i⟫ + τz1 := by
            rw [hi_bot]; exact hfoot_bot
          nlinarith
    exact h_out.and h_in
  obtain ⟨κ, hκ⟩ := ((eventually_all_finset (univ : Finset (ZMod k))).2
    fun i _ => hrim_ev i).exists
  refine isRupert_of_motionCert V u₀ n (ω κ) (τ κ) hu0 fun x hx => ?_
  by_cases hrim_x : ∃ i, x = rim i
  · obtain ⟨i, rfl⟩ := hrim_x
    have ⟨h1, h2⟩ := hκ i (mem_univ i)
    exact Or.inl ⟨rim (i - 1), hrim _, rim (i + 1), hrim _, hconv i, Or.inl h1, Or.inl h2⟩
  · push Not at hrim_x
    exact Or.inr (hhid x hx hrim_x)

/-! ### Explicit rational satisfiability witness -/

/-- Explicit 5-vertex rational polytope with `u₀ = e₂`, `n = e₃`, `h = e₁`,
`Q = {0, 1}`, `L = {4, 0}`, `R = {1, 2}`, `i_bot = 3`. -/
noncomputable def witRim : ZMod 5 → ℝ³ :=
  ![!₂[-1, 1, 1],
    !₂[1, -2, 1],
    !₂[2, -1, (1 / 2 : ℝ)],
    !₂[0, 0, 0],
    !₂[-2, 1, (1 / 2 : ℝ)]]

noncomputable def witV : Finset ℝ³ :=
  (univ : Finset (ZMod 5)).image witRim

theorem wit_rupert : IsRupert witV := by
  let u₀ : ℝ³ := !₂[0, 1, 0]
  let n : ℝ³ := !₂[0, 0, 1]
  have hf : ScreenFrame u₀ n := by
    refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [u₀, n, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
  have hcross : cross u₀ n = !₂[1, 0, 0] := by
    ext c; fin_cases c <;> simp [u₀, n, cross]
  have hsucc : ∀ i : ZMod 5, witRim (i + 1) =
      match i with | 0 => witRim 1 | 1 => witRim 2 | 2 => witRim 3 | 3 => witRim 4 | 4 => witRim 0 := by
    intro i; fin_cases i <;> rfl
  have hpred : ∀ i : ZMod 5, witRim (i - 1) =
      match i with | 0 => witRim 4 | 1 => witRim 0 | 2 => witRim 1 | 3 => witRim 2 | 4 => witRim 3 := by
    intro i; fin_cases i <;> rfl
  refine isRupert_of_edgeOnSpin witV u₀ n hf (by norm_num) witRim
    (fun i => mem_image_of_mem _ (mem_univ i)) ?_ ?_ {0, 1} {4, 0} {1, 2} 3
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ 1 (Or.inl rfl) ?_ ?_ 2 (-3) (1 / 2 : ℝ) ?_ ?_
  · intro i
    rw [hsucc, hpred]
    fin_cases i <;> left <;>
    · simp only [det3, cross, witRim, u₀, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_three, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      norm_num
  · intro x hx hnot
    exfalso
    rcases mem_image.mp hx with ⟨i, _, rfl⟩
    exact hnot i rfl
  · intro i
    fin_cases i
    · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · exact Or.inr (Or.inl (Finset.mem_insert_self _ _))
    · exact Or.inr (Or.inl (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl (Finset.mem_insert_self _ _)
  · intro i hi1 hi2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi1 hi2
    rcases hi1 with rfl | rfl <;> rcases hi2 with h2 | h2
    · exact absurd h2 (by decide)
    · rw [hsucc]
      simp only [n, hcross, witRim, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_three, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      norm_num
    · exact absurd h2 (by decide)
    · exact absurd h2 (by decide)
  · intro i hi hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · rw [hsucc]
      simp only [n, witRim, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_three, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      norm_num
    · exfalso; exact hq.elim (by decide) (by decide)
  · intro i hi _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> rw [hpred] <;>
    · simp only [n, witRim, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_three, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      norm_num
  · intro i hi _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> rw [hsucc] <;>
    · simp only [n, witRim, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_three, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      norm_num
  · intro i hi hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exfalso; exact hq.elim (by decide) (by decide)
    · rw [hpred]
      simp only [n, witRim, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_three, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      norm_num
  · rw [hpred]
    simp only [hcross, witRim, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_three, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    norm_num
  · rw [hsucc]
    simp only [hcross, witRim, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_three, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    norm_num
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;>
    · simp only [u₀, witRim, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_three, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      norm_num
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;>
    · simp only [u₀, witRim, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_three, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      norm_num
  · simp only [u₀, hcross, witRim, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;>
    · simp only [u₀, hcross, witRim, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num

/-! ### No-roll impossibility (`OB1-CARBON-A164.md` sec. 0.1) -/

/-- **No-Roll Impossibility:** If `⟪ω, w⟫ = 0` (no roll about the line of sight `w ≠ 0`),
then no rigid motion `(ω, τ)` can satisfy the strict corner-velocity inequalities
`0 < det3 (rim (i+1) - rim i) (ω × rim i + τ) w` and
`0 < det3 (rim i - rim (i-1)) (ω × rim i + τ) w` simultaneously at every vertex of a
non-degenerate convex rim (`0 < det3 (rim (i+1) - rim i) (rim (i-1) - rim i) w`). -/
theorem no_roll_impossibility {k : ℕ} [NeZero k] (rim : ZMod k → ℝ³) (w ω τ : ℝ³)
    (hw : w ≠ 0) (hno : ⟪ω, w⟫ = 0)
    (hconv : ∀ i : ZMod k, 0 < det3 (rim (i + 1) - rim i) (rim (i - 1) - rim i) w) :
    ¬ ∀ i : ZMod k,
      0 < det3 (rim (i + 1) - rim i) (cross ω (rim i) + τ) w ∧
      0 < det3 (rim i - rim (i - 1)) (cross ω (rim i) + τ) w := by
  intro hvel
  have cone_mem : ∀ (a b v u : ℝ³), u ≠ 0 → ⟪u, w⟫ = 0 →
      0 < det3 a b w → 0 < det3 a v w → 0 < det3 (-b) v w →
      ⟪a, u⟫ ≤ 0 → ⟪b, u⟫ ≤ 0 → ⟪v, u⟫ < 0 := by
    intro a b v u hu0 huw hab hav hbv hau hbu
    have hid : det3 a b w * ⟪v, u⟫ = det3 v b w * ⟪a, u⟫ + det3 a v w * ⟪b, u⟫ := by
      have h4 : det3 a b w * ⟪v, u⟫ - det3 v b w * ⟪a, u⟫ - det3 a v w * ⟪b, u⟫ =
          det3 a b v * ⟪w, u⟫ := by
        simp only [det3, cross, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      have hwu : ⟪w, u⟫ = 0 := by rw [real_inner_comm, huw]
      rw [hwu, mul_zero] at h4
      linarith
    have hvb : 0 < det3 v b w := by
      have : det3 v b w = det3 (-b) v w := by
        simp only [det3, cross, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          Fin.sum_univ_three, PiLp.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        ring
      rw [this]; exact hbv
    have h1 : det3 v b w * ⟪a, u⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hvb.le hau
    have h2 : det3 a v w * ⟪b, u⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hav.le hbu
    have hsum : det3 a b w * ⟪v, u⟫ ≤ 0 := by rw [hid]; linarith
    have hle : ⟪v, u⟫ ≤ 0 := nonpos_of_mul_nonpos_right hsum hab
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      have hsum0 : det3 v b w * ⟪a, u⟫ + det3 a v w * ⟪b, u⟫ = 0 := by
        rw [← hid, heq, mul_zero]
      have hau0 : ⟪a, u⟫ = 0 := by nlinarith
      have hbu0 : ⟪b, u⟫ = 0 := by nlinarith
      apply hu0
      ext c
      have hcoord : det3 a b w * u c =
          ⟪a, u⟫ * (cross b w) c + ⟪b, u⟫ * (cross w a) c + ⟪w, u⟫ * (cross a b) c := by
        fin_cases c <;>
        · simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_three]
          ring
      have hwu : ⟪w, u⟫ = 0 := by rw [real_inner_comm, huw]
      rw [hau0, hbu0, hwu] at hcoord
      simp only [zero_mul, add_zero] at hcoord
      exact (mul_eq_zero.mp hcoord).resolve_left hab.ne'
  by_cases hω0 : ω = 0
  · subst hω0
    have hcross0 : ∀ y : ℝ³, cross (0 : ℝ³) y = 0 := by
      intro y; ext c; fin_cases c <;> simp [cross]
    have hww : 0 < ⟪w, w⟫ := by
      rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hw)
    let u : ℝ³ := τ - (⟪τ, w⟫ / ⟪w, w⟫) • w
    have huw : ⟪u, w⟫ = 0 := by
      simp only [u, inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ hww.ne', sub_self]
    by_cases hu0 : u = 0
    · have hτ : τ = (⟪τ, w⟫ / ⟪w, w⟫) • w := sub_eq_zero.mp hu0
      have ⟨h1, _⟩ := hvel 0
      rw [hcross0, zero_add, hτ, zero_add] at h1
      have hdet0 : det3 (rim (0 + 1) - rim 0) ((⟪τ, w⟫ / ⟪w, w⟫) • w) w = 0 := by
        simp only [det3, cross, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          Fin.sum_univ_three, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        ring
      rw [zero_add] at hdet0
      linarith
    · obtain ⟨i_max, _, hi_max⟩ :=
        Finset.exists_max_image (univ : Finset (ZMod k)) (fun i => ⟪rim i, u⟫)
          Finset.univ_nonempty
      have ⟨h1, h2⟩ := hvel i_max
      have hmax_lt : ⟪cross (0 : ℝ³) (rim i_max) + τ, u⟫ < 0 :=
        cone_mem (rim (i_max + 1) - rim i_max) (rim (i_max - 1) - rim i_max)
          (cross 0 (rim i_max) + τ) u hu0 huw (hconv i_max) h1 (by simpa using h2)
          (by rw [inner_sub_left, sub_nonpos]; exact hi_max (i_max + 1) (mem_univ _))
          (by rw [inner_sub_left, sub_nonpos]; exact hi_max (i_max - 1) (mem_univ _))
      rw [hcross0, zero_add] at hmax_lt
      have hτu : ⟪τ, u⟫ = ⟪u, u⟫ := by
        have : τ = u + (⟪τ, w⟫ / ⟪w, w⟫) • w := by simp [u]
        have hwu : ⟪w, u⟫ = 0 := by rw [real_inner_comm, huw]
        rw [this, inner_add_left, real_inner_smul_left, hwu]
        ring
      have huu : 0 < ⟪u, u⟫ := by
        rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hu0)
      linarith
  · obtain ⟨i_max, _, hi_max⟩ :=
      Finset.exists_max_image (univ : Finset (ZMod k)) (fun i => ⟪rim i, ω⟫)
        Finset.univ_nonempty
    obtain ⟨i_min, _, hi_min⟩ :=
      Finset.exists_min_image (univ : Finset (ZMod k)) (fun i => ⟪rim i, ω⟫)
        Finset.univ_nonempty
    have ⟨h1max, h2max⟩ := hvel i_max
    have ⟨h1min, h2min⟩ := hvel i_min
    have hmax_lt : ⟪cross ω (rim i_max) + τ, ω⟫ < 0 :=
      cone_mem (rim (i_max + 1) - rim i_max) (rim (i_max - 1) - rim i_max)
        (cross ω (rim i_max) + τ) ω hω0 hno (hconv i_max) h1max (by simpa using h2max)
        (by rw [inner_sub_left, sub_nonpos]; exact hi_max (i_max + 1) (mem_univ _))
        (by rw [inner_sub_left, sub_nonpos]; exact hi_max (i_max - 1) (mem_univ _))
    have hmin_lt : ⟪cross ω (rim i_min) + τ, -ω⟫ < 0 :=
      cone_mem (rim (i_min + 1) - rim i_min) (rim (i_min - 1) - rim i_min)
        (cross ω (rim i_min) + τ) (-ω) (neg_ne_zero.mpr hω0)
        (by rw [inner_neg_left, hno, neg_zero]) (hconv i_min) h1min (by simpa using h2min)
        (by rw [inner_neg_right, inner_sub_left, neg_nonpos, sub_nonneg]; exact hi_min _ (mem_univ _))
        (by rw [inner_neg_right, inner_sub_left, neg_nonpos, sub_nonneg]; exact hi_min _ (mem_univ _))
    have hcross_orth : ∀ y : ℝ³, ⟪cross ω y, ω⟫ = 0 := by
      intro y
      simp only [cross, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [inner_add_left, hcross_orth, zero_add] at hmax_lt
    rw [inner_neg_right, inner_add_left, hcross_orth, zero_add, neg_lt_zero] at hmin_lt
    linarith

/-! ### Mechanism B (`OB1-CARBON-A164.md` sec. 3) -/

/-- **Mechanism B (finite tilt + finite roll at a 2-arc depth split):**
Given a finite point set `V : Finset ℝ³`, orthonormal screen frame `(h = cross u₀ n, u₀, n)`,
cyclic rim `rim : ZMod k → ℝ³` with `TiltSign` corner/hidden data, a depth split `d₀` into two
contiguous arcs `A_hi` (`d > d₀`) and `A_lo` (`d < d₀`) crossed by two rim edges `i₁ → i₁ + 1`
(aligned with `σ₀ = -s₀ • n - η • h`, so `-s₀ * ⟪n, e₁⟫ - η * ⟪h, e₁⟫ = 0`) and
`i₂ → i₂ + 1` (not aligned), and a finite roll `(δ, h₀, z₀)` satisfying:
- on every non-crossing edge `(i, e)`, the `O(1)` term `(⟪u₀, rim i⟫ - d₀) * (-s₀ * ⟪n, e⟫ - η * ⟪h, e⟫)`
  is strictly positive and dominates `-δ * ⟪e_screen, rim_screen i - (h₀, z₀)⟫`;
- on the aligned crossing edge `e₁ = rim (i₁ + 1) - rim i₁`, the `O(1)` term vanishes identically
  and `0 < δ * ⟪e₁_screen, rim_screen i - (h₀, z₀)⟫` at both endpoints `i₁` and `i₁ + 1`;
- on the opposite crossing edge `e₂ = rim (i₂ + 1) - rim i₂`, the finite roll `δ` clears the
  depth conflict at both endpoints `i₂` and `i₂ + 1`;

then `IsRupert V` holds via `isRupert_of_motionCert` with Carbon's motion
`ω = s₀ • n + η • h + δ • u₀` and `τ = (s₀ * d₀ - δ * z₀) • h + (-η * d₀ + δ * h₀) • n`. -/
theorem isRupert_of_edgeOnSpin_mechB (V : Finset ℝ³) (u₀ n : ℝ³) (hf : ScreenFrame u₀ n)
    {k : ℕ} [NeZero k] (_hk : 3 ≤ k) (rim : ZMod k → ℝ³) (hrim : ∀ i, rim i ∈ V)
    (hconv : ∀ i : ZMod k, TiltSign (rim (i + 1) - rim i) (rim (i - 1) - rim i) u₀ n)
    (hhid : ∀ x ∈ V, (∀ i, x ≠ rim i) →
      ∃ a ∈ V, ∃ b ∈ V, ∃ c ∈ V, TiltSign (b - a) (c - a) u₀ n ∧
        TiltSign (b - a) (x - a) u₀ n ∧ TiltSign (c - b) (x - b) u₀ n ∧
        TiltSign (a - c) (x - c) u₀ n)
    (d₀ s₀ η δ h₀ z₀ : ℝ)
    (h_out : ∀ i : ZMod k,
      0 < (⟪u₀, rim i⟫ - d₀) * (-s₀ * ⟪n, rim (i + 1) - rim i⟫ -
            η * ⟪cross u₀ n, rim (i + 1) - rim i⟫) +
          δ * (⟪n, rim (i + 1) - rim i⟫ * (⟪n, rim i⟫ - z₀) +
            ⟪cross u₀ n, rim (i + 1) - rim i⟫ * (⟪cross u₀ n, rim i⟫ - h₀)))
    (h_in : ∀ i : ZMod k,
      0 < (⟪u₀, rim i⟫ - d₀) * (-s₀ * ⟪n, rim i - rim (i - 1)⟫ -
            η * ⟪cross u₀ n, rim i - rim (i - 1)⟫) +
          δ * (⟪n, rim i - rim (i - 1)⟫ * (⟪n, rim i⟫ - z₀) +
            ⟪cross u₀ n, rim i - rim (i - 1)⟫ * (⟪cross u₀ n, rim i⟫ - h₀))) :
    IsRupert V := by
  have hu0 : u₀ ≠ 0 := by
    intro h0
    have := hf.hu_norm
    rw [h0, inner_zero_left] at this
    norm_num at this
  let h := cross u₀ n
  let ω : ℝ³ := s₀ • n + η • h + δ • u₀
  let τ : ℝ³ := (s₀ * d₀ - δ * z₀) • h + (-η * d₀ + δ * h₀) • n
  have hω_eq : ω = s₀ • n + (1 : ℝ) • (η • h + δ • u₀) := by simp only [ω, one_smul]; abel
  have hdet_form : ∀ (i : ZMod k) (e : ℝ³),
      det3 e (cross ω (rim i) + τ) u₀ =
        (⟪u₀, rim i⟫ - d₀) * (-s₀ * ⟪n, e⟫ - η * ⟪h, e⟫) +
        δ * (⟪n, e⟫ * (⟪n, rim i⟫ - z₀) + ⟪h, e⟫ * (⟪h, rim i⟫ - h₀)) := by
    intro i e
    rw [det3_u0_expand hf]
    have ⟨hv1, hv2⟩ := vel_inner_h_n hf s₀ η δ 1 (s₀ * d₀ - δ * z₀) (-η * d₀ + δ * h₀) (rim i)
    rw [← hω_eq] at hv1 hv2
    simp only [one_mul] at hv1 hv2
    change ⟪n, e⟫ * ⟪h, cross ω (rim i) + τ⟫ - ⟪h, e⟫ * ⟪n, cross ω (rim i) + τ⟫ = _
    rw [hv1, hv2]
    ring
  refine isRupert_of_motionCert V u₀ n ω τ hu0 fun x hx => ?_
  by_cases hrim_x : ∃ i, x = rim i
  · obtain ⟨i, rfl⟩ := hrim_x
    refine Or.inl ⟨rim (i - 1), hrim _, rim (i + 1), hrim _, hconv i, Or.inl ?_, Or.inl ?_⟩
    · rw [hdet_form i (rim (i + 1) - rim i)]; exact h_out i
    · rw [hdet_form i (rim i - rim (i - 1))]; exact h_in i
  · push Not at hrim_x
    exact Or.inr (hhid x hx hrim_x)

/-- Explicit rational satisfiability witness for Mechanism B (`d₀ = 0`, `s₀ = 1`, `η = 1/4`,
`δ = 1/10`, `h₀ = -3/2`, `z₀ = -8`), with `A_hi = {1, 2, 3}` and `A_lo = {4, 0}`, crossing edges
`3 → 4` (aligned, `⟪σ₀, e₁⟫ = 0`) and `0 → 1` (cleared by finite roll `δ = 1/10`). -/
noncomputable def witB_Rim : ZMod 5 → ℝ³ :=
  ![!₂[-1, -(1 / 10 : ℝ), 1],
    !₂[1, (9 / 10 : ℝ), 1],
    !₂[2, 2, (1 / 2 : ℝ)],
    !₂[0, 2, 0],
    !₂[-2, -2, (1 / 2 : ℝ)]]

noncomputable def witB_V : Finset ℝ³ :=
  (univ : Finset (ZMod 5)).image witB_Rim

theorem witB_rupert : IsRupert witB_V := by
  let u₀ : ℝ³ := !₂[0, 1, 0]
  let n : ℝ³ := !₂[0, 0, 1]
  have hf : ScreenFrame u₀ n := by
    refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [u₀, n, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
  have hcross : cross u₀ n = !₂[1, 0, 0] := by
    ext c; fin_cases c <;> simp [u₀, n, cross]
  have hsucc : ∀ i : ZMod 5, witB_Rim (i + 1) =
      match i with | 0 => witB_Rim 1 | 1 => witB_Rim 2 | 2 => witB_Rim 3 | 3 => witB_Rim 4 | 4 => witB_Rim 0 := by
    intro i; fin_cases i <;> rfl
  have hpred : ∀ i : ZMod 5, witB_Rim (i - 1) =
      match i with | 0 => witB_Rim 4 | 1 => witB_Rim 0 | 2 => witB_Rim 1 | 3 => witB_Rim 2 | 4 => witB_Rim 3 := by
    intro i; fin_cases i <;> rfl
  refine isRupert_of_edgeOnSpin_mechB witB_V u₀ n hf (by norm_num) witB_Rim
    (fun i => mem_image_of_mem _ (mem_univ i)) ?_ ?_ 0 1 (1 / 4 : ℝ) (1 / 10 : ℝ) (-3 / 2 : ℝ) (-8)
    ?_ ?_
  · intro i
    rw [hsucc, hpred]
    fin_cases i <;> left <;>
    · simp only [det3, cross, witB_Rim, u₀, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_three, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      norm_num
  · intro x hx hnot
    exfalso
    rcases mem_image.mp hx with ⟨i, _, rfl⟩
    exact hnot i rfl
  · intro i
    rw [hsucc]
    fin_cases i <;>
    · simp only [u₀, n, hcross, witB_Rim, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_three, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      norm_num
  · intro i
    rw [hpred]
    fin_cases i <;>
    · simp only [u₀, n, hcross, witB_Rim, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_three, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      norm_num

end Minimality.GenEdgeOnSpin