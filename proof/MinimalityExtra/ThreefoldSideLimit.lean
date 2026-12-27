module

public import MinimalityExtra.SideRow
import MinimalityExtra.PassageSymmetry
import Mathlib.Tactic

/-!
# The vertices at the sides, for any angle at the apex

`SideRow` treats limits `cap x₀ z₀ q` with right angles at the apex. Here the unit vectors `q 0`, `q 1`, `q 2` have any products `g₀` with `-1/2 < g₀ < 1`. The inequality
behind it (`middle_inward`) holds for all these angles, and the levels of `q 0`, `q 1`, `q 2` in the direction `sideNormal q 1` are `1 - g₀`, `-2 (1 - g₀)`, `1 - g₀`.

* `middle_row_of_sym`: the vertex at a side does not move outward in the limit motion.
* `RigidWithSides.no_limit_of_sym`: the first-order test with the three rows of the sides excludes limits of passages.
-/

@[expose] public section

open Filter Topology
open scoped RealInnerProductSpace Matrix

namespace ThreefoldNear

open Robust ArcCap

local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-- **The row of the vertex at a side.** Solids `cap x z p` with `x - z ≥ 1 / 2` have passages, and tend to `cap x₀ z₀ q`; both rotations tend to `R`,
and the view is orthogonal to `sideNormal q 1`, but not parallel to the side `q 0 q 2`. Then the vertex at this side does not move outward in
the limit motion. -/
theorem middle_row_of_sym {x₀ z₀ g₀ : ℝ} (hg : -(1 / 2) < g₀) (hg1 : g₀ < 1) (hx1 : x₀ < 1) (hz : 0 < z₀) (hxz₀ : 1 / 2 ≤ x₀ - z₀) {q : Fin 3 → ℝ³} (hq : Sym g₀ q)
    {x z g : ℕ → ℝ} {p : ℕ → Fin 3 → ℝ³} (lx : Tendsto x atTop (𝓝 x₀)) (lz : Tendsto z atTop (𝓝 z₀)) (lg : Tendsto g atTop (𝓝 g₀))
    (lp : ∀ i, Tendsto (fun k => p k i) atTop (𝓝 (q i))) (hp : ∀ k, Sym (g k) (p k)) (hxz : ∀ k, 1 / 2 ≤ x k - z k)
    {R B : M₃} (hR : R ∈ SO3) {τ : ℝ²} {Ri Ro : ℕ → M₃} {o : ℕ → ℝ²} {c : ℕ → ℝ} (hRi : ∀ k, Ri k ∈ SO3) (hRo : ∀ k, Ro k ∈ SO3)
    (lRi : Tendsto Ri atTop (𝓝 R)) (lR : Tendsto Ro atTop (𝓝 R)) (hc : ∀ k, 0 < c k)
    (lB : Tendsto (fun k => c k • (Ri k - Ro k)) atTop (𝓝 B)) (lτ : Tendsto (fun k => c k • o k) atTop (𝓝 τ))
    (hP : ∀ k, Pass (cap (x k) (z k) (p k)) (Ri k) (o k) (Ro k))
    (hn : ⟪sideNormal q 1, view R⟫ = 0) (hf : sh R (q 0 - q 2) ≠ 0) :
    ⟪sh R (sideNormal q 1), τ + sh B (sideVertex x₀ z₀ q 1)⟫ ≤ 0 := by
  have Eq := hq.edges
  have r0 : 0 < 1 - g₀ := by linarith
  have lsh : ∀ {Q : ℕ → M₃}, Tendsto Q atTop (𝓝 R) → ∀ i, Tendsto (fun k => sh (Q k) (p k i)) atTop (𝓝 (sh R (q i))) :=
    fun hQ i => tendsto_sh hQ (lp i)
  have hnv : sideNormal q 1 = q 0 + q 2 - (2 : ℝ) • q 1 := by
    rw [sideNormal, Fin.sum_univ_three]; module
  have h10 : ⟪q 1, q 0⟫ = g₀ := by rw [real_inner_comm]; exact Eq.h01
  have h20 : ⟪q 2, q 0⟫ = g₀ := by rw [real_inner_comm]; exact Eq.h02
  have h21 : ⟪q 2, q 1⟫ = g₀ := by rw [real_inner_comm]; exact Eq.h12
  have n0 : ⟪sideNormal q 1, q 0⟫ = 1 - g₀ := by
    rw [hnv, inner_sub_left, inner_add_left, real_inner_smul_left, Eq.h0, h20, h10]; ring
  have n1 : ⟪sideNormal q 1, q 1⟫ = -2 * (1 - g₀) := by
    rw [hnv, inner_sub_left, inner_add_left, real_inner_smul_left, Eq.h1, h21, Eq.h01]; ring
  have n2 : ⟪sideNormal q 1, q 2⟫ = 1 - g₀ := by
    rw [hnv, inner_sub_left, inner_add_left, real_inner_smul_left, Eq.h2, Eq.h02, Eq.h12]; ring
  -- the screen directions
  let N : ℕ → ℝ² := fun k => sh (Ro k) (p k 0) + sh (Ro k) (p k 2) - (2 : ℝ) • sh (Ro k) (p k 1)
  let F : ℕ → ℝ² := fun k => sh (Ro k) (p k 0) - sh (Ro k) (p k 2)
  let m : ℕ → ℝ² := fun k => N k - (⟪N k, F k⟫ / ⟪F k, F k⟫) • F k
  have lN : Tendsto N atTop (𝓝 (sh R (sideNormal q 1))) := by
    have h := ((lsh lR 0).add (lsh lR 2)).sub ((lsh lR 1).const_smul (2 : ℝ))
    rwa [← sh_smul_right, ← ArcCap.sh_add_right, ← sh_sub_right, ← hnv] at h
  have lF : Tendsto F atTop (𝓝 (sh R (q 0 - q 2))) := by
    rw [sh_sub_right]; exact (lsh lR 0).sub (lsh lR 2)
  have hFF : ⟪sh R (q 0 - q 2), sh R (q 0 - q 2)⟫ ≠ 0 := inner_self_ne_zero.2 hf
  have hNF : ⟪sh R (sideNormal q 1), sh R (q 0 - q 2)⟫ = 0 := by
    rw [inner_sh_of_view hR hn, inner_sub_right, n0, n2, sub_self]
  have lm : Tendsto m atTop (𝓝 (sh R (sideNormal q 1))) := by
    have h := lN.sub (((lN.inner lF).div (lF.inner lF) hFF).smul lF)
    rwa [hNF, zero_div, zero_smul, sub_zero] at h
  -- the levels
  have ll : ∀ {Q : ℕ → M₃}, Tendsto Q atTop (𝓝 R) → ∀ i {r : ℝ}, ⟪sideNormal q 1, q i⟫ = r →
      Tendsto (fun k => ⟪m k, sh (Q k) (p k i)⟫) atTop (𝓝 r) := by
    intro Q hQ i r hr
    rw [← hr, ← inner_sh_of_view hR hn]
    exact lm.inner (lsh hQ i)
  have o0 := ll lR 0 n0
  have o1 := ll lR 1 n1
  have o2 := ll lR 2 n2
  have i0 := ll lRi 0 n0
  have i1 := ll lRi 1 n1
  have i2 := ll lRi 2 n2
  have lw : ∀ i, Tendsto (fun k => cap (x k) (z k) (p k) i) atTop (𝓝 (cap x₀ z₀ q i)) := by
    intro i
    rcases cap_cases i with h | ⟨l, h⟩ | ⟨l, h⟩ <;> simp only [h]
    · exact tendsto_const_nhds
    · exact lp l
    · exact (lx.smul (tendsto_finsetSum _ fun j _ => lp j)).add ((lz.sub lx).smul (lp l))
  have lcap : ∀ i, Tendsto (fun k => ⟪m k, sh (Ro k) (cap (x k) (z k) (p k) i)⟫) atTop (𝓝 ⟪sideNormal q 1, cap x₀ z₀ q i⟫) := by
    intro i
    rw [← inner_sh_of_view hR hn]
    exact lm.inner (tendsto_sh lR (lw i))
  have c0 : ⟪sideNormal q 1, cap x₀ z₀ q 0⟫ = 0 := inner_zero_right _
  have cl : ∀ a b c : ℝ, ⟪sideNormal q 1, a • q 0 + b • q 1 + c • q 2⟫ = (1 - g₀) * (a - 2 * b + c) := by
    intro a b c
    simp only [inner_add_right, inner_smul_right, n0, n1, n2]; ring
  have c4 : ⟪sideNormal q 1, cap x₀ z₀ q 4⟫ = (1 - g₀) * (z₀ - x₀) := (cl _ _ _).trans (by ring)
  have c5 : ⟪sideNormal q 1, cap x₀ z₀ q 5⟫ = (1 - g₀) * (2 * (x₀ - z₀)) := (cl _ _ _).trans (by ring)
  have c6 : ⟪sideNormal q 1, cap x₀ z₀ q 6⟫ = (1 - g₀) * (z₀ - x₀) := (cl _ _ _).trans (by ring)
  have e02 : ∀ᶠ k in atTop, ⟪m k, sh (Ro k) (p k 0)⟫ = ⟪m k, sh (Ro k) (p k 2)⟫ := by
    filter_upwards [(lF.inner lF).eventually_ne hFF] with k hk
    rw [← sub_eq_zero, ← inner_sub_right]
    change ⟪N k - (⟪N k, F k⟫ / ⟪F k, F k⟫) • F k, F k⟫ = 0
    rw [inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ hk, sub_self]
  have etop : ∀ᶠ k in atTop, ∀ i : Fin 7, i = 0 ∨ i = 4 ∨ i = 6 →
      ⟪m k, sh (Ro k) (cap (x k) (z k) (p k) i)⟫ < ⟪m k, sh (Ro k) (p k 0)⟫ := by
    refine eventually_all.2 fun i => ?_
    by_cases hi : i = 0 ∨ i = 4 ∨ i = 6
    · refine ((lcap i).eventually_lt o0 ?_).mono fun k hk _ => hk
      rcases hi with rfl | rfl | rfl
      · rw [c0]; exact r0
      · rw [c4]; nlinarith only [hg1, hxz₀]
      · rw [c6]; nlinarith only [hg1, hxz₀]
    · exact Eventually.of_forall fun k h => absurd h hi
  have elow : ∀ᶠ k in atTop, ∀ i, ⟪m k, sh (Ro k) (p k 1)⟫ ≤ ⟪m k, sh (Ro k) (cap (x k) (z k) (p k) i)⟫ := by
    refine eventually_all.2 fun i => ?_
    by_cases hi : i = 2
    · subst hi; exact Eventually.of_forall fun k => le_rfl
    · refine (o1.eventually_lt (lcap i) ?_).mono fun k hk => hk.le
      fin_cases i
      · change _ < ⟪sideNormal q 1, cap x₀ z₀ q 0⟫; rw [c0]; linarith
      · change _ < ⟪sideNormal q 1, q 0⟫; rw [n0]; linarith
      · exact absurd rfl hi
      · change _ < ⟪sideNormal q 1, q 2⟫; rw [n2]; linarith
      · change _ < ⟪sideNormal q 1, cap x₀ z₀ q 4⟫; rw [c4]; nlinarith only [hg1, hx1, hz]
      · change _ < ⟪sideNormal q 1, cap x₀ z₀ q 5⟫; rw [c5]; nlinarith only [hg1, hxz₀]
      · change _ < ⟪sideNormal q 1, cap x₀ z₀ q 6⟫; rw [c6]; nlinarith only [hg1, hx1, hz]
  have e10 := o1.eventually_lt o0 (by linarith)
  have ea : ∀ᶠ k in atTop, 0 < ⟪m k, sh (Ri k) (p k 0)⟫ + ⟪m k, sh (Ri k) (p k 2)⟫ - 2 * ⟪m k, sh (Ri k) (p k 1)⟫ :=
    ((i0.add i2).sub (i1.const_mul 2)).eventually (lt_mem_nhds (by linarith))
  have lH : Tendsto (fun k => 2 * ((2 * x k + z k - 1) / 3)) atTop (𝓝 (2 * ((2 * x₀ + z₀ - 1) / 3))) :=
    ((((lx.const_mul 2).add lz).sub_const 1).div_const 3).const_mul 2
  have lG : Tendsto (fun k => 1 + 2 * g k) atTop (𝓝 (1 + 2 * g₀)) := (lg.const_mul 2).const_add 1
  have esmall := ((((lg.const_sub 1).const_mul 2).mul ((i0.add i1).add i2).abs).add
    (lH.mul ((lG.mul (i0.sub i2).abs).const_mul 3))).eventually_lt
      (lH.mul (lG.mul (((o0.add o2).sub (o1.const_mul 2)).add ((i0.add i2).sub (i1.const_mul 2))))) (by
      have e1 : 1 - g₀ + -2 * (1 - g₀) + (1 - g₀) = 0 := by ring
      have := mul_pos (by linarith : 0 < 2 * ((2 * x₀ + z₀ - 1) / 3)) (mul_pos (by linarith : 0 < 1 + 2 * g₀) (by linarith : 0 < 12 * (1 - g₀)))
      rw [e1, sub_self, abs_zero]
      linarith only [this])
  have eg : ∀ᶠ k in atTop, g k < 1 := lg.eventually (gt_mem_nhds hg1)
  have eg' : ∀ᶠ k in atTop, 0 < 1 + 2 * g k := lG.eventually (lt_mem_nhds (by linarith))
  have ez : ∀ᶠ k in atTop, 0 < z k := lz.eventually (lt_mem_nhds hz)
  have hv : cap x₀ z₀ q 5 = sideVertex x₀ z₀ q 1 := by
    change x₀ • q 0 + z₀ • q 1 + x₀ • q 2 = _
    rw [sideVertex, Fin.sum_univ_three]; module
  have l : Tendsto (fun k => ⟪m k, c k • o k + sh (c k • (Ri k - Ro k)) (cap (x k) (z k) (p k) 5)⟫) atTop
      (𝓝 ⟪sh R (sideNormal q 1), τ + sh B (sideVertex x₀ z₀ q 1)⟫) := by
    rw [← hv]
    exact lm.inner (lτ.add (tendsto_sh lB (lw 5)))
  refine le_of_tendsto l ?_
  filter_upwards [e02, etop, elow, e10, ea, esmall, eg, eg', ez] with k k1 k2 k3 k4 k5 k6 k7 k8 k9
  rw [sh_smul, ← smul_add, inner_smul_right]
  exact mul_nonpos_of_nonneg_of_nonpos (hc k).le
    (middle_inward (hp k) k7 k8 k9 (hxz k) (hRi k) (hRo k) (hP k) k1 k2 k3 k4 k5.le k6)

/-- **No limit of passages.** `cap x₀ z₀ q` is rigid at the view of `R` in the sense of `RigidWithSides`, and this view is not parallel to one of the three sides.
Then it is not a limit of passages of solids `cap x z p` with `x - z ≥ 1 / 2` whose two rotations tend to `R`. -/
theorem RigidWithSides.no_limit_of_sym {x₀ z₀ g₀ : ℝ} (hg : -(1 / 2) < g₀) (hg1 : g₀ < 1) (hx1 : x₀ < 1) (hz : 0 < z₀) (hxz₀ : 1 / 2 ≤ x₀ - z₀) {q : Fin 3 → ℝ³} (hq : Sym g₀ q)
    {x z g : ℕ → ℝ} {p : ℕ → Fin 3 → ℝ³} (lx : Tendsto x atTop (𝓝 x₀)) (lz : Tendsto z atTop (𝓝 z₀)) (lg : Tendsto g atTop (𝓝 g₀))
    (lp : ∀ i, Tendsto (fun k => p k i) atTop (𝓝 (q i))) (hp : ∀ k, Sym (g k) (p k)) (hxz : ∀ k, 1 / 2 ≤ x k - z k)
    {R : M₃} (hR : R ∈ SO3) (h : RigidWithSides x₀ z₀ q (view R)) (hside : ∀ i j, i ≠ j → sh R (q i - q j) ≠ 0)
    {Ri Ro : ℕ → M₃} {o : ℕ → ℝ²} (hRi : ∀ k, Ri k ∈ SO3) (hRo : ∀ k, Ro k ∈ SO3)
    (lRi : Tendsto Ri atTop (𝓝 R)) (lR : Tendsto Ro atTop (𝓝 R)) (hP : ∀ k, Pass (cap (x k) (z k) (p k)) (Ri k) (o k) (Ro k)) : False := by
  have ld : Tendsto (fun k => Ri k - Ro k) atTop (𝓝 0) := by simpa using lRi.sub lR
  obtain ⟨φ, c, B, τ, hφ, hc, hB, hne, lB, lτ⟩ := exists_limit_motion lR hRi hRo ld hP
  have hφ' := hφ.tendsto_atTop
  have lw : ∀ i, Tendsto (fun k => cap (x (φ k)) (z (φ k)) (p (φ k)) i) atTop (𝓝 (cap x₀ z₀ q i)) := by
    intro i
    refine Tendsto.comp (g := fun k => cap (x k) (z k) (p k) i) ?_ hφ'
    rcases cap_cases i with h | ⟨l, h⟩ | ⟨l, h⟩ <;> simp only [h]
    · exact tendsto_const_nhds
    · exact lp l
    · exact (lx.smul (tendsto_finsetSum _ fun j _ => lp j)).add ((lz.sub lx).smul (lp l))
  have row := fun {m : ℝ²} (hm : m ≠ 0) => exists_row lw (lR.comp hφ') hc lB lτ (fun k => hP (φ k)) hm
  by_cases hB0 : B = 0
  · -- a translation
    have hτ : τ ≠ 0 := hne.resolve_left fun h => h hB0
    obtain ⟨i, -, hi⟩ := row hτ
    have h0 : sh B (cap x₀ z₀ q i) = 0 := by
      rw [hB0]; ext k; fin_cases k <;> simp [sh_eq]
    rw [h0, add_zero] at hi
    exact absurd hi (not_le.2 (real_inner_self_pos.2 hτ))
  obtain ⟨ω, σ, hω, H⟩ := exists_axis hR hB hB0 τ
  rcases h ω σ hω with ⟨m, hm, hi⟩ | ⟨k, hk, hk'⟩
  · have hm0 : sh R m ≠ 0 := by
      intro h0
      have h1 : ∀ x, ⟪m, x⟫ = 0 := fun x => by rw [← inner_sh_of_view hR hm, h0, inner_zero_left]
      have h2 := hi 0 fun j => by rw [h1, h1]
      rw [h1] at h2
      exact lt_irrefl _ h2
    obtain ⟨i, h1, h2⟩ := row hm0
    rw [H _ _ hm] at h2
    simp only [inner_sh_of_view hR hm] at h1
    exact absurd (hi i h1) (not_lt.2 h2)
  · obtain ⟨ρ, hρ⟩ : ∃ ρ : Equiv.Perm (Fin 3), ρ 1 = k := ⟨Equiv.swap 1 k, Equiv.swap_apply_left _ _⟩
    subst hρ
    rw [← sideNormal_perm] at hk
    have h1 := middle_row_of_sym (x := x ∘ φ) (z := z ∘ φ) (g := g ∘ φ) (p := fun k => p (φ k) ∘ ρ) hg hg1 hx1 hz hxz₀ (hq.perm ρ) (lx.comp hφ')
      (lz.comp hφ') (lg.comp hφ') (fun i => (lp (ρ i)).comp hφ') (fun k => (hp (φ k)).perm ρ) (fun k => hxz (φ k)) hR
      (fun k => hRi (φ k)) (fun k => hRo (φ k)) (lRi.comp hφ') (lR.comp hφ') hc lB lτ
      (fun k => Pass.range (hP (φ k)) (cap_perm _ _ _ ρ) (cap_perm' _ _ _ ρ)) hk
      (hside _ _ (ρ.injective.ne (by decide)))
    rw [H _ _ hk, sideNormal_perm, sideVertex_perm] at h1
    exact absurd hk' (not_lt.2 h1)

end ThreefoldNear
