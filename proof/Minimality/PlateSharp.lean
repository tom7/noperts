module

public import Minimality.ThinCases
public import Minimality.NeedleBox

/-! # Sharp plate leaves (nopert229 notes/OB1-PLATE-CAPS.md section 1)

* `boxApplies_of_plateSharp`: inner box `mu x w` (frame `e, n`), diameter pair `p, q`, point `r` at
  perpendicular offset `>= rho` from line `pq`, and `mu rho + w D < D rho` give `BoxApplies`.
* `boxApplies_of_plateU`: slab along `n` only, `card V <= N`, `w * 2 (N (N-1) + 1)^2 < rho`.
-/

@[expose] public section

namespace Minimality

open scoped RealInnerProductSpace
open Finset

theorem plateSharp_inner_lineOffset_self (p q r : ℝ³) (hd : q - p ≠ 0) :
    ⟪q - p, lineOffset p q r⟫ = 0 := by
  have hD : ‖q - p‖ ^ 2 ≠ 0 := by positivity
  have hdd : ⟪q - p, q - p⟫ = ‖q - p‖ ^ 2 := real_inner_self_eq_norm_sq _
  simp only [lineOffset, inner_sub_right, real_inner_smul_right, hdd]
  field_simp
  ring

theorem boxApplies_of_plateSharp (V : Finset ℝ³) (e n : ℝ³) (hee : ⟪e, e⟫ = 1)
    (hnn : ⟪n, n⟫ = 1) (hen : ⟪e, n⟫ = 0) (a b μ w : ℝ) (hμ : 0 < μ) (hw : 0 < w)
    (hbox : ∀ v ∈ V, a ≤ ⟪e, v⟫ ∧ ⟪e, v⟫ ≤ a + μ ∧ b ≤ ⟪n, v⟫ ∧ ⟪n, v⟫ ≤ b + w)
    (p q r : ℝ³) (hp : p ∈ V) (hq : q ∈ V) (hr : r ∈ V)
    (hdiam : ∀ x ∈ V, ∀ y ∈ V, ‖x - y‖ ≤ ‖q - p‖)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ : ρ ≤ ‖lineOffset p q r‖)
    (hsm : μ * ρ + w * ‖q - p‖ < ‖q - p‖ * ρ) :
    BoxApplies V := by
  set d := q - p with hd
  set D := ‖d‖ with hDdef
  set lo := lineOffset p q r with hlo
  set hl := ‖lo‖ with hhl
  have hρD : ρ ≤ D := hρ.trans ((norm_lineOffset_le p q r).trans (hdiam r hr p hp))
  have hDpos : 0 < D := by linarith
  have hd0 : d ≠ 0 := by intro h; rw [h, norm_zero] at hDdef; linarith
  have hl0 : 0 < hl := by linarith
  have hlo0 : lo ≠ 0 := by intro h; rw [h, norm_zero] at hhl; linarith
  have hdlo : ⟪d, lo⟫ = 0 := plateSharp_inner_lineOffset_self p q r hd0
  have hlod : ⟪lo, d⟫ = 0 := by rw [real_inner_comm]; exact hdlo
  have hdd : ⟪d, d⟫ = D ^ 2 := real_inner_self_eq_norm_sq d
  have hll : ⟪lo, lo⟫ = hl ^ 2 := real_inner_self_eq_norm_sq lo
  set u : ℝ³ := (1 / D) • d with hu
  set u' : ℝ³ := (1 / hl) • lo with hu'
  have huu : ⟪u, u⟫ = 1 := by
    rw [hu, real_inner_smul_left, real_inner_smul_right, hdd]; field_simp
  have hu'u' : ⟪u', u'⟫ = 1 := by
    rw [hu', real_inner_smul_left, real_inner_smul_right, hll]; field_simp
  have huu' : ⟪u, u'⟫ = 0 := by
    simp [hu, hu', real_inner_smul_left, real_inner_smul_right, hdlo]
  have hud : ⟪u, d⟫ = D := by rw [hu, real_inner_smul_left, hdd]; field_simp
  have hu'd : ⟪u', d⟫ = 0 := by rw [hu', real_inner_smul_left, hlod]; ring
  have hlr : ⟪lo, r - p⟫ = hl ^ 2 := by
    rw [← hll]
    exact (inner_lineOffset lo p q r hlod).symm
  have hu'r : ⟪u', r - p⟫ = hl := by
    rw [hu', real_inner_smul_left, hlr]; field_simp
  obtain ⟨h1, h2⟩ := inner_mem_of_diam hp hq hdiam r hr
  have hur : ⟪u, r - p⟫ = ⟪d, r - p⟫ / D := by
    rw [hu, real_inner_smul_left]; ring
  have hs0 : 0 ≤ ⟪u, r - p⟫ := by rw [hur]; positivity
  have hs1 : ⟪u, r - p⟫ ≤ D := by
    rw [hur, div_le_iff₀ hDpos]; nlinarith
  have hDμ : 0 < D - μ := by
    by_contra hc
    push Not at hc
    nlinarith [mul_pos hw hDpos, mul_nonneg (neg_nonneg.2 (sub_nonpos.2 (not_lt.1 (not_lt.2 hc)))) hρ0.le]
  have hsmall : μ * hl + w * (|⟪u, r⟫ - ⟪u, p⟫| + |⟪u, p⟫ + D - ⟪u, r⟫|) < D * hl := by
    have e1 : ⟪u, r⟫ - ⟪u, p⟫ = ⟪u, r - p⟫ := by rw [inner_sub_right]
    have e2 : ⟪u, p⟫ + D - ⟪u, r⟫ = D - ⟪u, r - p⟫ := by rw [inner_sub_right]; ring
    rw [e1, e2, abs_of_nonneg hs0, abs_of_nonneg (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hρ hDμ.le]
  refine boxApplies_of_triangle V e n u u' hee hnn hen huu hu'u' huu' a b μ w D hl ⟪u, p⟫ ⟪u', p⟫
    ⟪u, r⟫ hμ hw hl0 hbox p q r (hullComb_of_mem hp) (hullComb_of_mem hq) (hullComb_of_mem hr)
    ⟨rfl, rfl⟩ ?_ ?_ hsmall
  · refine ⟨?_, ?_⟩
    · have : ⟪u, q⟫ = ⟪u, p⟫ + ⟪u, d⟫ := by rw [hd, inner_sub_right]; ring
      rw [this, hud]
    · have : ⟪u', q⟫ = ⟪u', p⟫ + ⟪u', d⟫ := by rw [hd, inner_sub_right]; ring
      rw [this, hu'd]; ring
  · refine ⟨rfl, ?_⟩
    have : ⟪u', r⟫ = ⟪u', p⟫ + ⟪u', r - p⟫ := by rw [inner_sub_right]; ring
    rw [this, hu'r]

set_option maxHeartbeats 1600000 in
theorem boxApplies_of_plateU (V : Finset ℝ³) (N : ℕ) (hcard : V.card ≤ N)
    (n : ℝ³) (hnn : ⟪n, n⟫ = 1) (b w : ℝ) (hw : 0 < w)
    (hslab : ∀ v ∈ V, b ≤ ⟪n, v⟫ ∧ ⟪n, v⟫ ≤ b + w)
    (p q : ℝ³) (hp : p ∈ V) (hq : q ∈ V)
    (hdiam : ∀ x ∈ V, ∀ y ∈ V, ‖x - y‖ ≤ ‖q - p‖)
    (r : ℝ³) (hr : r ∈ V) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ : ρ ≤ ‖lineOffset p q r‖)
    (hsm : w * (2 * (((N * (N - 1) : ℕ) : ℝ) + 1) ^ 2) < ρ) :
    BoxApplies V := by
  set d := q - p with hd
  set D := ‖d‖ with hDdef
  set M : ℕ := N * (N - 1) with hM
  set κ : ℝ := 1 / (2 * ((M : ℝ) + 1) ^ 2) with hκ
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hκ2 : κ ≤ 1 / 2 := by
    rw [hκ, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ ((M : ℝ) + 1) ^ 2 := by
      have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      nlinarith
    nlinarith
  have hκρ : w < κ * ρ := by
    rw [hκ, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
    linarith
  have hρD : ρ ≤ D := hρ.trans ((norm_lineOffset_le p q r).trans (hdiam r hr p hp))
  have hD0 : 0 < D := by linarith
  have hwD : w < D / 2 := by nlinarith
  have hslab' : ∀ v ∈ V, ∀ v' ∈ V, |⟪n, v - v'⟫| ≤ w := by
    intro v hv v' hv'
    rw [inner_sub_right, abs_le]
    have := hslab v hv; have := hslab v' hv'
    constructor <;> linarith
  set t := ⟪n, d⟫ with ht
  have htw : |t| ≤ w := hslab' q hq p hp
  have ht2 : t ^ 2 ≤ w ^ 2 := by rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg _) htw 2
  have hD2 : 0 ≤ D ^ 2 - t ^ 2 := by nlinarith
  set Db := Real.sqrt (D ^ 2 - t ^ 2) with hDbdef
  have hDb2 : Db ^ 2 = D ^ 2 - t ^ 2 := Real.sq_sqrt hD2
  have hDbw : D - w ≤ Db := by
    have := Real.abs_le_sqrt (x := D - w) (y := D ^ 2 - t ^ 2) (by nlinarith)
    exact (le_abs_self _).trans this
  have hDbpos : 0 < Db := by linarith
  set u : ℝ³ := (1 / Db) • (d - t • n) with hu
  have hdec : d = t • n + Db • u := by
    rw [hu, smul_smul, mul_one_div_cancel hDbpos.ne', one_smul]; abel
  have hnu : ⟪n, u⟫ = 0 := by
    rw [hu, real_inner_smul_right, inner_sub_right, real_inner_smul_right, hnn]
    simp only [ht]; ring
  have hun : ⟪u, n⟫ = 0 := by rw [real_inner_comm]; exact hnu
  have huu : ⟪u, u⟫ = 1 := by
    have h1 : ⟪d, d⟫ = t ^ 2 + Db ^ 2 * ⟪u, u⟫ := by
      conv_lhs => rw [hdec]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hnn, hnu, hun]
      ring
    have h2 : ⟪d, d⟫ = D ^ 2 := by rw [real_inner_self_eq_norm_sq]
    have : Db ^ 2 * ⟪u, u⟫ = Db ^ 2 * 1 := by nlinarith
    exact mul_left_cancel₀ (by positivity) this
  set u₁ := cross n u with hu₁
  have h1n : ⟪n, u₁⟫ = 0 := by rw [real_inner_comm]; exact inner_cross_left n u
  have h1u : ⟪u, u₁⟫ = 0 := by rw [real_inner_comm]; exact inner_cross_right n u
  have h11 : ⟪u₁, u₁⟫ = 1 := cross_unit n u hnn huu hnu
  have hu₁n : ⟪u₁, n⟫ = 0 := by rw [real_inner_comm]; exact h1n
  have hu₁u : ⟪u₁, u⟫ = 0 := by rw [real_inner_comm]; exact h1u
  set S : Finset (ℝ³ × ℝ³) := V.offDiag with hS
  have hScard : S.card ≤ M := by
    rw [hS, Finset.offDiag_card, ← Nat.mul_sub_one, hM]
    exact Nat.mul_le_mul hcard (Nat.sub_le_sub_right hcard 1)
  obtain ⟨α, β, hαβ, hsm'⟩ := exists_dir_small_dots S (fun k => ⟪u, k.1 - k.2⟫)
    (fun k => ⟪u₁, k.1 - k.2⟫) D hD0.le (by
      intro k hk
      rw [hS, Finset.mem_offDiag] at hk
      have := bessel2 u u₁ (k.1 - k.2) huu h11 h1u
      have h2 := hdiam k.1 hk.1 k.2 hk.2.1
      have h3 : ‖k.1 - k.2‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      linarith) M hScard
  rw [← hκ] at hsm'
  set e : ℝ³ := α • u + β • u₁ with he
  have hee : ⟪e, e⟫ = 1 := by
    simp only [he, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      huu, h11, h1u, hu₁u]
    nlinarith
  have hen : ⟪e, n⟫ = 0 := by
    simp only [he, inner_add_left, real_inner_smul_left, hun, hu₁n]; ring
  have hed : ∀ c : ℝ³, ⟪e, c⟫ = α * ⟪u, c⟫ + β * ⟪u₁, c⟫ := by
    intro c; simp only [he, inner_add_left, real_inner_smul_left]
  obtain ⟨v0, hv0, hmin⟩ := V.exists_min_image (fun v => ⟪e, v⟫) ⟨p, hp⟩
  have hκD : 0 ≤ (1 - κ) * D := mul_nonneg (by linarith) hD0.le
  have hbox : ∀ v ∈ V, ⟪e, v0⟫ ≤ ⟪e, v⟫ ∧ ⟪e, v⟫ ≤ ⟪e, v0⟫ + (1 - κ) * D ∧
      b ≤ ⟪n, v⟫ ∧ ⟪n, v⟫ ≤ b + w := by
    intro v hv
    refine ⟨hmin v hv, ?_, (hslab v hv).1, (hslab v hv).2⟩
    by_cases hvv : v = v0
    · rw [hvv]; linarith
    · have := hsm' (v, v0) (by rw [hS, Finset.mem_offDiag]; exact ⟨hv, hv0, hvv⟩)
      simp only at this
      rw [← hed (v - v0), inner_sub_right] at this
      linarith [le_abs_self (⟪e, v⟫ - ⟪e, v0⟫)]
  refine boxApplies_of_plateSharp V e n hee hnn hen ⟪e, v0⟫ b ((1 - κ) * D) w
    (mul_pos (by linarith) hD0) hw hbox p q r hp hq hr hdiam ρ hρ0 hρ ?_
  nlinarith [mul_lt_mul_of_pos_left hκρ hD0]

/-! ## Satisfiability: one thin point set -/

theorem norm3_eq (x y z : ℝ) : ‖(!₂[x, y, z] : ℝ³)‖ = Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) := by
  rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]

/-- Four points: a triangle `(0,0,0), (10,0,0), (5,5,0)` and `(5,5,1/100)`; `e = y`, `n = z`. -/
theorem plateSharp_example :
    BoxApplies ({!₂[0, 0, 0], !₂[10, 0, 0], !₂[5, 5, 0], !₂[5, 5, 1/100]} : Finset ℝ³) := by
  have hq : ‖(!₂[10, 0, 0] : ℝ³) - !₂[0, 0, 0]‖ = 10 := by
    have : (!₂[10, 0, 0] : ℝ³) - !₂[0, 0, 0] = !₂[10, 0, 0] := by
      ext i; fin_cases i <;> simp
    rw [this, norm3_eq]
    rw [show (10:ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlo : lineOffset !₂[0, 0, 0] !₂[10, 0, 0] !₂[5, 5, 0] = !₂[0, 5, 0] := by
    ext i
    fin_cases i <;> simp [lineOffset, inner, Fin.sum_univ_three, hq] <;> norm_num
  have hlo5 : ‖lineOffset !₂[0, 0, 0] !₂[10, 0, 0] !₂[5, 5, 0]‖ = 5 := by
    rw [hlo, norm3_eq]
    rw [show (0:ℝ) ^ 2 + 5 ^ 2 + 0 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine boxApplies_of_plateSharp _ !₂[0, 1, 0] !₂[0, 0, 1] (by simp [inner, Fin.sum_univ_three])
    (by simp [inner, Fin.sum_univ_three]) (by simp [inner, Fin.sum_univ_three]) 0 0 5 (1/100)
    (by norm_num) (by norm_num) ?_ !₂[0, 0, 0] !₂[10, 0, 0] !₂[5, 5, 0] (by simp) (by simp)
    (by simp) ?_ 5 (by norm_num) hlo5.ge ?_
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> simp [inner, Fin.sum_univ_three] <;> norm_num
  · intro x hx y hy
    rw [hq]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    have key : ∀ (a b c : ℝ), a ^ 2 + b ^ 2 + c ^ 2 ≤ 10 ^ 2 →
        ‖(!₂[a, b, c] : ℝ³)‖ ≤ 10 := by
      intro a b c h
      rw [norm3_eq]; exact Real.sqrt_le_iff.2 ⟨by norm_num, h⟩
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      first
      | (have h1 : ∀ (a b c d e f : ℝ), (!₂[a, b, c] : ℝ³) - !₂[d, e, f] = !₂[a - d, b - e, c - f] := by
          intro a b c d e f; ext i; fin_cases i <;> simp
         rw [h1]; apply key; norm_num)
  · rw [hq]; norm_num

theorem plateU_example :
    BoxApplies ({!₂[0, 0, 0], !₂[10, 0, 0], !₂[5, 5, 0], !₂[5, 5, 1/100]} : Finset ℝ³) := by
  have hq : ‖(!₂[10, 0, 0] : ℝ³) - !₂[0, 0, 0]‖ = 10 := by
    have : (!₂[10, 0, 0] : ℝ³) - !₂[0, 0, 0] = !₂[10, 0, 0] := by
      ext i; fin_cases i <;> simp
    rw [this, norm3_eq]
    rw [show (10:ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlo : lineOffset !₂[0, 0, 0] !₂[10, 0, 0] !₂[5, 5, 0] = !₂[0, 5, 0] := by
    ext i
    fin_cases i <;> simp [lineOffset, inner, Fin.sum_univ_three, hq] <;> norm_num
  have hlo5 : ‖lineOffset !₂[0, 0, 0] !₂[10, 0, 0] !₂[5, 5, 0]‖ = 5 := by
    rw [hlo, norm3_eq]
    rw [show (0:ℝ) ^ 2 + 5 ^ 2 + 0 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine boxApplies_of_plateU _ 4 Finset.card_le_four !₂[0, 0, 1]
    (by simp [inner, Fin.sum_univ_three]) 0 (1/100) (by norm_num) ?_ !₂[0, 0, 0] !₂[10, 0, 0]
    (by simp) (by simp) ?_ !₂[5, 5, 0] (by simp) 5 (by norm_num) hlo5.ge (by norm_num)
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> simp [inner, Fin.sum_univ_three] <;> norm_num
  · intro x hx y hy
    rw [hq]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    have key : ∀ (a b c : ℝ), a ^ 2 + b ^ 2 + c ^ 2 ≤ 10 ^ 2 →
        ‖(!₂[a, b, c] : ℝ³)‖ ≤ 10 := by
      intro a b c h
      rw [norm3_eq]; exact Real.sqrt_le_iff.2 ⟨by norm_num, h⟩
    have h1 : ∀ (a b c d e f : ℝ), (!₂[a, b, c] : ℝ³) - !₂[d, e, f] = !₂[a - d, b - e, c - f] := by
      intro a b c d e f; ext i; fin_cases i <;> simp
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      (rw [h1]; apply key; norm_num)

end Minimality

end
