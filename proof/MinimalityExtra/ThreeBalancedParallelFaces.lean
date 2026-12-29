module

public import MinimalityExtra.ThreeBalancedVertices
public import MinimalityExtra.TiedSides
public import MinimalityExtra.TwoParallelFaces

/-!
# The two parallel faces at a vertex that is not balanced

The faces `125` and `046` of the bipyramid are parallel. In the frame of the chart at a vertex that is not balanced, the hypotheses
of the theorems on two parallel faces follow from the facets and the order condition.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset

namespace MinimalityExtra.ThreeBalancedVertices

open EdgeViewOfABipyramid (rename)
open TwoWideAngles (names)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³}

private theorem pt_add (α β γ α' β' γ' : ℝ) : pt x α β γ + pt x α' β' γ' = pt x (α + α') (β + β') (γ + γ') := by simp only [pt]; module

/-- Parallel faces `125` and `046`, with the order condition, give local Rupertness for every metric. -/
theorem loc_of_parallel (H : Hyp x U V) (P : Order x U V) (par : U 1 = -(V 4)) : Loc x := by
  intro L
  have F := H.F
  obtain ⟨p, q, r, s, t, l, i, j, k, a, b, c, d, e, a', b', c', d', e', C⟩ := chart H.G H.t H.q H.s
  have N := C.N
  unfold Order at P
  rw [h4, h0, C.U0, C.V1, C.V0, C.U1] at P
  have P : b * c' ≤ b' * c := by
    refine le_of_mul_le_mul_left (a := p) ?_ N.p0
    linarith
  have rp : r < p := by
    have h := H.rp
    rw [h0, C.U1, C.V1] at h
    have h' := mul_pos N.D0 (show 0 < p * c + p * c' - 2 by linarith)
    linarith [congrArg (p * ·) N.D1, congrArg (p * ·) N.D2, congrArg (r * ·) N.C1, congrArg (r * ·) N.C2]
  -- the parallel faces
  have key : ∀ α β γ : ℝ, (α + β + γ - b * α - c * (p * β + q * α)) / 2 = -((α + β - γ) / 2) := fun α β γ => by
    rw [← C.U1, ← C.V4, par, inner_neg_left]
  have bq : b + q * c = 2 := by linear_combination (-2) * key 1 0 0
  have pc : p * c = 2 := by linear_combination (-2) * key 0 1 0
  have p0 := N.p0
  have q0 := N.q0
  have s0 := N.s0
  have D0 := N.D0
  have qp : q < p := by
    have h : p * b = 2 * (p - q) := by linear_combination p * bq - q * pc
    have := mul_pos p0 N.b0
    linarith
  have hi : i = 1 - p + q := by
    have : p * b = 2 * (p - q) := by linear_combination p * bq - q * pc
    linear_combination N.C1 - this
  have hj : j = 1 - r - s := by
    have hb : b = 2 - q * c := by linear_combination bq
    have h := N.D1
    rw [hb] at h
    linear_combination h - s * pc
  have hb' : p * b' = 2 := by linear_combination N.C2 + hi
  have hc' : (p * s + q * r) * c' * p = 2 * (p - r) := by linear_combination p * N.D2 + p * hj - r * hb'
  have hk : k = 1 + t + l - l * a := by linear_combination N.E1
  have la' : l * a' = 2 + 2 * t + 2 * l - l * a := by linear_combination N.E2 + hk
  have a2 : 2 < a := by
    have := mul_pos N.r0 N.d0
    have := mul_nonneg N.t0 N.e0.le
    linarith [N.cA]
  -- the numbers
  set D := p * s + q * r with hD
  have hd : x 1 - x 6 = pt x (-p) q (i + 1) := C.h1
  have h2 := C.h2
  have h3 := C.h3
  have hfm : (p - r) / D ≤ (s + q) / D := by
    refine div_le_div_of_nonneg_right ?_ D0.le
    have h1 : (p * b) * (D * c' * p) ≤ (p * b') * (D * (p * c)) := by
      have := mul_le_mul_of_nonneg_left P (mul_nonneg (mul_nonneg p0.le p0.le) D0.le)
      linear_combination this
    have pb : p * b = 2 * (p - q) := by linear_combination p * bq - q * pc
    rw [pb, hc', hb', pc] at h1
    have h4' : (p - q) * (p - r) ≤ D := by linear_combination h1 / 4
    rw [hD] at h4'
    have h5 : p * (p - r - s - q) ≤ 0 := by linear_combination h4'
    have := nonpos_of_mul_nonpos_right h5 p0
    linarith
  -- the three equations
  set J := l * (a - 2) / 2 - t with hJ
  set cc := (q * t + p * l) / D with hcc
  set d0' := q / D with hd0
  set b0' := p / D with hb0
  set f := (s + q) / D with hf
  set m := (p - r) / D with hm
  set kk := 1 - J - t / p - (p - r) * (p * l + q * t) / (p * D) with hkk
  have hB : x 4 - x 1 = (x 6 - x 1) - d0' • (x 2 - x 1) + f • (x 5 - x 1) := by
    have e1 : x 4 - x 1 = pt x (1 + p) (-q) (1 - (i + 1)) := by rw [diff h4 hd]; congr 1 <;> ring
    have e2 : x 6 - x 1 = pt x (0 + p) (0 - q) (0 - (i + 1)) := by rw [diff h6 hd]; congr 1; ring
    have e3 : x 2 - x 1 = pt x (-r + p) (-s - q) (j - i) := by rw [diff h2 hd]; congr 1 <;> ring
    have e4 : x 5 - x 1 = pt x (0 + p) (0 - q) (2 - (i + 1)) := by rw [diff h5 hd]; congr 1; ring
    rw [e1, e2, e3, e4, pt_smul, pt_smul, pt_sub, pt_add]
    have q1 : 1 + p = (0 + p) - d0' * (-r + p) + f * (0 + p) := by rw [hd0, hf]; field_simp; ring
    have q2 : -q = (0 - q) - d0' * (-s - q) + f * (0 - q) := by rw [hd0, hf]; field_simp; ring
    have q3 : 1 - (i + 1) = (0 - (i + 1)) - d0' * (j - i) + f * (2 - (i + 1)) := by rw [hd0, hf, hi, hj]; field_simp; ring
    congr 1
  have hC : x 0 - x 1 = (x 6 - x 1) - b0' • (x 2 - x 1) + m • (x 5 - x 1) := by
    have e1 : x 0 - x 1 = pt x (0 + p) (1 - q) (1 - (i + 1)) := by rw [diff h0 hd]; congr 1; ring
    have e2 : x 6 - x 1 = pt x (0 + p) (0 - q) (0 - (i + 1)) := by rw [diff h6 hd]; congr 1; ring
    have e3 : x 2 - x 1 = pt x (-r + p) (-s - q) (j - i) := by rw [diff h2 hd]; congr 1 <;> ring
    have e4 : x 5 - x 1 = pt x (0 + p) (0 - q) (2 - (i + 1)) := by rw [diff h5 hd]; congr 1; ring
    rw [e1, e2, e3, e4, pt_smul, pt_smul, pt_sub, pt_add]
    have q1 : 0 + p = (0 + p) - b0' * (-r + p) + m * (0 + p) := by rw [hb0, hm]; field_simp; ring
    have q2 : 1 - q = (0 - q) - b0' * (-s - q) + m * (0 - q) := by rw [hb0, hm]; field_simp; ring
    have q3 : 1 - (i + 1) = (0 - (i + 1)) - b0' * (j - i) + m * (2 - (i + 1)) := by rw [hb0, hm, hi, hj]; field_simp; ring
    congr 1
  have d0pos : 0 < d0' := div_pos q0 D0
  have db : d0' < b0' := div_lt_div_of_pos_right qp D0
  have df : d0' < f := div_lt_div_of_pos_right (by linarith) D0
  have mb : m < b0' := div_lt_div_of_pos_right (by linarith [N.r0]) D0
  rcases hfm.lt_or_eq with mf | mf
  · have hA : x 3 - x 1 = J • (x 6 - x 1) + cc • (x 2 - x 1) + kk • (x 5 - x 1) := by
      have e1 : x 3 - x 1 = pt x (-t + p) (-l - q) (k - i) := by rw [diff h3 hd]; congr 1 <;> ring
      have e2 : x 6 - x 1 = pt x (0 + p) (0 - q) (0 - (i + 1)) := by rw [diff h6 hd]; congr 1; ring
      have e3 : x 2 - x 1 = pt x (-r + p) (-s - q) (j - i) := by rw [diff h2 hd]; congr 1 <;> ring
      have e4 : x 5 - x 1 = pt x (0 + p) (0 - q) (2 - (i + 1)) := by rw [diff h5 hd]; congr 1; ring
      rw [e1, e2, e3, e4, pt_smul, pt_smul, pt_smul, pt_add, pt_add]
      have q1 : -t + p = J * (0 + p) + cc * (-r + p) + kk * (0 + p) := by rw [hkk, hcc]; field_simp; ring
      have q2 : -l - q = J * (0 - q) + cc * (-s - q) + kk * (0 - q) := by rw [hkk, hcc]; field_simp; ring
      have q3 : k - i = J * (0 - (i + 1)) + cc * (j - i) + kk * (2 - (i + 1)) := by rw [hkk, hcc, hJ, hk, hi, hj]; field_simp; ring
      congr 1
    have c0pos : 0 < cc := div_pos (by have := mul_pos p0 N.l0; have := mul_nonneg q0.le N.t0; linarith) D0
    have jk : J + kk < 1 + J * f := by
      have e : 1 + J * f - J - kk = l * ((p - r) + (s + q) * (a - 2) / 2) / D := by
        rw [hkk, hf, hJ]; field_simp; ring
      have : 0 < l * ((p - r) + (s + q) * (a - 2) / 2) / D := by
        refine div_pos (mul_pos N.l0 (add_pos (sub_pos.2 rp) ?_)) D0
        exact div_pos (mul_pos (add_pos s0 q0) (sub_pos.2 a2)) two_pos
      linarith
    have key' := bipyramidWithParallelFacesIsLocallyRupert (fun i => x (![3, 4, 0, 1, 2, 6, 5] i)) ![V 3, V 4, V 0, V 1, V 2]
      ![U 3, U 4, U 0, U 1, U 2] J cc kk d0' f b0' m
      (rename F.b3 _ (by decide)) (rename F.b4 _ (by decide)) (rename F.b0 _ (by decide)) (rename F.b1 _ (by decide)) (rename F.b2 _ (by decide))
      (rename F.a3 _ (by decide)) (rename F.a4 _ (by decide)) (rename F.a0 _ (by decide)) (rename F.a1 _ (by decide)) (rename F.a2 _ (by decide))
      hA hB hC c0pos d0pos db df mb mf jk L
    exact names ![3, 4, 0, 1, 2, 6, 5] (by decide) rfl key'
  · have pr : p - r = s + q := by
      have h := mf.symm
      rwa [hf, hm, div_left_inj₀ D0.ne', eq_comm] at h
    have hij : i - j = 0 := by rw [hi, hj]; linear_combination -pr
    have side : x 1 - x 2 = pt x (-(s + q)) (s + q) 0 := by
      rw [diff hd h2]; congr 1
      · linear_combination -pr
      · ring
      · linear_combination hij
    have a0 := N.a0
    have a0' := N.a0'
    have sq := add_pos s0 q0
    set τ := s / (q + s) with hτ
    set M := x 2 + τ • (x 1 - x 2) with hM
    have Mx : M - x 1 = (d0' / f) • (x 2 - x 1) := by
      have e : d0' / f = 1 - τ := by
        rw [hd0, hf, hτ]
        have := (add_pos q0 s0).ne'
        have := sq.ne'
        field_simp
        ring
      rw [e, hM]; module
    have f0 : 0 < f := d0pos.trans df
    have comb : x 4 - M = (1 : ℝ) • (x 6 - M) + f • (x 5 - M) := by
      have e4 : x 4 = (x 6 - x 1) - d0' • (x 2 - x 1) + f • (x 5 - x 1) + x 1 := by rw [← hB, sub_add_cancel]
      have eM : M = (d0' / f) • (x 2 - x 1) + x 1 := by rw [← Mx, sub_add_cancel]
      have ef : f * (d0' / f) = d0' := by field_simp
      rw [e4, eM]
      match_scalars <;> field_simp <;> ring
    have key' := bipyramidWithTwoParallelRingSidesIsLocallyRupert (fun i => x (![4, 0, 1, 2, 3, 6, 5] i)) ![V 4, V 0, V 1, V 2, V 3]
      ![U 4, U 0, U 1, U 2, U 3] τ 1 f
      (rename F.b4 _ (by decide)) (rename F.b0 _ (by decide)) (rename F.b1 _ (by decide)) (rename F.b2 _ (by decide)) (rename F.b3 _ (by decide))
      (rename F.a4 _ (by decide)) (rename F.a0 _ (by decide)) (rename F.a1 _ (by decide)) (rename F.a2 _ (by decide)) (rename F.a3 _ (by decide))
      (by change ⟪V 4, x 1 - x 2⟫ = 0; rw [side, C.V4]; ring)
      (by change ⟪U 4, x 1 - x 2⟫ = 0; rw [side, C.U4]; ring)
      (by
        change ⟪V 3, x 1 - x 2⟫ < 0
        have e : ⟪V 3, x 1 - x 2⟫ = -(a' * (s + q)) / 2 := by rw [side, C.V3]; ring
        rw [e]; linarith [mul_pos a0' sq])
      (by
        change ⟪U 3, x 1 - x 2⟫ < 0
        have e : ⟪U 3, x 1 - x 2⟫ = -(a * (s + q)) / 2 := by rw [side, C.U3]; ring
        rw [e]; linarith [mul_pos a0 sq])
      (div_pos s0 (add_pos q0 s0)) ((div_le_one (add_pos q0 s0)).2 (by linarith)) comb L
    exact names ![4, 0, 1, 2, 3, 6, 5] (by decide) rfl key'

/-- The boundary case of two parallel faces (`Par`), in the form in which the classification uses it. -/
theorem loc_of_par (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (H : Hyp x U V) (P : Order x U V) (par : Par x U V) : Loc x :=
  loc_of_parallel H P par.1

end MinimalityExtra.ThreeBalancedVertices
