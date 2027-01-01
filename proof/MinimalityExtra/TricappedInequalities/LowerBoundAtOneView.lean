module

public import MinimalityExtra.TricappedInequalities.CapRowsAtOneView
public import MinimalityExtra.TricappedInequalities.Statements1

@[expose] public section

/-!
# A lower bound for the product of two caps, for a tetrahedron with three caps

The notation is that of `TricappedOrdersAtOneView`: `l`, `m`, `w` are the edges from the hub to the corners `1`, `2`, `3`, and `L.uL`, `L.uM`, `L.uW`
are positive multiples of the edges to the caps `5`, `6`, `4`. Suppose that the solid is not locally Rupert, and `d₁ b₃₂ ≤ (1 + b₁₃ - d₁) b₃₁`.
The parts of the edges to the caps `5` and `4` perpendicular to `w` have no acute angle (`product_along_third_edge`). This quadratic inequality has
linear consequences:

* `cap_four_edge_row`: `W·(m - l) ≥ 0` for the cap `4`.
* `cap_four_chord_lower`: a lower bound for the product of `W` with `l - p m - (1 - p) w`.
* `cap_four_cap_six_lower`: a lower bound for the product `M·W` of the caps `6` and `4`.
* `least_mul_le`: the same bound as a multiple of `M·w`.
* `cap_four_cap_six_upper`: an upper bound for `M·W` as a multiple of `M·w`.
* `least_le`, `weak_le`: so two inequalities are true for the numbers of the caps alone.
-/

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra.TricappedLowerBoundAtOneView

open Minimality.TricappedRows Minimality.TricappedInterval Minimality.HubInFront Minimality.TricappedViews
  TricappedOrdersAtOneView TricappedCapRowsAtOneView

variable {x : Fin 7 → ℝ³} {L : Letters}

/-! ### The numbers -/

/-- `G = r + q - r q`. -/
noncomputable def gg (L : Letters) : ℝ := L.r + L.q - L.r * L.q

/-- `H = G / (r s + q)`. -/
noncomputable def top (L : Letters) : ℝ := gg L / (L.r * L.s + L.q)

/-- `B = 1 + k - t - (s + k) H`. -/
noncomputable def base (L : Letters) : ℝ := L.K - L.sk * top L

/-- The denominator of `start`. -/
noncomputable def den (L : Letters) : ℝ :=
  L.q * (L.q - (1 - L.dlt)) + L.r * L.p * (L.q - L.t) + L.r * L.k * (1 - L.q) + L.s * (gg L - L.r * (L.k - L.t + (1 - L.dlt)))

/-- The lower bound `F₀` of `w·(w - m) / w·w`. -/
noncomputable def start (L : Letters) : ℝ := gg L * L.dlt / den L

/-- `κ = (1 - s) / (1 - p)`. -/
noncomputable def kap (L : Letters) : ℝ := (1 - L.s) / (1 - L.p)

/-- The factor `1 + κ (p - s) y / c`, where `c = 1 - s + s r`. -/
noncomputable def factor (L : Letters) (y : ℝ) : ℝ := 1 + kap L * (L.p - L.s) * y / L.c

/-- The lower bound of `M·W / M·w`. -/
noncomputable def least (L : Letters) : ℝ :=
  min (factor L (start L) * (L.K - L.sk * start L)) (factor L (top L) * base L)

/-- The factor of `cap_product_le_max`. -/
noncomputable def rho (L : Letters) : ℝ :=
  max ((L.p - L.s) / L.s) ((L.p - L.s) * L.lam / (L.p - L.s + L.s * L.dlt + L.p * L.gee))

/-- The upper bound of `M·W / M·w`. -/
noncomputable def most (L : Letters) : ℝ := 1 - L.t + L.k * ((1 + rho L - L.q) / L.p)

/-- The signs of the numbers. -/
structure Signs (L : Letters) : Prop where
  J0 : 0 < L.r * L.s + L.q
  I0 : 0 ≤ L.q - L.r * L.k
  KI : 0 ≤ gg L - L.r * (L.k - L.t + (1 - L.dlt))
  G0 : 0 < gg L
  C0 : 0 < den L
  H1 : top L < 1
  B0 : 0 < base L
  c0 : 0 < L.c
  c1 : 1 - L.s ≤ L.c
  k0 : 0 < L.k
  S0 : 0 < L.sk
  κ0 : 0 < kap L
  /-- The lower bound `F₀` is less than `H`. -/
  FH : start L < top L
  κp : (1 - L.p) * kap L = 1 - L.s

/-- `(r s + q) B`. -/
theorem base_mul (J0 : 0 < L.r * L.s + L.q) : (L.r * L.s + L.q) * base L =
    (L.q - L.r * L.k) * (1 - L.s) + L.r * L.s * (L.q - L.t) + L.q * (L.r * L.k - L.t) := by
  have e : (L.r * L.s + L.q) * top L = gg L := mul_div_cancel₀ _ J0.ne'
  unfold base
  rw [mul_sub, mul_left_comm, e]
  unfold gg Letters.K Letters.sk
  ring

/-- The difference that compares `start` with `top`. -/
theorem den_sub (L : Letters) : den L - L.dlt * (L.r * L.s + L.q) =
    (L.s + L.q - 1) * (L.q - L.r * L.k) + L.r * (L.p - L.s) * (L.q - L.t) := by
  unfold den gg; ring

theorem signs (S : Shape L) (hT : L.d1 * L.b32 ≤ (1 + L.b13 - L.d1) * L.b31) : Signs L := by
  have P := S.pos
  have T := S.ratios
  have q0 : 0 < L.q := T.t0.trans T.tq
  have r0 : 0 < L.r := T.h0.trans T.hr
  have s1 : L.s < 1 := T.sp.trans T.p1
  have p0 : 0 < L.p := T.s0.trans T.sp
  have k0 : 0 < L.k := T.t0.trans T.tk
  have δ1 := dlt_le S
  have q1 := sub_pos.2 T.q1
  have hk : L.k ≤ L.q - (1 - L.dlt) := by
    have e : L.q - (1 - L.dlt) = (1 + L.b13 - L.d1) / L.d1 := by
      have := P.d1.ne'
      unfold Letters.q Letters.dlt; field_simp; ring
    rw [e]; unfold Letters.k
    rw [div_le_div_iff₀ P.b31 P.d1]; linarith
  have rk : L.r * L.k ≤ L.k := mul_le_of_le_one_left k0.le T.r1.le
  have rt : 0 < L.r * L.k - L.t := by
    have := mul_pos k0 (sub_pos.2 T.hr)
    linarith [T.hk]
  have J0 : 0 < L.r * L.s + L.q := add_pos (mul_pos r0 T.s0) q0
  have I0 : 0 ≤ L.q - L.r * L.k := by linarith
  have G0 : 0 < gg L := by unfold gg; linarith [mul_pos r0 q1]
  have KI : 0 ≤ gg L - L.r * (L.k - L.t + (1 - L.dlt)) := by
    unfold gg
    linarith [mul_nonneg q0.le (sub_pos.2 T.r1).le, mul_nonneg r0.le q1.le, mul_pos r0 T.t0, mul_nonneg r0.le (sub_nonneg.2 hk)]
  have tq := sub_pos.2 T.tq
  have C0 : 0 < den L := by
    unfold den
    have a1 := mul_pos q0 (k0.trans_le hk)
    have a2 := mul_pos (mul_pos r0 p0) tq
    have a3 := mul_pos (mul_pos r0 k0) q1
    have a4 := mul_nonneg T.s0.le KI
    linarith
  refine ⟨J0, I0, KI, G0, C0, ?_, ?_, ?_, ?_, k0, add_pos T.s0 k0, div_pos (sub_pos.2 s1) (sub_pos.2 T.p1), ?_, ?_⟩
  · unfold top
    rw [div_lt_one J0]; unfold gg
    linarith [mul_pos r0 (show 0 < L.s + L.q - 1 by linarith [T.st])]
  · refine pos_of_mul_pos_right ?_ J0.le
    rw [base_mul J0]
    linarith [mul_nonneg I0 (sub_pos.2 s1).le, mul_pos (mul_pos r0 T.s0) tq, mul_pos q0 rt]
  · unfold Letters.c; linarith [mul_pos T.s0 r0]
  · unfold Letters.c; linarith [mul_pos T.s0 r0]
  · unfold start top
    rw [div_lt_div_iff₀ C0 J0, mul_assoc]
    refine mul_lt_mul_of_pos_left (sub_pos.1 ?_) G0
    rw [den_sub]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [T.st]) I0) (mul_pos (mul_pos r0 (sub_pos.2 T.sp)) tq)
  · exact mul_div_cancel₀ _ (sub_pos.2 T.p1).ne'

/-! ### The rows -/

/-- **The cap `4` and the edge `12`.** `W·(m - l)` is not negative. -/
theorem cap_four_edge_row (S : Shape L) (R : Rows30 L) : 0 ≤ L.dot L.uW (-1, 1, 0) := by
  have P := S.pos
  have k := R.p321.capAgainstBase (show L.d2 ≤ L.b21 from S.h21.le)
  rw [h_swap, show perm132 5 = 5 by decide, h_rot, h_rot, show perm231 (perm231 5) = 4 by decide, h_four P] at k
  have := mul_nonneg k P.om.le
  rwa [div_mul_cancel₀ _ P.om.ne'] at this

/-- The cap `5` and the edge `32`: `L·(w - m)` is not negative. -/
theorem cap_five_edge_row (S : Shape L) (R : Rows30 L) : 0 ≤ L.dot L.uL vy := by
  have P := S.pos
  have k := R.p132.capAgainstBase (show L.d3 ≤ L.b32 from S.h32.le)
  rw [h_swap, show perm132 5 = 5 by decide, h_five P] at k
  have := mul_nonneg k P.lam.le
  rwa [div_mul_cancel₀ _ P.lam.ne'] at this

/-- **The product along the edge `w`.** The parts of the edges to the caps `5` and `4` perpendicular to `w` have no acute angle. -/
theorem product_along_third_edge (M : Model x L) (S : Shape L) (hN : ¬ IsLocallyRupert (univ.image x)) :
    L.dot L.uL L.uW * L.g33 ≤ L.dot L.uL vw * L.dot L.uW vw := by
  have P := S.pos
  have k := (tricappedTwoSignsHubEdge3 x _ _ _ _ _ _ _ _ _ M.solid M.k1 M.k2 M.k3 S.d2 S.d3.le S.h12 S.h13
    S.h23 hN).2
  have D : 0 < L.D3 := zero_lt_one.trans S.D3
  have e4 : U x L.b31 L.b32 (-L.d3) = L.D3 • (x 4 - x 0) := by
    have k := M.k3
    unfold IsCapWithNumbers at k
    unfold U Letters.D3
    linear_combination (norm := module) k
  have a1 : ⟪x 5 - x 0, x 3 - x 0⟫ * L.lam = L.dot L.uL vw := by
    have h := M.height 0 0 1 5
    rw [show U x 0 0 1 = x 3 - x 0 by simp [U], h_five P, real_inner_comm] at h
    rw [h, div_mul_cancel₀ _ P.lam.ne']; rfl
  have a2 : ⟪x 4 - x 0, x 3 - x 0⟫ * L.om = L.dot L.uW vw := by
    have h := M.height 0 0 1 4
    rw [show U x 0 0 1 = x 3 - x 0 by simp [U], h_four P, real_inner_comm] at h
    rw [h, div_mul_cancel₀ _ P.om.ne']; rfl
  have a3 : ⟪x 5 - x 0, x 4 - x 0⟫ * L.om * L.lam = L.dot L.uL L.uW := by
    have h := M.height L.b31 L.b32 (-L.d3) 5
    rw [e4, real_inner_smul_left, h_five P, real_inner_comm, eq_div_iff P.lam.ne'] at h
    have b := P.b31.ne'
    have e : L.dot L.uL (L.b31, L.b32, -L.d3) = L.b31 * L.dot L.uL L.uW := by
      have hk : L.b31 * L.k = L.b32 := mul_div_cancel₀ _ b
      have ht : L.b31 * L.t = L.d3 := mul_div_cancel₀ _ b
      rw [← hk, ← ht]; simp only [Letters.dot, Letters.uW]; ring
    rw [e] at h
    have ho : L.b31 * L.om = L.D3 := mul_div_cancel₀ _ b
    refine mul_left_cancel₀ b ?_
    rw [← h, ← ho]; ring
  rw [← M.g33] at k
  have j := mul_le_mul_of_nonneg_left k (mul_pos P.om P.lam).le
  rw [← a1, ← a2, ← a3]
  linear_combination j

/-! ### The lower bounds -/

/-- What is used about the inner products: `F = w·(w - m)`, `z = w·(l - s m - (1 - s) w)`, `Z = W·w` and `Wp = W·(l - p m - (1 - p) w)`. -/
structure Bounds (L : Letters) : Prop where
  n0 : 0 < L.g33
  z0 : 0 ≤ L.dot vw L.vn
  /-- `F₀ w·w ≤ F`. -/
  F0 : start L * L.g33 ≤ L.dot vw vy
  /-- `B w·w ≤ Z`. -/
  Z0 : base L * L.g33 ≤ L.dot L.uW vw
  /-- `((p - s) F + z) Z ≤ w·w Wp`. -/
  quad : ((L.p - L.s) * L.dot vw vy + L.dot vw L.vn) * L.dot L.uW vw ≤ L.g33 * L.dot L.uW (1, -L.p, -(1 - L.p))
  edge : 0 ≤ L.dot L.uW (-1, 1, 0)

theorem bounds (M : Model x L) (S : Shape L) (hT : L.d1 * L.b32 ≤ (1 + L.b13 - L.d1) * L.b31) (hN : ¬ IsLocallyRupert (univ.image x)) :
    Bounds L := by
  have R := rows30 M hN
  have T := S.ratios
  have C := capRows M S hN
  have G := signs S hT
  have r0 : 0 < L.r := T.h0.trans T.hr
  have n0 : 0 < L.g33 := by
    have e : L.dot vw vw = L.g33 := by simp [Letters.dot, vw]
    exact e ▸ C.ww
  have V := corner_row M S hN
  have Wp : 0 ≤ L.dot L.uW (1, -L.p, -(1 - L.p)) := (quadW S R T.sp.le le_rfl).2.1
  refine ⟨n0, C.Aw, ?_, ?_, ?_, cap_four_edge_row S R⟩
  · unfold start
    rw [div_mul_eq_mul_div, div_le_iff₀ G.C0]
    have i : den L * L.dot vw vy - (gg L - L.r * (L.k - L.t + (1 - L.dlt))) * L.dot vw L.vn - gg L * L.dlt * L.g33 =
        (L.dot L.uL (ridge L) - L.lam * L.dot vw (ridge L)) + L.r * L.dot L.uW (1, -L.p, -(1 - L.p)) +
          (L.q - L.r * L.k) * L.dot L.uL vy := by
      rw [lam_eq S]
      simp only [den, gg, Letters.E, Letters.dot, Letters.uL, Letters.uW, Letters.vn, ridge, vw, vy]; ring
    linarith [(ridge_rows S R).1, mul_nonneg r0.le Wp, mul_nonneg G.I0 (cap_five_edge_row S R), mul_nonneg G.KI C.Aw]
  · refine le_of_mul_le_mul_left ?_ G.J0
    have i : (L.r * L.s + L.q) * L.dot L.uW vw =
        ((L.q - L.r * L.k) * (1 - L.s) + L.r * L.s * (L.q - L.t) + L.q * (L.r * L.k - L.t)) * L.g33 + L.sk * L.dot vw (ridge L) +
          (L.q - L.r * L.k) * L.dot vw L.vn := by
      simp only [Letters.sk, Letters.dot, Letters.uW, Letters.vn, ridge, vw]; ring
    rw [← mul_assoc, base_mul G.J0, i]
    linarith [mul_nonneg G.S0.le V, mul_nonneg G.I0 C.Aw]
  · have k := product_along_third_edge M S hN
    have i1 : L.dot L.uW (1, -L.p, -(1 - L.p)) = (L.p + L.q - 1) * L.dot L.uW vw - L.dot L.uL L.uW := by
      simp only [Letters.dot, Letters.uW, Letters.uL, vw]; ring
    have i2 : L.dot L.uL vw = (L.p + L.q - 1) * L.g33 - ((L.p - L.s) * L.dot vw vy + L.dot vw L.vn) := by
      simp only [Letters.dot, Letters.uL, Letters.vn, vw, vy]; ring
    rw [i2] at k; rw [i1]
    linear_combination k

/-- The elimination of `W·l` and `W·m`. -/
theorem split (L : Letters) : (1 - L.p) * (L.dot L.uM L.uW - L.c * L.dot L.uW vw) =
    (1 - L.s) * L.dot L.uW (1, -L.p, -(1 - L.p)) + (L.p - L.s) * L.dot L.uW (-1, 1, 0) := by
  simp only [Letters.c, Letters.dot, Letters.uM, Letters.uW, vw]; ring

/-- **The cap `4` and the chord.** -/
theorem cap_four_chord_lower (M : Model x L) (S : Shape L) (hT : L.d1 * L.b32 ≤ (1 + L.b13 - L.d1) * L.b31)
    (hN : ¬ IsLocallyRupert (univ.image x)) :
    (L.p - L.s) * start L * L.dot L.uW vw + base L * L.dot vw L.vn ≤ L.dot L.uW (1, -L.p, -(1 - L.p)) := by
  have E := bounds M S hT hN
  have a0 := sub_pos.2 S.ratios.sp
  have Z0 := (mul_pos (signs S hT).B0 E.n0).le.trans E.Z0
  refine le_of_mul_le_mul_left ?_ E.n0
  linear_combination E.quad + mul_nonneg (mul_nonneg a0.le (sub_nonneg.2 E.F0)) Z0 + mul_nonneg E.z0 (sub_nonneg.2 E.Z0)

/-- **The product of the caps `6` and `4`.** -/
theorem cap_four_cap_six_lower (M : Model x L) (S : Shape L) (hT : L.d1 * L.b32 ≤ (1 + L.b13 - L.d1) * L.b31)
    (hN : ¬ IsLocallyRupert (univ.image x)) :
    (L.c + kap L * (L.p - L.s) * start L) * L.dot L.uW vw + kap L * base L * L.dot vw L.vn ≤ L.dot L.uM L.uW := by
  have E := bounds M S hT hN
  have T := S.ratios
  have a0 := sub_pos.2 T.sp
  have s1 : 0 < 1 - L.s := by linarith [T.p1]
  refine le_of_mul_le_mul_left ?_ (sub_pos.2 T.p1)
  linear_combination mul_le_mul_of_nonneg_left (cap_four_chord_lower M S hT hN) s1.le + mul_nonneg a0.le E.edge - split L +
    ((L.p - L.s) * start L * L.dot L.uW vw + base L * L.dot vw L.vn) * (signs S hT).κp

/-- The height of the cap `6` along `w`. -/
theorem cap_six_along (L : Letters) : L.dot L.uM vw = L.dot vw L.vn + L.c * L.g33 := by
  simp only [Letters.dot, Letters.uM, Letters.vn, Letters.c, vw]; ring

/-- **Algebra of the lower bound.** Here `f = F / w·w`, `z`, `Z` and `y` are divided by `w·w` too. -/
theorem least_mul_le_aux {s p c a κ K S H B f0 f z Z y : ℝ} (a0 : 0 ≤ a) (ea : a = p - s) (p1 : p < 1) (c0 : 0 < c) (c1 : 1 - s ≤ c)
    (s1 : s < 1) (κ0 : 0 < κ) (κp : (1 - p) * κ = 1 - s) (S0 : 0 ≤ S) (eB : B = K - S * H) (B0 : 0 < B) (H1 : H < 1) (f00 : 0 ≤ f0)
    (F0 : f0 ≤ f) (z0 : 0 ≤ z) (eZ : Z = K - S * f + z) (ZB : B ≤ Z) (hy : (c + κ * (a * f + z)) * Z ≤ y) (h : f0 ≤ H) :
    min ((1 + κ * a * f0 / c) * (K - S * f0)) ((1 + κ * a * H / c) * B) * (c + z) ≤ y := by
  have p0 := sub_pos.2 p1
  set ν := κ * a / c with hν
  have ν0 : 0 ≤ ν := div_nonneg (mul_nonneg κ0.le a0) c0.le
  have eν : c * ν = κ * a := mul_div_cancel₀ _ c0.ne'
  have r1 : ∀ v, 1 + κ * a * v / c = 1 + ν * v := fun v => by rw [hν]; ring
  rw [r1, r1]
  -- the fraction
  have frac : ∀ v, 0 ≤ v → v ≤ 1 → (1 + ν * v) * (c + z) ≤ c + κ * (a * v + z) := by
    intro v v0 v1
    have h1 : 0 ≤ (1 - p) * c * (κ - 1 - ν * v) := by
      have e : (1 - p) * c * (κ - 1 - ν * v) = a * (c - (1 - s) * v) := by
        rw [ea] at eν ⊢
        linear_combination (c - (p - s) * v) * κp - (1 - p) * v * eν
      rw [e]
      exact mul_nonneg a0 (by linarith [mul_le_mul_of_nonneg_left v1 (sub_pos.2 s1).le])
    have h2 : 0 ≤ κ - 1 - ν * v := nonneg_of_mul_nonneg_right h1 (mul_pos p0 c0)
    linear_combination mul_nonneg z0 h2 + v * eν
  have cz : 0 < c + z := add_pos_of_pos_of_nonneg c0 z0
  have f0' := f00.trans F0
  rcases le_total f H with fH | Hf
  · have g1 := frac f f0' (fH.trans H1.le)
    have Q0 : 0 ≤ K - S * f := by linarith [mul_le_mul_of_nonneg_left fH S0]
    have n0 : 0 ≤ c + κ * (a * f + z) := by
      have := mul_nonneg κ0.le (add_nonneg (mul_nonneg a0 f0') z0); linarith
    have concave : min ((1 + ν * f0) * (K - S * f0)) ((1 + ν * H) * B) ≤ (1 + ν * f) * (K - S * f) := by
      have m1 := min_le_left ((1 + ν * f0) * (K - S * f0)) ((1 + ν * H) * B)
      have m2 := min_le_right ((1 + ν * f0) * (K - S * f0)) ((1 + ν * H) * B)
      rcases eq_or_lt_of_le h with e | lt
      · have e' : f = f0 := le_antisymm (fH.trans e.ge) F0
        rw [e']; exact m1
      rw [eB] at m1 m2 ⊢
      refine le_of_mul_le_mul_left ?_ (sub_pos.2 lt)
      have u1 := sub_nonneg.2 fH
      have u2 := sub_nonneg.2 F0
      linear_combination mul_le_mul_of_nonneg_left m1 u1 + mul_le_mul_of_nonneg_left m2 u2 +
        mul_nonneg (mul_nonneg (mul_nonneg ν0 S0) (mul_nonneg u2 u1)) (sub_pos.2 lt).le
    calc _ ≤ (1 + ν * f) * (K - S * f) * (c + z) := mul_le_mul_of_nonneg_right concave cz.le
      _ = (1 + ν * f) * (c + z) * (K - S * f) := by ring
      _ ≤ (c + κ * (a * f + z)) * (K - S * f) := mul_le_mul_of_nonneg_right g1 Q0
      _ ≤ (c + κ * (a * f + z)) * Z := mul_le_mul_of_nonneg_left (by linarith) n0
      _ ≤ y := hy
  · have H0 := f00.trans h
    have g1 := frac H H0 H1.le
    have n0 : 0 ≤ c + κ * (a * H + z) := by
      have := mul_nonneg κ0.le (add_nonneg (mul_nonneg a0 H0) z0); linarith
    calc _ ≤ (1 + ν * H) * B * (c + z) := mul_le_mul_of_nonneg_right (min_le_right _ _) cz.le
      _ = (1 + ν * H) * (c + z) * B := by ring
      _ ≤ (c + κ * (a * H + z)) * B := mul_le_mul_of_nonneg_right g1 B0.le
      _ ≤ (c + κ * (a * H + z)) * Z := mul_le_mul_of_nonneg_left ZB n0
      _ ≤ (c + κ * (a * f + z)) * Z := by
        refine mul_le_mul_of_nonneg_right ?_ (B0.le.trans ZB)
        linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left Hf a0) κ0.le]
      _ ≤ y := hy

/-- **The lower bound as a multiple of `M·w`.** -/
theorem least_mul_le (M : Model x L) (S : Shape L) (hT : L.d1 * L.b32 ≤ (1 + L.b13 - L.d1) * L.b31)
    (hN : ¬ IsLocallyRupert (univ.image x)) : least L * L.dot L.uM vw ≤ L.dot L.uM L.uW := by
  unfold least
  have E := bounds M S hT hN
  have G := signs S hT
  have T := S.ratios
  have a0 := sub_pos.2 T.sp
  have n := E.n0.ne'
  have quad : (L.c * L.g33 + kap L * ((L.p - L.s) * L.dot vw vy + L.dot vw L.vn)) * L.dot L.uW vw ≤ L.g33 * L.dot L.uM L.uW := by
    refine le_of_mul_le_mul_left ?_ (sub_pos.2 T.p1)
    linear_combination mul_le_mul_of_nonneg_left E.quad (show 0 ≤ 1 - L.s by linarith [T.p1, T.sp]) +
      mul_nonneg (mul_nonneg a0.le E.n0.le) E.edge - L.g33 * split L +
      ((L.p - L.s) * L.dot vw vy + L.dot vw L.vn) * L.dot L.uW vw * G.κp
  have k := least_mul_le_aux (s := L.s) (p := L.p) (c := L.c) (κ := kap L) (K := L.K) (S := L.sk) (H := top L) (B := base L)
    (f0 := start L) (f := L.dot vw vy / L.g33) (z := L.dot vw L.vn / L.g33) (Z := L.dot L.uW vw / L.g33)
    (y := L.dot L.uM L.uW / L.g33) a0.le rfl T.p1 G.c0 G.c1 (T.sp.trans T.p1) G.κ0 G.κp G.S0.le rfl G.B0 G.H1
    (div_nonneg (mul_pos G.G0 (dlt_pos S)).le G.C0.le) ((le_div_iff₀ E.n0).2 E.F0) (div_nonneg E.z0 E.n0.le)
    (by
      have e : L.dot L.uW vw = L.K * L.g33 - L.sk * L.dot vw vy + L.dot vw L.vn := by
        simp only [Letters.dot, Letters.uW, Letters.vn, Letters.K, Letters.sk, vw, vy]; ring
      rw [e]; field_simp)
    ((le_div_iff₀ E.n0).2 E.Z0)
    (by
      rw [le_div_iff₀ E.n0]
      refine le_of_mul_le_mul_left ?_ E.n0
      refine le_trans (le_of_eq ?_) quad
      field_simp) G.FH.le
  have j := mul_le_mul_of_nonneg_right k E.n0.le
  rw [div_mul_cancel₀ _ n] at j
  have e : (L.c + L.dot vw L.vn / L.g33) * L.g33 = L.dot L.uM vw := by
    rw [cap_six_along, add_mul, div_mul_cancel₀ _ n]; ring
  rw [← e, ← mul_assoc]
  exact j

/-! ### The upper bound, and the inequalities for the numbers -/

/-- **The upper bound as a multiple of `M·w`.** -/
theorem cap_four_cap_six_upper (M : Model x L) (S : Shape L) (hN : ¬ IsLocallyRupert (univ.image x)) :
    L.dot L.uM L.uW ≤ most L * L.dot L.uM vw := by
  have T := S.ratios
  have C := capRows M S hN
  have p0 : 0 < L.p := T.s0.trans T.sp
  have k0 : 0 < L.k := T.t0.trans T.tk
  have ρ0 : 0 ≤ rho L := (div_nonneg (sub_pos.2 T.sp).le T.s0.le).trans (le_max_left _ _)
  have h1 : L.dot L.uM L.uL ≤ rho L * L.dot L.uM (1, 0, 0) := cap_product_le_max M S hN
  have e1 : L.dot L.uM (-1, 0, 1) = L.dot L.uM vw - L.dot L.uM (1, 0, 0) := by simp only [Letters.dot, vw]; ring
  have e2 : L.dot L.uM L.uL = L.p * L.dot L.uM (0, 1, 0) + L.q * L.dot L.uM vw - L.dot L.uM (1, 0, 0) := by
    simp only [Letters.dot, Letters.uL, vw]; ring
  have e3 : L.dot L.uM L.uW = L.dot L.uM (1, 0, 0) + L.k * L.dot L.uM (0, 1, 0) - L.t * L.dot L.uM vw := by
    simp only [Letters.dot, Letters.uW, vw]; ring
  have h2 := e1 ▸ C.Mwl
  have h3 : L.dot L.uM (0, 1, 0) ≤ (1 + rho L - L.q) / L.p * L.dot L.uM vw := by
    rw [div_mul_eq_mul_div, le_div_iff₀ p0]
    linear_combination h1 - e2 + mul_nonneg (show 0 ≤ 1 + rho L by linarith) h2
  rw [e3]; unfold most
  linear_combination h2 + mul_le_mul_of_nonneg_left h3 k0.le

/-- **An inequality for the numbers of the caps.** The solid is not locally Rupert. -/
theorem least_le (M : Model x L) (S : Shape L) (hT : L.d1 * L.b32 ≤ (1 + L.b13 - L.d1) * L.b31)
    (hN : ¬ IsLocallyRupert (univ.image x)) : least L ≤ most L :=
  le_of_mul_le_mul_right ((least_mul_le M S hT hN).trans (cap_four_cap_six_upper M S hN)) (capRows M S hN).Mw

/-- A weaker inequality with one term. -/
theorem weak_le (M : Model x L) (S : Shape L) (hT : L.d1 * L.b32 ≤ (1 + L.b13 - L.d1) * L.b31)
    (hN : ¬ IsLocallyRupert (univ.image x)) : factor L (start L) * base L ≤ most L := by
  have G := signs S hT
  have ν0 : 0 ≤ kap L * (L.p - L.s) := mul_nonneg G.κ0.le (sub_pos.2 S.ratios.sp).le
  have f0 : 0 ≤ start L := div_nonneg (mul_pos G.G0 (dlt_pos S)).le G.C0.le
  have g0 : 0 ≤ factor L (start L) := add_nonneg zero_le_one (div_nonneg (mul_nonneg ν0 f0) G.c0.le)
  refine le_trans (le_min (mul_le_mul_of_nonneg_left ?_ g0) (mul_le_mul_of_nonneg_right ?_ G.B0.le)) (least_le M S hT hN)
  · exact sub_le_sub_left (mul_le_mul_of_nonneg_left G.FH.le G.S0.le) _
  · exact add_le_add_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left G.FH.le ν0) G.c0.le) _

/-! ### Examples -/

/-- The conditions on the numbers, and the inequality `least_le`, can be satisfied. -/
example : let L : Letters := ⟨11 / 10, 77 / 100, 209 / 200, 2, 4, 8 / 5, 2, 10 / 3, 8 / 3, 1, 1, 1, 0, 0, 0⟩
    Shape L ∧ L.d1 * L.b32 ≤ (1 + L.b13 - L.d1) * L.b31 ∧ least L ≤ most L := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    norm_num [Letters.D1, Letters.D2, Letters.D3, least, most, rho, factor, kap, start, den, base, top, gg, Letters.K, Letters.sk, Letters.c,
      Letters.dlt, Letters.gee, Letters.lam, Letters.p, Letters.q, Letters.r, Letters.s, Letters.t, Letters.k]

/-- The inequality `least_le` does not follow from the conditions on the numbers: with these numbers every solid is locally Rupert. -/
example : let L : Letters := ⟨10 / 9, 19 / 18, 1, 2, 40 / 11, 9 / 5, 5, 10, 20 / 3, 1, 1, 1, 0, 0, 0⟩
    Shape L ∧ L.d1 * L.b32 ≤ (1 + L.b13 - L.d1) * L.b31 ∧ most L < least L := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    norm_num [Letters.D1, Letters.D2, Letters.D3, least, most, rho, factor, kap, start, den, base, top, gg, Letters.K, Letters.sk, Letters.c,
      Letters.dlt, Letters.gee, Letters.lam, Letters.p, Letters.q, Letters.r, Letters.s, Letters.t, Letters.k]

end MinimalityExtra.TricappedLowerBoundAtOneView
