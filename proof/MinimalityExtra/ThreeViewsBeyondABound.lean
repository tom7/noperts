module

public import MinimalityExtra
public import MinimalityExtra.BipyramidSweepRows
public import MinimalityExtra.OneLabelViews
public import MinimalityExtra.ReciprocalViews
public import MinimalityExtra.ThreeViewsOfQuadrilaterals
public import MinimalityExtra.PairsOfQuadrilateralViews
public import MinimalityExtra.PentagonalBipyramid.Statements3

/-!
# A bipyramid over a pentagon: three views that cancel, with a far view of one outline

The vertices `x 0, …, x 6` are `A B C D E P Q`: the pentagon `ABCDE` and the apices `P`, `Q`. With `D` as origin, `p = P - D`, `e = E - D`, `g = Q - D`.

- `apcq`: the outline `A P C Q` at a view `e - X p - Z g`: a direction of the cone of the diagonal `AC` rises.
- `bpdq`: the outline `B P D Q` in the views next to `s g - e`: a direction of the cone of the diagonal `BD` rises.
- `three_views`: the theorem for one solid.

Proof of `BipyramidWithViewBeyondBoundLocally`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace ViewsBeyondABound

open Minimality.TricappedViews (on off off')
open StoppedWall (Ring outline_of ringFaces)
open SweepThroughAFace (view inner_view small limit injective continuous_view view_pos view_neg ne_zero_of_pos)
open SweepThroughAFace (ValuesAnyG)
open ThreeViews (InCone rises_front)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k s R H s0 G u N v : ℝ}

/-- The values of the face normals on a view, with the numbers `H`, `s0`, `G`, `N` given by their equations. -/
private theorem values (W : Ring x U V a b m i d f J c k) (es : s * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k)
    (e1 : J * H + c * s0 + k = 1) (e2 : i * H - d * s0 + f = 1)
    (hG : G * (b * f - d * m) = b * (1 - i) - d * (a - 1)) (hN : N * (i * b - d) = b * (1 - f) + d * (m - a)) :
    ∃ R : ℝ, 1 < R ∧ ValuesAnyG x U V a b m i d f J c k s R H s0 G N := by
  obtain ⟨-, -, -, -, i0, -, -, -⟩ := W.pos
  have c0 := W.c0
  have d0 := W.d0
  have J0 : 0 < J := i0.trans W.iJ
  obtain ⟨R, H', s0', R1, -, A2, B2, Vs⟩ := RingEdgeViews.values W es hG hN
  have D0 : 0 < J * d + i * c := add_pos (mul_pos J0 d0) (mul_pos i0 c0)
  have eH : H' = H := by
    have h : (J * d + i * c) * (H' - H) = 0 := by linear_combination d * A2 - d * e1 + c * B2 - c * e2
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left D0.ne')
  have es0 : s0' = s0 := by
    have h : c * (s0' - s0) = 0 := by linear_combination A2 - e1 - J * eH
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left c0.ne')
  subst eH es0
  exact ⟨R, R1, Vs⟩

/-- The outline `0 5 2 6` at a view `e - X p - Z g` with `b (X + Z) ≥ 1 + m`: a direction of the cone of the diagonal `02` rises. -/
private theorem apcq (W : Ring x U V a b m i d f J c k) (Vs : ValuesAnyG x U V a b m i d f J c k s R H s0 G N) (hu : u * b = m * G + 1 - a)
    (hv : v * b = N + m - a) (Δ : b * (J + k - 1) < c * (a - 1 - m)) {X Z : ℝ} (hM : 0 < J + k - 1 + c * (X + Z)) (M : 1 + m ≤ b * (X + Z))
    (h0 : R * (-X) + s * 1 + -Z < 0) (h1 : -X + u * 1 + G * -Z < 0) (h2 : 0 < -(m / b) * 1 - -Z)
    (h4 : 0 < -X + 1 + (1 - J - c) / k * -Z) (h5 : H * -X + s0 * 1 + -Z < 0) (h6 : N * -X + v * 1 + -Z < 0)
    (h7 : 0 < - -X - 1 / b) (h9 : 0 < (1 - c - k) / J * -X + 1 + -Z) {dir : ℝ³}
    (cn : InCone (x 0) (x 2) (x 5) (x 6) dir) (dir0 : dir ≠ 0) : RisesInView x (view x (-X) 1 (-Z)) dir := by
  obtain ⟨a0, b0, m0, k0, i0, -, -, -⟩ := W.pos
  have c0 := W.c0
  have eu : (m * G + 1 - a) / b = u := by rw [← hu]; field_simp
  have ev : (N + m - a) / b = v := by rw [← hv]; field_simp
  have ho : HasOutline x (view x (-X) 1 (-Z)) ![0, 5, 2, 6] := by
    have p2 := view_pos (vp := -X) Vs.u2 h2
    refine outline_of W (ne_zero_of_pos p2) _ ![4, 2, 7, 9] ![0, 1, 6, 5] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
    · fin_cases j
      exacts [view_pos Vs.u4 h4, p2, view_pos Vs.v2 h7, view_pos Vs.v4 h9]
    · fin_cases j
      exacts [view_neg Vs.u0 h0, view_neg Vs.u1 (by rw [eu]; exact h1), view_neg Vs.v1 (by rw [ev]; exact h6), view_neg Vs.v0 h5]
  -- where the diagonals cross
  obtain ⟨N1, hN1⟩ : ∃ t, t = J + k - 1 + c * (X + Z) := ⟨_, rfl⟩
  obtain ⟨N2, hN2⟩ : ∃ t, t = (a + b * (X + Z) - 1 - m) / a := ⟨_, rfl⟩
  have N10 : 0 < N1 := hN1 ▸ hM
  have N20 : 0 < N2 := hN2 ▸ div_pos (by linarith) a0
  have D0 : 0 < N1 + N2 := add_pos N10 N20
  obtain ⟨lam, hl⟩ : ∃ t, t = N1 / (N1 + N2) := ⟨_, rfl⟩
  have lD : lam * (N1 + N2) = N1 := by rw [hl]; exact div_mul_cancel₀ _ D0.ne'
  have l0 : 0 < lam := hl ▸ div_pos N10 D0
  have l1 : lam < 1 := hl ▸ (div_lt_one D0).2 (by linarith)
  obtain ⟨t, ht⟩ : ∃ t, t = (1 - lam) * c - lam * (b / a) := ⟨_, rfl⟩
  have t0 : 0 ≤ t := by
    have e : t * (N1 + N2) = (c * (a - 1 - m) - b * (J + k - 1)) / a := by
      have e : t * (N1 + N2) = c * N2 - (b / a) * N1 := by
        rw [ht]; linear_combination (-(c + b / a)) * lD
      rw [e, hN1, hN2]; field_simp; ring
    have h : 0 < t * (N1 + N2) := e ▸ div_pos (by linarith) a0
    exact (pos_of_mul_pos_left h D0.le).le
  refine rises_front (lam := lam) (mu := (1 - lam) * k + lam * (m / a) + t * Z) (t := t) ho (by decide) l0 l1 t0 ?_ cn dir0
  show (1 - lam) • x 0 + lam • x 2 - ((1 - ((1 - lam) * k + lam * (m / a) + t * Z)) • x 5 + ((1 - lam) * k + lam * (m / a) + t * Z) • x 6) =
    t • view x (-X) 1 (-Z)
  have eA : x 0 = x 3 + (J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3)) := by rw [← W.hA]; module
  have eC : x 2 = x 3 + (a⁻¹ • (x 5 - x 3) - (b / a) • (x 4 - x 3) + (m / a) • (x 6 - x 3)) := by
    have : a⁻¹ • (x 5 - x 3) - (b / a) • (x 4 - x 3) + (m / a) • (x 6 - x 3) = x 2 - x 3 := by
      rw [W.hm, div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_sub, ← smul_add]
      have : a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) - b • (x 4 - x 3) + m • (x 6 - x 3) = a • (x 2 - x 3) := by module
      rw [this, inv_smul_smul₀ a0.ne']
    rw [this]; module
  have key : (1 - lam) * J + lam * a⁻¹ - 1 + ((1 - lam) * k + lam * (m / a) + t * Z) + t * X = 0 := by
    have e2 : N2 = 1 + (b / a) * (X + Z) - (1 + m) * a⁻¹ := by rw [hN2]; field_simp; ring
    have e3 : (1 - lam) * N1 - lam * N2 = 0 := by linear_combination (-1 : ℝ) * lD
    rw [ht]
    linear_combination e3 - (1 - lam) * hN1 + lam * e2
  rw [view, eA, eC]
  match_scalars <;> first | ring1 | linear_combination key | linear_combination (-1 : ℝ) * key | linear_combination (-1 : ℝ) * key + ht | linear_combination (-1 : ℝ) * ht

/-- The outline `1 5 3 6` at a view `α p - e + γ g`: a direction of the cone of the diagonal `13` rises. -/
private theorem bpdq (W : Ring x U V a b m i d f J c k) (Vs : ValuesAnyG x U V a b m i d f J c k s R H s0 G N) (hu : u * b = m * G + 1 - a)
    (hv : v * b = N + m - a) {α γ : ℝ} (S : 1 < i + f - d * (α + γ))
    (h0 : R * α + s * (-1) + γ < 0) (h1 : 0 < α + u * (-1) + G * γ) (h2 : 0 < -(m / b) * (-1) - γ) (h3 : -γ < 0)
    (h5 : H * α + s0 * (-1) + γ < 0) (h6 : 0 < N * α + v * (-1) + γ) (h7 : 0 < -α - (-1) / b) (h8 : -α < 0) {dir : ℝ³}
    (cn : InCone (x 1) (x 3) (x 5) (x 6) dir) (dir0 : dir ≠ 0) : RisesInView x (view x α (-1) γ) dir := by
  have d0 := W.d0
  have b0 := W.pos.2.1
  have eu : (m * G + 1 - a) / b = u := by rw [← hu]; field_simp
  have ev : (N + m - a) / b = v := by rw [← hv]; field_simp
  have ho : HasOutline x (view x α (-1) γ) ![1, 5, 3, 6] := by
    have p2 := view_pos (vp := α) Vs.u2 h2
    refine outline_of W (ne_zero_of_pos p2) _ ![1, 2, 7, 6] ![0, 3, 8, 5] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
    · fin_cases j
      exacts [view_pos Vs.u1 (by rw [eu]; exact h1), p2, view_pos Vs.v2 h7, view_pos Vs.v1 (by rw [ev]; exact h6)]
    · fin_cases j
      exacts [view_neg Vs.u0 h0, view_neg Vs.u3 h3, view_neg Vs.v3 h8, view_neg Vs.v0 h5]
  obtain ⟨S', hS⟩ : ∃ S', S' = i + f - d * (α + γ) := ⟨_, rfl⟩
  have S1 : 1 < S' := hS ▸ S
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 1 / S' := ⟨_, rfl⟩
  have κ0 : 0 < κ := hκ ▸ one_div_pos.2 (zero_lt_one.trans S1)
  have κ1 : κ < 1 := hκ ▸ (div_lt_one (zero_lt_one.trans S1)).2 S1
  have κS : κ * (i + f - d * (α + γ)) = 1 := by rw [← hS, hκ]; exact one_div_mul_cancel (zero_lt_one.trans S1).ne'
  refine rises_front (lam := 1 - κ) (mu := κ * (f - d * γ)) (t := κ * d) ho (by decide) (sub_pos.2 κ1) (by linarith)
    (mul_nonneg κ0.le d0.le) ?_ cn dir0
  show (1 - (1 - κ)) • x 1 + (1 - κ) • x 3 - ((1 - κ * (f - d * γ)) • x 5 + (κ * (f - d * γ)) • x 6) = (κ * d) • view x α (-1) γ
  have em : 1 - κ * (f - d * γ) = κ * (i - d * α) := by linear_combination (-1 : ℝ) * κS
  have eB : x 1 = x 3 + (i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3)) := by rw [← W.hB]; module
  rw [em, view, eB]
  have e3 : κ * (f - d * γ) = 1 - κ * (i - d * α) := by linear_combination κS
  rw [e3]
  have e4 : κ * f = 1 - κ * (i - d * α) + κ * d * γ := by linear_combination κS
  match_scalars <;> first | ring1 | linear_combination κS | linear_combination (-1 : ℝ) * κS

private theorem mix_neg {p q δ : ℝ} (hp : p ≤ 0) (hq : q < 0) (δ0 : 0 < δ) (δ1 : δ ≤ 1) : (1 - δ) * p + δ * q < 0 :=
  add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 δ1) hp) (mul_neg_of_pos_of_neg δ0 hq)

private theorem mix_pos {p q δ : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (δ0 : 0 < δ) (δ1 : δ ≤ 1) : 0 < (1 - δ) * p + δ * q :=
  add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 δ1) hp) (mul_pos δ0 hq)

/-- **The theorem** for one solid. -/
private theorem three_views (W : Ring x U V a b m i d f J c k) {X Z Wb q : ℝ}
    (es : s * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k) (e1 : J * H + c * s0 + k = 1) (e2 : i * H - d * s0 + f = 1)
    (hG : G * (b * f - d * m) = b * (1 - i) - d * (a - 1)) (hu : u * b = m * G + 1 - a)
    (hN : N * (i * b - d) = b * (1 - f) + d * (m - a)) (hv : v * b = N + m - a)
    (La : (1 - i) * k < (1 - J) * f) (mb : b * s < m) (vs : v < s) (Δ : b * (J + k - 1) < c * (a - 1 - m))
    (A0 : b * s0 ≤ H + m) (A4 : k + (1 - J - c) * m ≤ k * b) (A9 : 1 - c - k + J * m ≤ J * b)
    (xb : 1 < b * X) (zr : m < b * Z) (p5 : s0 < H * X + Z) (p1 : u < X + G * Z) (p6 : v < N * X + Z)
    (p4 : k * X + (1 - J - c) * Z < k) (p9 : (1 - c - k) * X + J * Z < J)
    (hW : Wb * b = 1 + m) (hq : q * c = 1 - J - k) (far : (Wb - s) * ((a - 1 - m) / b + q) < (X + Z - Wb) * (s - q)) :
    IsLocallyRupert (univ.image x) := by
  by_contra hL
  obtain ⟨a0, b0, m0, k0, i0, di, L0, -⟩ := W.pos
  have c0 := W.c0
  have d0 := W.d0
  have J0 : 0 < J := i0.trans W.iJ
  have bb : b ≠ 0 := b0.ne'
  have s00 : 0 < s := by
    have den : 0 < c * (1 - i) + d * (1 - J) :=
      add_pos (mul_pos c0 (by linarith [W.iJ, W.J1])) (mul_pos d0 (sub_pos.2 W.J1))
    exact pos_of_mul_pos_left (es ▸ sub_pos.2 La) den.le
  obtain ⟨R, R1, Vs⟩ := values W es e1 e2 hG hN
  have ss := Vs.ss
  have s01 := Vs.s01
  have G1 := Vs.G1
  have R0 : 0 < R := one_pos.trans R1
  have eR : c * s = (1 - J) * R - k := by
    obtain ⟨t, t0, h⟩ := Vs.u0
    have h1 : ⟪U 0, x 0 - x 5⟫ = 0 := on W.a0 0 5
    have e : x 0 - x 5 = view x J c k - view x 1 0 0 := by
      have e : x 0 - x 5 = (x 0 - x 3) - (x 5 - x 3) := by abel
      rw [e, W.hA]; unfold view; module
    rw [e, inner_sub_right, h, h] at h1
    have h2 : t * (R * J + s * c + k - R) = 0 := by linear_combination h1
    linear_combination (mul_eq_zero.1 h2).resolve_left t0.ne'
  -- the numbers `r = m / b` and `F`, `I`
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r * b = m := ⟨m / b, div_mul_cancel₀ _ bb⟩
  obtain ⟨X0, hX0⟩ : ∃ y : ℝ, y * b = 1 := ⟨b⁻¹, inv_mul_cancel₀ bb⟩
  have X00 : 0 < X0 := pos_of_mul_pos_left (hX0 ▸ one_pos) b0.le
  have er : m / b = r := by rw [← hr]; field_simp
  have eX : 1 / b = X0 := by rw [← hX0]; field_simp
  have r0 : 0 < r := pos_of_mul_pos_left (hr ▸ m0) b0.le
  have sr : s < r := lt_of_mul_lt_mul_right (a := b) (by linarith) b0.le
  have Xx : X0 < X := lt_of_mul_lt_mul_right (a := b) (by linarith) b0.le
  have rZ : r < Z := lt_of_mul_lt_mul_right (a := b) (by linarith) b0.le
  have X_0 : 0 < X := X00.trans Xx
  have Z0 : 0 < Z := r0.trans rZ
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = (1 - J - c) / k := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = (1 - c - k) / J := ⟨_, rfl⟩
  have kF : k * F = 1 - J - c := by rw [hF]; field_simp
  have JI : J * I = 1 - c - k := by rw [hI]; field_simp
  have P4 : X + F * Z < 1 := by
    refine lt_of_mul_lt_mul_left (a := k) ?_ k0.le
    have e : k * (X + F * Z) = k * X + (1 - J - c) * Z := by rw [← kF]; ring
    linarith
  have P9 : I * X + Z < 1 := by
    refine lt_of_mul_lt_mul_left (a := J) ?_ J0.le
    have e : J * (I * X + Z) = (1 - c - k) * X + J * Z := by rw [← JI]; ring
    linarith
  have W4 : X0 + F * r ≤ 1 := by
    refine le_of_mul_le_mul_left (a := k * b) ?_ (mul_pos k0 b0)
    have e : k * b * (X0 + F * r) = k * (X0 * b) + (k * F) * (r * b) := by ring
    rw [e, hX0, kF, hr]; linarith
  have W9 : I * X0 + r ≤ 1 := by
    refine le_of_mul_le_mul_left (a := J * b) ?_ (mul_pos J0 b0)
    have e : J * b * (I * X0 + r) = (J * I) * (X0 * b) + J * (r * b) := by ring
    rw [e, hX0, JI, hr]; linarith
  have W0 : s0 ≤ H * X0 + r := by
    refine le_of_mul_le_mul_left (a := b) ?_ b0
    have e : b * (H * X0 + r) = H * (X0 * b) + r * b := by ring
    rw [e, hX0, hr]; linarith
  have W1 : u - X0 - G * r < 0 := by
    have e : (u - X0 - G * r) * b = -a := by
      have e : (u - X0 - G * r) * b = u * b - X0 * b - G * (r * b) := by ring
      rw [e, hu, hX0, hr]; ring
    exact neg_of_mul_neg_left (by rw [e]; linarith) b0.le
  have W6 : v - N * X0 - r < 0 := by
    have e : (v - N * X0 - r) * b = -a := by
      have e : (v - N * X0 - r) * b = v * b - N * (X0 * b) - r * b := by ring
      rw [e, hv, hX0, hr]; ring
    exact neg_of_mul_neg_left (by rw [e]; linarith) b0.le
  have WX : X0 + r = Wb := by
    have h : (X0 + r - Wb) * b = 0 := by linear_combination hX0 + hr - hW
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right bb)
  -- the numbers `q` and `t`
  have qs : q < s := by
    have h : 0 < c * (s - q) := by
      have e : c * (s - q) = (1 - J) * (R - 1) := by linear_combination eR - hq
      exact e ▸ mul_pos (sub_pos.2 W.J1) (sub_pos.2 R1)
    exact sub_pos.1 (pos_of_mul_pos_right h c0.le)
  have sW : s < Wb := by linarith
  have Wq : 0 < Wb - q := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t * (Wb - q) = s - q := ⟨(s - q) / (Wb - q), div_mul_cancel₀ _ Wq.ne'⟩
  have t0 : 0 < t := pos_of_mul_pos_left (ht ▸ sub_pos.2 qs) Wq.le
  have t1 : t < 1 := lt_of_mul_lt_mul_right (a := Wb - q) (by linarith) Wq.le
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = a - 1 - m := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = c * τ - b * (J + k - 1) := ⟨_, rfl⟩
  have D0 : 0 < D := by rw [hD, hτ]; linarith
  have MW : Wb < X + Z := by linarith
  have hMc : ∀ M : ℝ, Wb ≤ M → 0 < J + k - 1 + c * M := fun M hM => by
    have h1 := mul_lt_mul_of_pos_left (qs.trans sW) c0
    have h2 := mul_le_mul_of_nonneg_left hM c0.le
    linarith
  have MWb : ∀ M : ℝ, Wb ≤ M → 1 + m ≤ b * M := fun M hM => by
    have h1 := mul_le_mul_of_nonneg_left hM b0.le
    linarith
  -- a view vanishes only if its coefficients along `e` and `p` do
  have neE : ∀ α β γ : ℝ, β ≠ 0 → view x α β γ ≠ 0 := by
    intro α β γ hβ h
    obtain ⟨t2, t20, h2⟩ := Vs.u2
    obtain ⟨t3, t30, h3⟩ := Vs.u3
    have z2 : t2 * (-(m / b) * β - γ) = 0 := by rw [← h2 α, h, inner_zero_right]
    have z3 : t3 * (-γ) = 0 := by rw [← h3 α β, h, inner_zero_right]
    have g0 : γ = 0 := neg_eq_zero.1 ((mul_eq_zero.1 z3).resolve_left t30.ne')
    have h4 := (mul_eq_zero.1 z2).resolve_left t20.ne'
    rw [g0, sub_zero] at h4
    exact hβ ((mul_eq_zero.1 h4).resolve_left (neg_ne_zero.2 (div_pos m0 b0).ne'))
  have neP : ∀ α β γ : ℝ, α ≠ 0 → view x α β γ ≠ 0 := by
    intro α β γ hα h
    obtain ⟨t8, t80, h8⟩ := Vs.v3
    have z8 : t8 * (-α) = 0 := by rw [← h8 α β γ, h, inner_zero_right]
    exact hα (neg_eq_zero.1 ((mul_eq_zero.1 z8).resolve_left t80.ne'))
  -- the views and the three directions
  obtain ⟨d1, hd1⟩ : ∃ z, z = view x (-(t * (X - X0))) 0 (-(t * (Z - r))) := ⟨_, rfl⟩
  obtain ⟨d2, hd2⟩ : ∃ z, z = view x (t * X0) (1 - t) (t * r - s) := ⟨_, rfl⟩
  obtain ⟨d3, hd3⟩ : ∃ z, z = view x (-(t * X)) (t - 1) (s - t * Z) := ⟨_, rfl⟩
  have tX : 0 < t * (X - X0) := mul_pos t0 (sub_pos.2 Xx)
  have tZ : 0 < t * (Z - r) := mul_pos t0 (sub_pos.2 rZ)
  -- `⟪v' - v, -T⟫ ≥ 0`
  have row1 : 0 ≤ ⟪view x 0 (-1) s, d1⟫ := by
    have cn : InCone (x 1) (x 3) (x 5) (x 6) d1 := by
      refine InCone.of_base (o := x 3) 0 (t * (X - X0) + t * (Z - r)) (t * (X - X0)) (t * (Z - r)) le_rfl (add_pos tX tZ).le tX.le tZ.le
        (by ring) ?_
      rw [hd1]; unfold view; module
    have d10 : d1 ≠ 0 := hd1 ▸ neP _ _ _ (neg_ne_zero.2 tX.ne')
    have c' : Continuous fun ε : ℝ => view x ε (-1) (s - 2 * R * ε) := continuous_view continuous_id continuous_const (by fun_prop)
    have Fs : F * s < 1 := by
      rcases le_or_gt F 0 with h | h
      · linarith [mul_nonpos_of_nonpos_of_nonneg h s00.le]
      · have h1 := mul_lt_mul_of_pos_left (sr.trans rZ) h
        linarith
    have Gs : 0 < -u + G * s := by
      have e : (-u + G * s) * b = a - 1 - G * (m - b * s) := by
        have e : (-u + G * s) * b = -(u * b) + G * s * b := by ring
        rw [e, hu]; ring
      have mbs : 0 < m - b * s := sub_pos.2 mb
      have h1 := mul_lt_of_lt_one_left mbs G1
      have h2 : m - b * s < a - 1 := by
        have h3 : c * (m - b * s) < c * (a - 1) := by
          have e : b * (J + k - 1) + b * (c * s) = b * ((1 - J) * (R - 1)) + b * 0 := by rw [eR]; ring
          have h4 := mul_pos b0 (mul_pos (sub_pos.2 W.J1) (sub_pos.2 R1))
          linarith
        exact lt_of_mul_lt_mul_left h3 c0.le
      exact pos_of_mul_pos_left (by rw [e]; linarith) b0.le
    have w0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(u * (-1) + ε + G * (s - 2 * R * ε)) * (-1) :=
      small (by fun_prop) (by simp only [mul_zero, sub_zero, add_zero]; linarith)
    have wS : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < i + f - d * (ε + (s - 2 * R * ε)) - 1 := by
      refine small (by fun_prop) ?_
      have H1 : H < 1 := by
        have h1 := mul_pos c0 (sub_pos.2 ss)
        have h2 : 0 < (1 - J) * (R - 1) := mul_pos (sub_pos.2 W.J1) (sub_pos.2 R1)
        have h3 := mul_pos c0 s00
        have h4 : 0 < J * (1 - H) := by
          have e : J * (1 - H) = (1 - J) * (R - 1) + c * (s0 - s) := by linear_combination -e1 + eR
          linarith
        exact sub_pos.1 (pos_of_mul_pos_right h4 J0.le)
      have h5 := mul_lt_mul_of_pos_left H1 i0
      have h6 := mul_lt_mul_of_pos_left ss d0
      simp only [mul_zero, sub_zero, zero_add]
      linarith
    have w2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < r - (s - 2 * R * ε) := small (by fun_prop) (by simp only [mul_zero, sub_zero]; linarith)
    have w3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < s - 2 * R * ε := small (by fun_prop) (by simpa only [mul_zero, sub_zero])
    have w4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < 1 - ε - F * (s - 2 * R * ε) := small (by fun_prop) (by simp only [mul_zero, sub_zero]; linarith)
    have w5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < s0 - H * ε - (s - 2 * R * ε) := small (by fun_prop) (by simp only [mul_zero, sub_zero]; linarith)
    have w6 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < N * ε - v + (s - 2 * R * ε) := small (by fun_prop) (by simp only [mul_zero, sub_zero]; linarith)
    have w7 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < X0 - ε := small (by fun_prop) (by simpa only [sub_zero])
    have w9 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < 1 - I * ε - (s - 2 * R * ε) := small (by fun_prop) (by simp only [mul_zero, sub_zero]; linarith)
    have ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ ⟪view x ε (-1) (s - 2 * R * ε), d1⟫ := by
      filter_upwards [w0, wS, w2, w3, w4, w5, w6, w7, w9, self_mem_nhdsWithin] with ε q0 qS q2 q3 q4 q5 q6 q7 q9 (ε0 : 0 < ε)
      have Rε := mul_pos R0 ε0
      have e7 : -ε - (-1) / b = X0 - ε := by rw [← eX]; ring
      have rise := bpdq W Vs hu hv (α := ε) (γ := s - 2 * R * ε) (by linarith)
        (by linarith) (by linarith) (by rw [er]; linarith) (by linarith) (by linarith) (by linarith) (by rw [e7]; exact q7) (by linarith)
        cn d10
      rw [real_inner_comm]
      exact (rise.pos hL d10).le
    have h := limit (w := fun ε : ℝ => view x ε (-1) (s - 2 * R * ε)) (z := d1) c' ev
    simpa only [mul_zero, sub_zero] using h
  -- `⟪T - v, v'⟫ > 0`
  have row2 : 0 < ⟪d2, view x (-X) 1 (-Z)⟫ := by
    obtain ⟨lam, hl⟩ : ∃ lam : ℝ, lam * c = 1 - t := ⟨(1 - t) / c, div_mul_cancel₀ _ c0.ne'⟩
    have lam0 : 0 < lam := pos_of_mul_pos_left (hl ▸ sub_pos.2 t1) c0.le
    have m1 : 0 ≤ J * lam - t * X0 := by
      have h1 : c * (s - q) ≤ J * (b * (Wb - s)) := by
        have eJ : J * (1 - H) = J + k - 1 + c * s0 := by linear_combination -e1
        have h2 : J * (1 - H + b * (s0 - s)) ≤ J * (b * (Wb - s)) := mul_le_mul_of_nonneg_left (by linarith) J0.le
        have h3 := mul_nonneg (mul_nonneg J0.le b0.le) (sub_nonneg.2 ss.le)
        have h4 := mul_le_mul_of_nonneg_left ss.le c0.le
        have e : c * (s - q) = c * s + J + k - 1 := by linear_combination -hq
        linarith
      have h5 : 0 ≤ (J * lam - t * X0) * (b * c * (Wb - q)) := by
        have e : (J * lam - t * X0) * (b * c * (Wb - q)) = J * (b * (Wb - s)) - c * (s - q) := by
          have e : (J * lam - t * X0) * (b * c * (Wb - q)) = J * b * (lam * c) * (Wb - q) - (X0 * b) * c * (t * (Wb - q)) := by ring
          rw [e, hl, hX0, ht]
          linear_combination (-(J * b)) * ht
        linarith
      exact nonneg_of_mul_nonneg_left h5 (mul_pos (mul_pos b0 c0) Wq)
    have m2 : 0 ≤ k * lam + s - t * r := by
      have h : (k * lam + s - t * r) * c = (1 - J) * (1 - t) + c * (t * X0) := by
        have e : (k * lam + s - t * r) * c = k * (lam * c) + c * (s - t * r) := by ring
        rw [e, hl]
        linear_combination (-(c * t)) * WX - c * ht + (1 - t) * hq
      have h1 := mul_pos (sub_pos.2 W.J1) (sub_pos.2 t1)
      have h2 := mul_pos c0 (mul_pos t0 X00)
      exact nonneg_of_mul_nonneg_left (by rw [h]; linarith) c0
    have cn : InCone (x 0) (x 2) (x 5) (x 6) d2 := by
      have sum : lam + 0 = (J * lam - t * X0) + (k * lam + s - t * r) := by
        have h : (lam + 0 - ((J * lam - t * X0) + (k * lam + s - t * r))) * c = 0 := by
          have e : (lam + 0 - ((J * lam - t * X0) + (k * lam + s - t * r))) * c = (lam * c) * (1 - J - k) + c * (t * (X0 + r) - s) := by ring
          rw [e, hl, WX]
          linear_combination c * ht - (1 - t) * hq
        exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right c0.ne')
      refine InCone.of_base (o := x 3) lam 0 (J * lam - t * X0) (k * lam + s - t * r) lam0.le le_rfl m1 m2 sum ?_
      rw [hd2, view, W.hA, ← hl]
      module
    have d20 : d2 ≠ 0 := hd2 ▸ neE _ _ _ (sub_pos.2 t1).ne'
    have rise := apcq W Vs hu hv Δ (X := X) (Z := Z) (hMc _ MW.le) (MWb _ MW.le)
      (by have h := mul_pos R0 X_0; linarith [sr.trans rZ]) (by linarith) (by rw [er]; linarith)
      (by rw [← hF]; linarith) (by linarith) (by linarith)
      (by rw [eX]; linarith) (by rw [← hI]; linarith) cn d20
    exact rise.pos hL d20
  -- `⟪v' - T, v⟫ ≥ 0`
  have row3 : 0 ≤ ⟪view x (-X0) 1 (-r), d3⟫ := by
    obtain ⟨lam, hl⟩ : ∃ lam : ℝ, lam * D = τ * (t - 1) + b * (t * (X + Z) - s) := ⟨_, div_mul_cancel₀ _ D0.ne'⟩
    obtain ⟨mu, hmu⟩ : ∃ mu : ℝ, mu * b = c * lam + (1 - t) := ⟨_, div_mul_cancel₀ _ bb⟩
    have lam0 : 0 < lam := by
      have h : 0 < lam * D * (Wb - q) := by
        have e : lam * D * (Wb - q) = b * ((X + Z - Wb) * (s - q) - (Wb - s) * ((a - 1 - m) / b + q)) := by
          have eb : b * ((a - 1 - m) / b) = τ := by rw [hτ]; field_simp
          have e : b * ((X + Z - Wb) * (s - q) - (Wb - s) * ((a - 1 - m) / b + q)) =
              b * ((X + Z - Wb) * (s - q) - (Wb - s) * q) - (Wb - s) * (b * ((a - 1 - m) / b)) := by ring
          rw [hl, e, eb]
          linear_combination (τ + b * (X + Z)) * ht
        exact e ▸ mul_pos b0 (sub_pos.2 far)
      exact pos_of_mul_pos_left (pos_of_mul_pos_left h Wq.le) D0.le
    have mu0 : 0 < mu := pos_of_mul_pos_left (hmu ▸ add_pos (mul_pos c0 lam0) (sub_pos.2 t1)) b0.le
    have m2 : 0 ≤ k * lam + m * mu + t * Z - s := by
      have h1 : r * (1 - t) ≤ m * mu := by
        have e : m * mu = r * (mu * b) := by rw [← hr]; ring
        rw [e, hmu]
        exact mul_le_mul_of_nonneg_left (by linarith [mul_pos c0 lam0]) r0.le
      have h2 := mul_lt_mul_of_pos_left rZ t0
      have h3 := mul_pos k0 lam0
      linarith
    have cn : InCone (x 0) (x 2) (x 5) (x 6) d3 := by
      have sum : lam + mu * a = (J * lam + mu + t * X) + (k * lam + m * mu + t * Z - s) := by
        have h : (lam + mu * a - ((J * lam + mu + t * X) + (k * lam + m * mu + t * Z - s))) * b = 0 := by
          have e : (lam + mu * a - ((J * lam + mu + t * X) + (k * lam + m * mu + t * Z - s))) * b =
              b * (1 - J - k) * lam + (mu * b) * (a - 1 - m) - b * (t * (X + Z) - s) := by ring
          rw [e, hmu, ← hτ]
          linear_combination hl - lam * hD
        exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right bb)
      refine InCone.of_base (o := x 3) lam (mu * a) (J * lam + mu + t * X) (k * lam + m * mu + t * Z - s) lam0.le (mul_pos mu0 a0).le
        (add_pos (add_pos (mul_pos J0 lam0) mu0) (mul_pos t0 X_0)).le m2 sum ?_
      have eC : (mu * a) • (x 2 - x 3) = mu • (x 5 - x 3) - (mu * b) • (x 4 - x 3) + (mu * m) • (x 6 - x 3) := by
        rw [W.hm]; module
      rw [eC, hmu, hd3, view, W.hA]
      module
    have d30 : d3 ≠ 0 := hd3 ▸ neE _ _ _ (sub_neg.2 t1).ne
    have c' : Continuous fun δ : ℝ => view x (-(X0 + δ * (X - X0))) 1 (-(r + δ * (Z - r))) :=
      continuous_view (by fun_prop) continuous_const (by fun_prop)
    have ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 ≤ ⟪view x (-(X0 + δ * (X - X0))) 1 (-(r + δ * (Z - r))), d3⟫ := by
      have w1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < 1 - δ := small (by fun_prop) (by norm_num)
      filter_upwards [w1, self_mem_nhdsWithin] with δ q1 (δ0 : 0 < δ)
      have δ1 : δ ≤ 1 := by linarith
      obtain ⟨Xd, hXd⟩ : ∃ y, y = X0 + δ * (X - X0) := ⟨_, rfl⟩
      obtain ⟨Zd, hZd⟩ : ∃ y, y = r + δ * (Z - r) := ⟨_, rfl⟩
      rw [← hXd, ← hZd]
      have MZ : Wb ≤ Xd + Zd := by
        have h := mul_nonneg δ0.le (sub_nonneg.2 MW.le)
        have e : Xd + Zd = Wb + δ * (X + Z - Wb) := by rw [hXd, hZd, ← WX]; ring
        linarith
      have h0 : R * (-Xd) + s * 1 + -Zd < 0 := by
        have h := mix_neg (p := s - R * X0 - r) (q := s - R * X - Z) (by have h := mul_pos R0 X00; linarith)
          (by have h := mul_pos R0 X_0; linarith [sr.trans rZ]) δ0 δ1
        rw [hXd, hZd]; linear_combination h
      have h1 : -Xd + u * 1 + G * -Zd < 0 := by
        have h := mix_neg (p := u - X0 - G * r) (q := u - X - G * Z) W1.le (by linarith) δ0 δ1
        rw [hXd, hZd]; linear_combination h
      have h2 : 0 < -(m / b) * 1 - -Zd := by
        have h := mul_pos δ0 (sub_pos.2 rZ)
        rw [er, hZd]; linarith
      have h4 : 0 < -Xd + 1 + (1 - J - c) / k * -Zd := by
        have h := mix_pos (p := 1 - X0 - F * r) (q := 1 - X - F * Z) (by linarith) (by linarith) δ0 δ1
        rw [← hF, hXd, hZd]; linear_combination h
      have h5 : H * -Xd + s0 * 1 + -Zd < 0 := by
        have h := mix_neg (p := s0 - H * X0 - r) (q := s0 - H * X - Z) (by linarith) (by linarith) δ0 δ1
        rw [hXd, hZd]; linear_combination h
      have h6 : N * -Xd + v * 1 + -Zd < 0 := by
        have h := mix_neg (p := v - N * X0 - r) (q := v - N * X - Z) W6.le (by linarith) δ0 δ1
        rw [hXd, hZd]; linear_combination h
      have h7 : 0 < - -Xd - 1 / b := by
        have h := mul_pos δ0 (sub_pos.2 Xx)
        rw [eX, hXd]; linarith
      have h9 : 0 < (1 - c - k) / J * -Xd + 1 + -Zd := by
        have h := mix_pos (p := 1 - I * X0 - r) (q := 1 - I * X - Z) (by linarith) (by linarith) δ0 δ1
        rw [← hI, hXd, hZd]; linear_combination h
      have rise := apcq W Vs hu hv Δ (hMc _ MZ) (MWb _ MZ) h0 h1 h2 h4 h5 h6 h7 h9 cn d30
      rw [real_inner_comm]
      exact (rise.pos hL d30).le
    have h := limit (w := fun δ : ℝ => view x (-(X0 + δ * (X - X0))) 1 (-(r + δ * (Z - r)))) (z := d3) c' ev
    simpa only [zero_mul, add_zero] using h
  -- the three products cancel
  have sum : ⟪view x 0 (-1) s, d1⟫ + t * ⟪d2, view x (-X) 1 (-Z)⟫ + t * ⟪view x (-X0) 1 (-r), d3⟫ = 0 := by
    have E1 : d1 = t • view x (-X) 1 (-Z) - t • view x (-X0) 1 (-r) := by rw [hd1]; unfold view; module
    have E2 : d2 = view x 0 1 (-s) - t • view x (-X0) 1 (-r) := by rw [hd2]; unfold view; module
    have E3 : d3 = t • view x (-X) 1 (-Z) - view x 0 1 (-s) := by rw [hd3]; unfold view; module
    have E4 : view x 0 (-1) s = -view x 0 1 (-s) := by unfold view; module
    rw [E1, E2, E3, E4]
    generalize view x (-X) 1 (-Z) = w
    generalize view x (-X0) 1 (-r) = w0
    generalize view x 0 1 (-s) = T
    simp only [inner_sub_left, inner_sub_right, inner_neg_left, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm w T, real_inner_comm w0 T]
    ring
  have h2 := mul_pos t0 row2
  have h3 := mul_nonneg t0.le row3
  linarith

end ViewsBeyondABound

open ViewsBeyondABound StoppedWall in
theorem bipyramidWithViewBeyondBoundLocally : BipyramidWithViewBeyondBoundLocally := by
  intro x U V a b m i d f J c k s H s0 G u N v X Z Wb q U0 U1 U2 U3 U4 V0 V1 V2 V3 V4 hm hA hB c0 d0 iJ J1 es e1 e2 hG hu hN hv La mb vs Δ A0 A4 A9
    xb zr p5 p1 p6 p4 p9 hW hq far A
  have W : Ring x U V a b m i d f J c k := ⟨U0, U1, U2, U3, U4, V0, V1, V2, V3, V4, hm, hA, hB, c0, d0, iJ, J1⟩
  exact three_views (W.map A) es e1 e2 hG hu hN hv La mb vs Δ A0 A4 A9 xb zr p5 p1 p6 p4 p9 hW hq far

namespace ViewsBeyondABound

/-! ### A rational shape which satisfies all hypotheses -/

private noncomputable def xa : Fin 7 → ℝ³ := ![!₂[1/2, 3, 1/5], !₂[1/5, -3/5, 5/4], !₂[2/11, -16/11, 8/11], !₂[0, 0, 0], !₂[0, 1, 0], !₂[1, 0, 0], !₂[0, 0, 1]]
private noncomputable def Ua : Fin 5 → ℝ³ := ![!₂[1, 31/258, 30/43], !₂[1, -97/304, 37/76], !₂[0, -1/2, -1], !₂[0, 0, -1], !₂[2/25, 2/25, -1]]
private noncomputable def Va : Fin 5 → ℝ³ := ![!₂[-3/10, 19/60, 1], !₂[-1, -11/58, 10/29], !₂[-1, -1/8, 0], !₂[-1, 0, 0], !₂[-1, 5/22, 5/22]]

local macro "face" : tactic =>
  `(tactic| (intro i hi j; fin_cases hi <;> fin_cases j <;> simp [xa, Ua, Va, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num))

private theorem na0 : IsOuterNormal xa {0, 1, 5} (Ua 0) := by face
private theorem na1 : IsOuterNormal xa {1, 2, 5} (Ua 1) := by face
private theorem na2 : IsOuterNormal xa {2, 3, 5} (Ua 2) := by face
private theorem na3 : IsOuterNormal xa {3, 4, 5} (Ua 3) := by face
private theorem na4 : IsOuterNormal xa {0, 4, 5} (Ua 4) := by face
private theorem na5 : IsOuterNormal xa {0, 1, 6} (Va 0) := by face
private theorem na6 : IsOuterNormal xa {1, 2, 6} (Va 1) := by face
private theorem na7 : IsOuterNormal xa {2, 3, 6} (Va 2) := by face
private theorem na8 : IsOuterNormal xa {3, 4, 6} (Va 3) := by face
private theorem na9 : IsOuterNormal xa {0, 4, 6} (Va 4) := by face

example : ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (xa j)) := by
  refine bipyramidWithViewBeyondBoundLocally xa Ua Va (11/2) 8 4 (1/5) (3/5) (5/4) (1/2) 3 (1/5) (31/180) (-3/10) (19/60) (37/76) (-97/304) (-29/10) (-11/20) (3/20) (3/2) (5/8) (1/10)
    na0 na1 na2 na3 na4 na5 na6 na7 na8 na9 ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  all_goals
    ext l
    fin_cases l <;> norm_num [xa]

end ViewsBeyondABound

end MinimalityExtra
