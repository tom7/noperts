module

public import MinimalityExtra.PentagonalBipyramid.CornerWitnesses
public import MinimalityExtra.PentagonalBipyramid.CornerBeyondNumbers

@[expose] public section

/-!
# The corner case: the corner on the far wall or beyond it

The shapes of this case get the letters of `CornerLetters`. If both explicit witnesses fail (`Nums.SqueezeWindow` and `Nums.FarRow`), then `CaseOne` holds.
`CaseOne.ρ_big`: `(1 - J) / c > 1 / 50`. Then `e` and `A` are eliminated: `CaseOneFacts` is a system in the letters `n ρ δ v l`, `t`, `j`.
`farRow_of_no_facts`: if it has no solution, `Nums.FarRow` holds.
-/

open Finset MinimalityExtra

namespace MinimalityExtra.PentagonalBipyramid

/-- The five letters, and `t = s1 - n`, `e = 1 / b`, `A = (a - 1) / b`, `j = i / d`. -/
structure CornerLetters extends CornerFive where
  (t e A j : ℝ)

namespace CornerLetters
variable (L : CornerLetters)
/-- The first inequality of `Nums.AltA` is `0 < W`. -/
noncomputable def W : ℝ := L.u + L.T * (L.v - L.e)
/-- The number `F` in the failure of `Nums.FarRow`. -/
noncomputable def F : ℝ := L.a₀ * (L.A + L.e) - L.l * L.W
/-- `(s0 - s1) R / s1` -/
noncomputable def L₀ : ℝ := L.step L.t
end CornerLetters

/-- The letters of a shape. -/
noncomputable def Nums.letters (N : Nums) : CornerLetters where
  n := (1 - N.J - N.k) / N.c
  ρ := (1 - N.J) / N.c
  δ := N.s0 - (1 - N.J - N.k) / N.c
  v := 1 - N.m / N.b
  l := (N.c + N.k - 1) / N.k
  t := N.s1 - (1 - N.J - N.k) / N.c
  e := 1 / N.b
  A := (N.a - 1) / N.b
  j := N.i / N.d

/-- The corner `(J, k) / (1 - c)` of the polygon of the views is on the far wall of the face `126` or beyond it. -/
def Nums.CornerWeak (N : Nums) : Prop :=
  (N.b * (1 - N.f) + N.d * (N.m - N.a)) * (N.b * N.J - (1 - N.c)) + (N.i * N.b - N.d) * (N.b * N.k + (N.a - N.m) * (1 - N.c)) ≤ 0

/-- What the label, `Nums.LowFCorner`, `Nums.CornerLeft` and `Nums.CornerWeak` give for the letters. -/
structure CaseOneShape (L : CornerLetters) : Prop where
  n0 : 0 < L.n
  nρ : L.n < L.ρ
  ρ1 : L.ρ ≤ 1
  l0 : 0 < L.l
  l1 : L.l < 1
  t0 : 0 < L.t
  tδ : L.t < L.δ
  vZ : L.v < L.Z
  se : L.n + L.t < L.e
  ej : L.e < L.j
  H0 : 0 < L.H
  tX : L.u - L.n < L.A
  AZ : L.A < L.a₀ * L.Z
  slope : L.ρ * (L.δ + L.j * L.h) ≤ L.t * (L.ρ + L.a₀ * L.Z)
  e4 : L.e * (L.Z + L.τ - L.l * L.τ) < L.α * L.z
  j4 : L.ρ * L.j < L.α * (L.a₀ * L.Z)
  N0 : L.j * L.H ≤ L.A + L.e - L.u + L.z
  W0 : 0 < L.W
  NU : (L.A + L.e - L.u + L.z - L.j * L.H) * L.W < L.T * (L.A + L.e) * (L.j - L.e)
  QN : L.Q * (L.j - L.e) < L.a₀ * (L.A + L.e - L.u + L.z - L.j * L.H)
  F0 : 0 < L.F
  six : L.T * L.Z < (1 - L.T) * (L.A - L.u + L.z) + (L.e - L.z)
  ten : L.P * L.v * L.Z ≤ L.l * (L.ρ * L.Z + L.v * L.δ)

/-- `CaseOneShape`, and that `Nums.FarRow` and `Nums.SqueezeWindow` fail. -/
structure CaseOne (L : CornerLetters) : Prop extends CaseOneShape L where
  nine : L.t * ((L.u + L.T * L.v) * (L.A + L.e) + L.v * L.W + (1 - (L.n + L.t)) * (L.T * L.F)) ≤
    L.T * ((L.e + L.u - (L.n + L.t)) * (L.A - L.u + (L.n + L.t)) * L.F)
  fifteen : 0 < L.H - L.L₀ → (L.H - L.L₀) * (1 - L.j / L.Z * (L.t / L.ρ + L.h + L.L₀)) ≤
    L.Q / (L.a₀ * L.v) * (L.u - (L.n + L.t) + L.j / L.Z * (L.H * (L.δ - L.t) + L.L₀ * (L.u - L.z)))

/-- The numbers of a shape in its letters. -/
structure ClassEqs (N : Nums) (L : CornerLetters) : Prop where
  P0 : 0 < L.P
  τ0 : 0 < L.τ
  a00 : 0 < L.a₀
  v0 : 0 < L.v
  e0 : 0 < L.e
  TP : L.T * L.P = L.τ
  hb : L.e * N.b = 1
  hm : N.m = L.u * N.b
  ha : N.a = (L.A + L.e) * N.b
  hi : N.i = L.j * N.d
  hJ : N.J = L.α * N.c
  hJ' : 1 - N.J = L.ρ * N.c
  hk : N.k = L.τ * N.c
  hc : 1 - N.c = (1 - L.l) * L.τ * N.c
  hck : N.c + N.k - 1 = L.l * L.τ * N.c
  hs0 : N.s0 = L.z
  hs1 : N.s1 = L.n + L.t
  hH : N.H = L.H
  hh : L.α * L.h = L.δ
  hf : N.f = 1 - N.d * (L.j * L.H - L.z)
  e1 : L.t * (1 - N.i) = L.ρ * N.d * (L.δ - L.t + L.j * L.h)

/-- The definitions of the letters, solved for the numbers of the shape. -/
theorem classEqs {N : Nums} (L : N.Label) (F : N.LowFCorner) : ClassEqs N N.letters := by
  obtain ⟨⟨A1, A2, A3, A4⟩, K, _, fd, Jc, g, Jk, c1, bs, H0, ⟨ck, _, _⟩, P⟩ := F
  have mb := L.m_lt_b A4 K fd ck.le H0
  have b0 := L.b0
  have c0 := L.c0
  have d0 := L.d0
  have k0 := L.k0
  have J0 := L.J0
  have hP : N.letters.P = (N.J + N.c + N.k - 1) / N.c := by
    simp only [CornerFive.P, Nums.letters]; field_simp; ring
  have Jck : 0 < N.J + N.c + N.k - 1 := by linarith
  have P0 : 0 < N.letters.P := by rw [hP]; exact div_pos Jck c0
  have hτ : N.letters.τ = N.k / N.c := by
    simp only [CornerFive.τ, Nums.letters]; field_simp; ring
  have τ0 : 0 < N.letters.τ := by rw [hτ]; exact div_pos k0 c0
  have hT : N.letters.T = N.k / (N.J + N.c + N.k - 1) := by
    rw [CornerFive.T, hP, hτ]; field_simp
  have hQ : N.letters.Q = (N.c + N.k - 1) / (N.J + N.c + N.k - 1) := by
    rw [CornerFive.Q, hT]; simp only [Nums.letters]; field_simp
  have ha0 : N.letters.a₀ = N.J / (N.J + N.c + N.k - 1) := by
    rw [CornerFive.a₀, hQ]; field_simp; ring
  have hα : N.letters.α = N.J / N.c := by
    rw [CornerFive.α, ha0, hP]; field_simp
  have hz : N.letters.z = N.s0 := by simp only [CornerFive.z, Nums.letters]; ring
  have hh : N.letters.h = 1 - N.H := by
    rw [CornerFive.h, hα]; simp only [Nums.letters]; field_simp
    linear_combination L.e1
  have hH : N.letters.H = N.H := by rw [CornerFive.H, hh]; ring
  have hj : N.letters.j = N.i / N.d := rfl
  have hij : N.i = N.letters.j * N.d := by rw [hj]; field_simp
  have hf : N.f = 1 - N.d * (N.letters.j * N.letters.H - N.letters.z) := by
    rw [hH, hz]; linear_combination L.e2 - N.H * hij
  have hρ : 1 - N.J = N.letters.ρ * N.c := by simp only [Nums.letters]; field_simp
  have hs1 : N.s1 = N.letters.n + N.letters.t := by simp only [Nums.letters]; ring
  refine ⟨P0, τ0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hij, ?_, hρ, ?_, ?_, ?_, hz.symm, hs1, hH.symm, ?_, hf, ?_⟩
  · rw [ha0]; exact div_pos J0 Jck
  · exact sub_pos.2 ((div_lt_one b0).2 mb)
  · exact one_div_pos.2 b0
  · exact div_mul_cancel₀ _ P0.ne'
  · exact one_div_mul_cancel b0.ne'
  · simp only [CornerFive.u, Nums.letters]; field_simp; ring
  · simp only [Nums.letters]; field_simp; ring
  · rw [hα]; field_simp
  · rw [hτ]; field_simp
  · rw [hτ]; simp only [Nums.letters]; field_simp; ring
  · rw [hτ]; simp only [Nums.letters]; field_simp
  · rw [hh, hα]; simp only [Nums.letters]; field_simp; linear_combination -L.e1
  · rw [hh]
    have es := L.es
    have e2 := L.e2
    have e1 := L.e1
    simp only [Nums.letters]; field_simp
    linear_combination N.c * es + N.c * (1 - N.J) * e2

/-- The shape part of `CaseOne`. -/
theorem caseOneShape_of_class {N : Nums} (L : N.Label) (F : N.LowFCorner) (C : N.CornerLeft) (B : N.CornerWeak) : CaseOneShape N.letters := by
  have E := classEqs L F
  obtain ⟨⟨A1, _, _, A4⟩, K, _, fd, Jc, g, Jk, c1, bs, H0, ⟨ck, wall, _⟩, P⟩ := F
  obtain ⟨up, _, L3⟩ := C
  unfold Nums.CornerWeak at B
  have b0 := L.b0
  have c0 := L.c0
  have d0 := L.d0
  have i1 := sub_pos.2 L.i1
  have iJ := L.iJ
  have R1 := L.R1
  have s01 := L.s01
  have dib := L.di
  have es := L.es
  generalize N.letters = M at E ⊢
  obtain ⟨P0, τ0, a00, v0, e0, TP, hb, hm, ha, hi, hJ, hJ', hk, hc, hck, hs0, hs1, hH, hh, hf, e1⟩ := E
  have dP : M.P = 1 - M.n := rfl
  have dτ : M.τ = M.ρ - M.n := rfl
  have dQ : M.Q = M.l * M.T := rfl
  have da : M.a₀ = 1 - M.Q := rfl
  have dα : M.α = M.a₀ * M.P := rfl
  have dz : M.z = M.n + M.δ := rfl
  have dZ : M.Z = 1 - M.z := rfl
  have du : M.u = 1 - M.v := rfl
  have dH : M.H = 1 - M.h := rfl
  have dW : M.W = M.u + M.T * (M.v - M.e) := rfl
  have dF : M.F = M.a₀ * (M.A + M.e) - M.l * M.W := rfl
  have T0 : 0 < M.T := pos_of_mul_pos_left (TP ▸ τ0) P0.le
  have α0 : 0 < M.α := dα ▸ mul_pos a00 P0
  have αq : M.α = M.P - M.l * M.τ := by rw [dα, da, dQ, ← TP]; ring
  have n0 : 0 < M.n := by
    refine pos_of_mul_pos_left (b := N.c) ?_ c0.le
    linear_combination Jk + hJ' - hk - N.c * dτ
  have nρ : M.n < M.ρ := by linarith
  have ρ1 : M.ρ ≤ 1 := by
    refine le_of_mul_le_mul_right ?_ c0
    linarith
  have l1 : M.l < 1 := by
    have : 0 < (1 - M.l) * (M.τ * N.c) := by linarith
    linarith [pos_of_mul_pos_left this (mul_pos τ0 c0).le]
  have l0 : 0 < M.l := by
    have : 0 < M.l * (M.τ * N.c) := by linarith
    exact pos_of_mul_pos_left this (mul_pos τ0 c0).le
  have t0 : 0 < M.t := by
    refine pos_of_mul_pos_left (b := N.c) ?_ c0.le
    linear_combination R1 - hJ' + hk + N.c * hs1 + N.c * dτ
  have tδ : M.t < M.δ := by linarith
  have δ0 : 0 < M.δ := t0.trans tδ
  have h0 : 0 < M.h := pos_of_mul_pos_right (hh ▸ δ0) α0.le
  have vZ : M.v < M.Z := by
    have : M.z < M.u := by
      refine lt_of_mul_lt_mul_right (a := N.b) ?_ b0.le
      rw [← hm, ← hs0]; linarith
    linarith
  have Z0 : 0 < M.Z := v0.trans vZ
  have se : M.n + M.t < M.e := by
    refine lt_of_mul_lt_mul_right (a := N.b) ?_ b0.le
    rw [hb, ← hs1]; linarith
  have ej : M.e < M.j := by
    refine lt_of_mul_lt_mul_right (a := N.b * N.d) ?_ (mul_pos b0 d0).le
    linear_combination dib + N.d * hb + N.b * hi
  have j0 : 0 < M.j := e0.trans ej
  have tX : M.u - M.n < M.A := by
    refine lt_of_mul_lt_mul_right (a := N.b * N.c) ?_ (mul_pos b0 c0).le
    linear_combination A4 + N.b * hJ' - N.b * hk + N.c * ha - N.c * hm + N.c * hb - N.b * N.c * dτ
  -- `(1 - i) P + d j δ ≤ α d Z`
  have E2 : (1 - N.i) * M.P + N.d * M.j * M.δ ≤ M.α * N.d * M.Z := by
    refine le_of_mul_le_mul_right ?_ c0
    have h1 : N.J * (N.f - N.d) = M.α * N.c * (1 - N.i + N.d * M.j * M.h - N.d * M.Z) := by
      rw [hJ, hf, hi, dH, dZ]; ring
    have h2 : (1 - N.i) * (1 - N.c - N.k) = -((1 - N.i) * (M.l * M.τ * N.c)) := by rw [← hck]; ring
    rw [h1, h2] at fd
    linear_combination fd - (N.c * N.d * M.j) * hh - (1 - N.i) * N.c * αq
  have E3 : N.d * M.A < 1 - N.i := by
    refine lt_of_mul_lt_mul_right (a := N.b) ?_ b0.le
    linear_combination K - N.d * ha - N.d * hb
  have AZ : M.A < M.a₀ * M.Z := by
    refine lt_of_mul_lt_mul_right (a := N.d * M.P) ?_ (mul_pos d0 P0).le
    have := mul_lt_mul_of_pos_right E3 P0
    have := mul_pos (mul_pos d0 j0) δ0
    have : M.a₀ * M.Z * (N.d * M.P) = M.α * N.d * M.Z := by rw [dα]; ring
    linarith
  have slope : M.ρ * (M.δ + M.j * M.h) ≤ M.t * (M.ρ + M.a₀ * M.Z) := by
    have h1 : M.ρ * (M.δ - M.t + M.j * M.h) ≤ M.t * (M.a₀ * M.Z) := by
      refine le_of_mul_le_mul_right ?_ (mul_pos d0 P0)
      have h2 := mul_le_mul_of_nonneg_left E2 t0.le
      have h3 := mul_pos t0 (mul_pos (mul_pos d0 j0) δ0)
      linear_combination h2 + h3 - M.P * e1 + M.t * N.d * M.Z * dα
    linarith
  have e4 : M.e * (M.Z + M.τ - M.l * M.τ) < M.α * M.z := by
    refine lt_of_mul_lt_mul_right (a := N.b * N.c) ?_ (mul_pos b0 c0).le
    rw [hJ, hs0] at g
    have h1 : 1 = (M.α + M.ρ) * N.c := by rw [add_mul, ← hJ, ← hJ']; ring
    have h2 : M.Z + M.τ - M.l * M.τ = M.α + M.ρ - M.z := by rw [αq, dZ, dP, dτ]; ring
    rw [h2]
    linear_combination g - h1 + ((M.α + M.ρ - M.z) * N.c) * hb
  have j4 : M.ρ * M.j < M.α * (M.a₀ * M.Z) := by
    refine lt_of_mul_lt_mul_right (a := M.P * (N.c * N.d)) ?_ (mul_pos P0 (mul_pos c0 d0)).le
    have ρc : M.ρ * N.c ≤ 1 - N.i := by linarith
    have h1 : M.ρ * N.c * M.P ≤ M.α * N.d * M.Z := by
      linarith [mul_le_mul_of_nonneg_right ρc P0.le, mul_pos (mul_pos d0 j0) δ0]
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos j0 d0).le
    have h3 : M.j * N.d < M.α * N.c := by linarith
    have h4 := mul_lt_mul_of_pos_right h3 (mul_pos (mul_pos α0 d0) Z0)
    linear_combination h2 + h4 + (M.α * M.Z * N.c * N.d) * dα
  -- the far wall
  have G1 : N.b * (1 - N.f) + N.d * (N.m - N.a) = -(N.d * N.b * (M.A + M.e - M.u + M.z - M.j * M.H)) := by rw [hf, hm, ha]; ring
  have G2 : N.i * N.b - N.d = N.d * N.b * (M.j - M.e) := by linear_combination N.b * hi + N.d * hb
  have db := mul_pos d0 b0
  have N0 : M.j * M.H ≤ M.A + M.e - M.u + M.z := by
    rw [G1] at P
    linarith [nonneg_of_mul_nonneg_right (neg_nonpos.1 P) db]
  have ρT : 1 - M.ρ = M.P * (1 - M.T) := by linear_combination TP - dP + dτ
  have G3 : (N.b - 1) * N.k - N.m * (1 - N.J - N.c) = N.b * N.c * M.P * M.W := by
    have : (N.b - 1) * N.k - N.m * (1 - N.J - N.c) = N.b * N.c * ((1 - M.e) * M.τ + M.u * (1 - M.ρ)) := by
      rw [hk, hm, hJ']; linear_combination (N.c * M.τ) * hb
    rw [this, ρT, dW, du]; linear_combination -(N.b * N.c * (1 - M.e)) * TP
  have bcP := mul_pos (mul_pos b0 c0) P0
  have W0 : 0 < M.W := by
    refine pos_of_mul_pos_right (a := N.b * N.c * M.P) ?_ bcP.le
    rw [← G3]; linarith
  have je := sub_pos.2 ej
  have NU : (M.A + M.e - M.u + M.z - M.j * M.H) * M.W < M.T * (M.A + M.e) * (M.j - M.e) := by
    refine lt_of_mul_lt_mul_left (a := N.d * N.b * (N.b * N.c * M.P)) ?_ (mul_pos db bcP).le
    have h1 : N.d * (N.a - N.m) - N.b * (1 - N.f) = N.d * N.b * (M.A + M.e - M.u + M.z - M.j * M.H) := by linarith
    rw [h1, G3, G2, ha, hk] at wall
    linear_combination wall - (N.d * N.b * N.b * N.c * (M.A + M.e) * (M.j - M.e)) * TP
  -- the corner
  have C1 : (M.j - M.e) * (M.τ + (M.A + M.e - M.u) * ((1 - M.l) * M.τ)) ≤
      (M.A + M.e - M.u + M.z - M.j * M.H) * (M.α - M.e * ((1 - M.l) * M.τ)) := by
    refine le_of_mul_le_mul_left ?_ (mul_pos db (mul_pos b0 c0))
    have h1 : N.b * N.J - (1 - N.c) = N.b * N.c * (M.α - M.e * ((1 - M.l) * M.τ)) := by
      rw [hJ, hc]; linear_combination ((1 - M.l) * M.τ * N.c) * hb
    have h2 : N.b * N.k + (N.a - N.m) * (1 - N.c) = N.b * N.c * (M.τ + (M.A + M.e - M.u) * ((1 - M.l) * M.τ)) := by
      rw [hk, hc, ha, hm]; ring
    rw [G1, G2, h1, h2] at B
    linear_combination B
  have Y0 : 0 < M.α - M.e * ((1 - M.l) * M.τ) := by
    have := mul_pos e0 Z0
    have := mul_pos α0 Z0
    rw [dZ] at this
    linarith
  have Uu : 0 < M.A + M.e - M.u := by linarith
  have τq : 0 < (1 - M.l) * M.τ := mul_pos (sub_pos.2 l1) τ0
  have six' : 0 < (1 - M.T) * (M.A + M.e) - M.W := by
    refine pos_of_mul_pos_right (a := M.τ - (1 - M.l) * M.τ * M.u) ?_ ?_
    · have h1 : (M.τ + (M.A + M.e - M.u) * ((1 - M.l) * M.τ)) * M.W < M.T * (M.A + M.e) * (M.α - M.e * ((1 - M.l) * M.τ)) := by
        refine lt_of_mul_lt_mul_left (a := M.j - M.e) ?_ je.le
        linarith [mul_le_mul_of_nonneg_right C1 W0.le, mul_lt_mul_of_pos_right NU Y0]
      have h2 : (M.τ - (1 - M.l) * M.τ * M.u) * ((1 - M.T) * (M.A + M.e) - M.W) =
          M.T * (M.A + M.e) * (M.α - M.e * ((1 - M.l) * M.τ)) - (M.τ + (M.A + M.e - M.u) * ((1 - M.l) * M.τ)) * M.W := by
        rw [αq, dW, du, ← TP]; ring
      rw [h2]; exact sub_pos.2 h1
    · have h1 : M.τ - (1 - M.l) * M.τ * M.u = M.τ * (M.v + M.l * M.u) := by rw [du]; ring
      have : 0 < M.u := by linarith
      rw [h1]; positivity
  have six : M.T * M.Z < (1 - M.T) * (M.A - M.u + M.z) + (M.e - M.z) := by
    rw [dW] at six'; rw [dZ]
    linear_combination six' - M.T * du
  have QN : M.Q * (M.j - M.e) < M.a₀ * (M.A + M.e - M.u + M.z - M.j * M.H) := by
    refine lt_of_mul_lt_mul_right (a := M.P * (M.α - M.e * ((1 - M.l) * M.τ))) ?_ (mul_pos P0 Y0).le
    have h2 := mul_le_mul_of_nonneg_left C1 α0.le
    have h3 : 0 < (M.j - M.e) * ((1 - M.l) * M.τ * (M.α * (1 + (M.A + M.e - M.u)) + M.e * (M.l * M.τ))) := by positivity
    have h4 : M.Q * M.P = M.l * M.τ := by rw [dQ, ← TP]; ring
    have h5 : M.Q * (M.j - M.e) * (M.P * (M.α - M.e * ((1 - M.l) * M.τ))) = M.l * M.τ * (M.j - M.e) * (M.α - M.e * ((1 - M.l) * M.τ)) := by
      rw [← h4]; ring
    have h6 : M.a₀ * (M.A + M.e - M.u + M.z - M.j * M.H) * (M.P * (M.α - M.e * ((1 - M.l) * M.τ))) =
        M.α * ((M.A + M.e - M.u + M.z - M.j * M.H) * (M.α - M.e * ((1 - M.l) * M.τ))) := by rw [dα]; ring
    rw [h5, h6]
    linear_combination h2 + h3
  have F0 : 0 < M.F := by
    refine pos_of_mul_pos_right (a := M.T * (M.j - M.e)) ?_ (mul_pos T0 je).le
    have h2 := mul_lt_mul_of_pos_right QN W0
    have h3 := mul_lt_mul_of_pos_left NU a00
    rw [dF]
    linear_combination h2 + h3 - (M.W * (M.j - M.e)) * dQ
  have ten : M.P * M.v * M.Z ≤ M.l * (M.ρ * M.Z + M.v * M.δ) := by
    refine le_of_mul_le_mul_right ?_ (mul_pos (mul_pos (mul_pos b0 c0) c0) τ0)
    have h1 : N.b - N.m = N.b * M.v := by rw [hm, du]; ring
    have h2 : N.m - N.b * N.s0 = N.b * (M.Z - M.v) := by rw [hm, du, hs0, dZ]; ring
    have h3 : 1 - N.s0 = M.Z := by rw [hs0, dZ]
    rw [hck, h1, h2, h3, hJ', hJ, hk, hs0, αq] at L3
    have dn : M.δ = M.z - M.ρ + M.τ := by linarith
    have dz' : M.z = 1 - M.Z := by linarith
    rw [dn, dz']
    rw [dz'] at L3
    linear_combination L3
  exact ⟨n0, nρ, ρ1, l0, l1, t0, tδ, vZ, se, ej, hH ▸ H0, tX, AZ, slope, e4, j4, N0, W0, NU, QN, F0, six, ten⟩

/-- `CaseOneShape` is not empty. -/
example : ∃ N : Nums, CaseOneShape N.letters :=
  ⟨⟨77/32, 43/16, 67/32, 1/2, 15/16, 29/32, 11/16, 31/32, 1/16, 993/1156, 207/578, 129/398⟩,
    caseOneShape_of_class (by constructor <;> norm_num) (by norm_num [Nums.LowFCorner]) (by norm_num [Nums.CornerLeft]) (by norm_num [Nums.CornerWeak])⟩

/-- The failure of `Nums.FarRow` in the letters: `V = -M` is less than `T (A + e) / W`, and the right side of the row decreases in `V`. -/
theorem nine_of {n l t e A u v T Q a W F V : ℝ} (a0 : 0 < a) (Vβ : 0 < a * V - Q) (VU : V * W < T * (A + e)) (T0 : 0 < T) (e0 : 0 < e) (v0 : 0 < v)
    (U0 : 0 < A + e) (t0 : 0 < t) (F0 : 0 < F) (da : a = 1 - Q) (dQ : Q = l * T) (du : u = 1 - v) (dW : W = u + T * (v - e))
    (dF : F = a * (A + e) - l * W) (l0 : 0 < l)
    (h : ((1 + A + e - u + e * V) * a / (a * V - Q) + (1 + Q / a * ((1 + A + e - u + e * V) * a / (a * V - Q))) - (e + u)) * (n + t - n) ≤
      (e + u - (n + t)) * (A - u + n)) :
    t * ((u + T * v) * (A + e) + v * W + (1 - (n + t)) * (T * F)) ≤ T * ((e + u - (n + t)) * (A - u + (n + t)) * F) := by
  have TF := mul_pos T0 F0
  have e1 : (1 + A + e - u + e * V) * a / (a * V - Q) + (1 + Q / a * ((1 + A + e - u + e * V) * a / (a * V - Q))) - (e + u) =
      (v + (A + e) + e * V) / (a * V - Q) + (1 - e - u) := by
    have := a0.ne'
    have := Vβ.ne'
    rw [du]
    field_simp
    rw [da]; ring
  rw [e1] at h
  have key : ((u + T * v) * (A + e) + v * W) / (T * F) ≤ (v + (A + e) + e * V) / (a * V - Q) := by
    rw [div_le_div_iff₀ TF Vβ]
    have h1 := mul_nonneg (mul_nonneg (add_pos v0 U0).le a0.le) (sub_pos.2 VU).le
    have h2 := mul_nonneg (mul_nonneg e0.le (mul_pos l0 T0).le) (sub_pos.2 VU).le
    have e2 : u + T * v = W + e * T := by rw [dW]; ring
    rw [e2, dF, dQ]
    linear_combination h1 + h2
  have h1 := mul_le_mul_of_nonneg_right key t0.le
  have h2 : ((u + T * v) * (A + e) + v * W) / (T * F) * t + (1 - e - u) * t ≤ (e + u - (n + t)) * (A - u + n) := by linarith
  have h3 := mul_le_mul_of_nonneg_right h2 TF.le
  have h4 : ((u + T * v) * (A + e) + v * W) / (T * F) * (T * F) = (u + T * v) * (A + e) + v * W := div_mul_cancel₀ _ TF.ne'
  linear_combination h3 - t * h4

/-- Both explicit witnesses fail: the letters satisfy `CaseOne`. -/
theorem caseOne_of_class {N : Nums} (L : N.Label) (F : N.LowFCorner) (C : N.CornerLeft) (B : N.CornerWeak) (S : ¬ N.SqueezeWindow) (W : ¬ N.FarRow) :
    CaseOne N.letters := by
  have Sh := caseOneShape_of_class L F C B
  have E := classEqs L F
  have b0 := L.b0
  have c0 := L.c0
  have d0 := L.d0
  have i1 := sub_pos.2 L.i1
  have en : (1 - N.J - N.k) / N.c = N.letters.n := rfl
  have ee : 1 / N.b = N.letters.e := rfl
  have eA : (N.a - 1) / N.b = N.letters.A := rfl
  unfold Nums.SqueezeWindow at S
  dsimp only [Nums.FarRow] at W
  generalize N.letters = M at E Sh en ee eA ⊢
  obtain ⟨P0, τ0, a00, v0, e0, TP, hb, hm, ha, hi, hJ, hJ', hk, hc, hck, hs0, hs1, hH, hh, hf, e1⟩ := E
  have dP : M.P = 1 - M.n := rfl
  have dQ : M.Q = M.l * M.T := rfl
  have da : M.a₀ = 1 - M.Q := rfl
  have dα : M.α = M.a₀ * M.P := rfl
  have dz : M.z = M.n + M.δ := rfl
  have dZ : M.Z = 1 - M.z := rfl
  have du : M.u = 1 - M.v := rfl
  have dH : M.H = 1 - M.h := rfl
  have dW : M.W = M.u + M.T * (M.v - M.e) := rfl
  have dF : M.F = M.a₀ * (M.A + M.e) - M.l * M.W := rfl
  have T0 : 0 < M.T := pos_of_mul_pos_left (TP ▸ τ0) P0.le
  have α0 : 0 < M.α := dα ▸ mul_pos a00 P0
  have je := sub_pos.2 Sh.ej
  have db := mul_pos d0 b0
  have ρ0 : 0 < M.ρ := Sh.n0.trans Sh.nρ
  have s0 : 0 < M.n + M.t := add_pos Sh.n0 Sh.t0
  have j0 : 0 < M.j := e0.trans Sh.ej
  have Z0 : 0 < M.Z := v0.trans Sh.vZ
  have mub : N.m / N.b = M.u := by rw [hm]; field_simp
  have eβ : (N.c + N.k - 1) / N.J = M.Q / M.a₀ := by
    rw [hck, hJ, dα, dQ, ← TP]; field_simp
  refine ⟨Sh, ?_, ?_⟩
  · -- `FarRow`
    obtain ⟨V, hV⟩ : ∃ V, V = (M.A + M.e - M.u + M.z - M.j * M.H) / (M.j - M.e) := ⟨_, rfl⟩
    have eV : V * (M.j - M.e) = M.A + M.e - M.u + M.z - M.j * M.H := by rw [hV]; exact div_mul_cancel₀ _ je.ne'
    have G1 : (N.b * (1 - N.f) + N.d * (N.m - N.a)) / (N.i * N.b - N.d) = -V := by
      have h1 : N.b * (1 - N.f) + N.d * (N.m - N.a) = -(N.d * N.b * (M.A + M.e - M.u + M.z - M.j * M.H)) := by rw [hf, hm, ha]; ring
      have h2 : N.i * N.b - N.d = N.d * N.b * (M.j - M.e) := by linear_combination N.b * hi + N.d * hb
      rw [h1, h2, ← eV, div_eq_iff (mul_pos db je).ne']; ring
    have VU : V * M.W < M.T * (M.A + M.e) := by
      refine lt_of_mul_lt_mul_right (a := M.j - M.e) ?_ je.le
      have := Sh.NU
      rw [← eV] at this; linarith
    have Vβ : 0 < M.a₀ * V - M.Q := by
      refine pos_of_mul_pos_left (b := M.j - M.e) ?_ je.le
      have := Sh.QN
      rw [← eV] at this; linarith
    rw [G1, eβ, en] at W
    have e2 : (N.a - 1 - N.m) / N.b = M.A - M.u := by rw [sub_div, eA, mub]
    have e3 : (1 + N.m) / N.b = M.e + M.u := by rw [add_div, ee, mub]
    have e4 : (N.b + N.a - N.m - -V) / (N.b * (- -V - M.Q / M.a₀)) = (1 + M.A + M.e - M.u + M.e * V) * M.a₀ / (M.a₀ * V - M.Q) := by
      have h1 : N.b + N.a - N.m - -V = N.b * (1 + M.A + M.e - M.u + M.e * V) := by rw [ha, hm]; linear_combination -V * hb
      have h2 : - -V - M.Q / M.a₀ = (M.a₀ * V - M.Q) / M.a₀ := by field_simp
      rw [h1, h2]
      have := b0.ne'
      have := Vβ.ne'
      field_simp
    rw [e2, e3, e4, hs1] at W
    exact nine_of a00 Vβ VU T0 e0 v0 (by linarith [Sh.AZ, Sh.tX, Sh.n0, Sh.tδ, Sh.t0, Sh.se, Sh.vZ]) Sh.t0 Sh.F0 da dQ du dW dF Sh.l0 (not_lt.1 W)
  · intro A0
    by_contra! h
    refine S ?_
    have e2 : (N.f - N.d * N.s1) / (1 - N.i) = 1 + M.t / M.ρ := by
      rw [div_eq_iff i1.ne']
      have h1 : (N.f - N.d * N.s1) - (1 - N.i) = N.d * (M.δ - M.t + M.j * M.h) := by rw [hf, hs1, hi, dH, dz]; ring
      have h2 : N.d * (M.δ - M.t + M.j * M.h) = M.t / M.ρ * (1 - N.i) := by
        rw [div_mul_eq_mul_div, eq_div_iff ρ0.ne']; linear_combination -e1
      linear_combination h1 + h2
    have e3 : (N.s0 - N.s1) * ((N.f - N.d * N.s1) / (1 - N.i)) / N.s1 = M.L₀ := by
      rw [e2, hs0, hs1, dz, CornerLetters.L₀, CornerFive.step]; ring
    have e5 : (N.c + N.k - 1) / N.J / (1 - N.m / N.b) = M.Q / (M.a₀ * M.v) := by
      rw [eβ, mub, du, sub_sub_cancel, div_div]
    have e6 : (1 + N.d - N.f) / N.i = M.Z / M.j + M.H := by
      rw [div_eq_iff L.i0.ne', hf, hi, dZ]
      have := j0.ne'
      field_simp; ring
    have e7 : (1 + M.t / M.ρ) * M.z / (M.n + M.t) = 1 + M.t / M.ρ + M.L₀ := by
      rw [CornerLetters.L₀, CornerFive.step, dz]
      have := s0.ne'
      field_simp; ring
    rw [e3, e2, e5, e6, mub, hs0, hs1, e7, hH]
    refine ⟨A0, ?_⟩
    generalize M.Q / (M.a₀ * M.v) = r at h ⊢
    have xy : M.Z / M.j * (M.j / M.Z) = 1 := by
      have := j0.ne'
      have := Z0.ne'
      field_simp
    generalize M.j / M.Z = y at h xy
    have x0 := div_pos Z0 j0
    generalize M.Z / M.j = x at xy x0 ⊢
    have h1 := mul_lt_mul_of_pos_left h x0
    rw [dz] at h1 ⊢
    linear_combination h1 - ((M.H - M.L₀) * (M.t / M.ρ + M.h + M.L₀) + r * (M.H * (M.δ - M.t) + M.L₀ * (M.u - (M.n + M.δ)))) * xy - (M.H - M.L₀) * dH

/-- First consequences of `CaseOneShape`. -/
structure CaseOneBasic (L : CornerLetters) : Prop where
  P0 : 0 < L.P
  τ0 : 0 < L.τ
  T0 : 0 < L.T
  T1 : L.T < 1 / 2
  TP : L.T * L.P = L.τ
  QP : L.Q * L.P = L.l * L.τ
  Q0 : 0 < L.Q
  QT : L.Q < L.T
  α0 : 0 < L.α
  αP : L.α < L.P
  δ0 : 0 < L.δ
  Z0 : 0 < L.Z
  PZ : L.P = L.Z + L.δ
  δZ : L.δ < L.Z
  v0 : 0 < L.v
  C0 : L.δ + L.Q * L.Z < L.v
  n2 : L.n < 1 / 2
  s0 : 0 < L.n + L.t
  z1 : L.z < 1
  zu : L.z < L.u
  e2 : L.e < 2 * L.z
  hh : L.α * L.h = L.δ
  h0 : 0 < L.h
  j0 : 0 < L.j
  g0 : L.a₀ * L.τ < L.v - L.l * L.τ

theorem CaseOneShape.basic {L : CornerLetters} (S : CaseOneShape L) : CaseOneBasic L := by
  obtain ⟨n0, nρ, ρ1, l0, l1, t0, tδ, vZ, se, ej, H0, tX, AZ, slope, e4, j4, N0, W0, NU, QN, F0, six, ten⟩ := S
  have dP : L.P = 1 - L.n := rfl
  have dτ : L.τ = L.ρ - L.n := rfl
  have dQ : L.Q = L.l * L.T := rfl
  have da : L.a₀ = 1 - L.Q := rfl
  have dα : L.α = L.a₀ * L.P := rfl
  have dz : L.z = L.n + L.δ := rfl
  have dZ : L.Z = 1 - L.z := rfl
  have du : L.u = 1 - L.v := rfl
  have P0 : 0 < L.P := by linarith
  have τ0 : 0 < L.τ := by linarith
  have TP : L.T * L.P = L.τ := div_mul_cancel₀ _ P0.ne'
  have T0 : 0 < L.T := div_pos τ0 P0
  have T1 : L.T ≤ 1 := (div_le_one P0).2 (by linarith)
  have QP : L.Q * L.P = L.l * L.τ := by rw [dQ, ← TP]; ring
  have Q0 : 0 < L.Q := mul_pos l0 T0
  have QT : L.Q < L.T := by rw [dQ]; exact mul_lt_of_lt_one_left T0 l1
  have a0 : 0 < L.a₀ := by linarith
  have α0 : 0 < L.α := mul_pos a0 P0
  have αP : L.α < L.P := by rw [dα]; exact mul_lt_of_lt_one_left P0 (by linarith)
  have δ0 := t0.trans tδ
  have zu : L.z < L.u := by linarith
  have Z0 : 0 < L.Z := by
    refine pos_of_mul_pos_right (a := L.a₀) ?_ a0.le
    linarith
  have PZ : L.P = L.Z + L.δ := by linarith
  have aZ : L.a₀ * L.Z = L.Z - L.Q * L.Z := by rw [da]; ring
  have QZ := mul_pos Q0 Z0
  have C0 : L.δ + L.Q * L.Z < L.v := by linarith
  have δZ : L.δ < L.Z := by linarith
  have e0 : 0 < L.e := by linarith
  have z0 : 0 < L.z := by linarith
  have τq : 0 < L.τ - L.l * L.τ := by linarith [mul_pos (sub_pos.2 l1) τ0]
  have e2 : L.e < 2 * L.z := by
    refine lt_of_mul_lt_mul_right (a := L.Z) ?_ Z0.le
    have h1 := mul_pos e0 τq
    have h2 := mul_pos (show 0 < 2 * L.Z - L.α by linarith) z0
    linarith
  have hh : L.α * L.h = L.δ := mul_div_cancel₀ _ α0.ne'
  have n2 : L.n < 1 / 2 := by
    have h1 : L.n * L.n < L.ρ * L.j := mul_lt_mul'' nρ (by linarith) n0.le n0.le
    have h2 : L.a₀ * L.Z ≤ L.P := by linarith
    have h3 : L.α * (L.a₀ * L.Z) ≤ L.P * L.P := mul_le_mul αP.le h2 (mul_pos a0 Z0).le P0.le
    have : L.n < L.P := lt_of_mul_self_lt_mul_self₀ P0.le (by linarith)
    linarith
  -- `v - Q Z` bounds `X + d0`
  have low : L.δ < L.τ → L.T * L.Z < (1 - L.T) * (L.v - L.Q * L.Z) := by
    intro h
    have ez : L.e < L.z := by
      by_contra! c
      have h1 := mul_le_mul_of_nonneg_right c (show 0 ≤ L.Z + L.τ - L.l * L.τ by linarith)
      have h2 := mul_pos z0 (show 0 < L.Z + L.τ - L.l * L.τ - L.α by
        have : L.α = L.P - L.l * L.τ := by rw [dα, da, ← QP]; ring
        linarith)
      linarith
    have h1 := mul_le_mul_of_nonneg_left (show L.A - L.u + L.z ≤ L.v - L.Q * L.Z by linarith) (sub_nonneg.2 T1)
    linarith
  have T2 : L.T < 1 / 2 := by
    rcases le_or_gt L.τ L.δ with h | h
    · refine lt_of_mul_lt_mul_right (a := L.P) ?_ P0.le
      linarith
    · have h1 := low h
      have h2 := mul_le_mul_of_nonneg_left (show L.v - L.Q * L.Z ≤ L.Z by linarith) (sub_nonneg.2 T1)
      refine lt_of_mul_lt_mul_right (a := L.Z) ?_ Z0.le
      linarith
  have g0 : L.a₀ * L.τ < L.v - L.l * L.τ := by
    have h1 : L.v - L.l * L.τ = L.v - L.Q * L.Z - L.Q * L.δ := by rw [← QP, PZ]; ring
    rw [h1]
    rcases le_or_gt L.τ L.δ with h | h
    · have h2 := mul_le_mul_of_nonneg_left h a0.le
      have h3 : L.a₀ * L.δ = L.δ - L.Q * L.δ := by rw [da]; ring
      linarith
    · have h2 := low h
      have h3 : L.τ < L.v - L.Q * L.Z := by
        refine lt_of_mul_lt_mul_left (a := 1 - L.T) ?_ (sub_nonneg.2 T1)
        have h4 := mul_pos T0 (show 0 < L.Z - L.P + L.τ by linarith)
        have h5 := congrArg (L.T * ·) TP
        linarith
      have h4 := mul_pos Q0 (sub_pos.2 h)
      have h5 : L.a₀ * L.τ = L.τ - L.Q * L.τ := by rw [da]; ring
      linarith
  exact ⟨P0, τ0, T0, T2, TP, QP, Q0, QT, α0, αP, δ0, Z0, PZ, δZ, by linarith, C0, n2, by linarith, by linarith, zu, e2, hh, div_pos δ0 α0, e0.trans ej, g0⟩

/-- `(1 - J) δ / c ≤ t (...)`, without `j`. -/
theorem CaseOneShape.slope' {L : CornerLetters} (S : CaseOneShape L) : L.ρ * L.δ ≤ L.t * (L.ρ + L.a₀ * L.Z) := by
  have B := S.basic
  have := mul_pos (S.n0.trans S.nρ) (mul_pos B.j0 B.h0)
  linarith [S.slope]

/-- The bound for `X + s0 - s1` from the third row of `Nums.CornerLeft`. -/
theorem CaseOneShape.twelve {L : CornerLetters} (S : CaseOneShape L) :
    L.P * L.v ≤ L.l * (L.ρ + L.v / L.Z * L.δ) ∧ L.P * (L.A - L.u + L.z) ≤ L.l * ((1 + L.τ) * L.n + (L.v / L.Z + L.τ) * L.δ) := by
  have B := S.basic
  have Z0 := B.Z0
  have h1 : L.P * L.v ≤ L.l * (L.ρ + L.v / L.Z * L.δ) := by
    refine le_of_mul_le_mul_right ?_ Z0
    have : L.v / L.Z * L.Z = L.v := div_mul_cancel₀ _ Z0.ne'
    linear_combination S.ten - L.l * L.δ * this
  refine ⟨h1, ?_⟩
  have h2 : L.A - L.u + L.z < L.v - L.Q * L.Z := by
    have h3 := S.AZ
    have : L.a₀ * L.Z = L.Z - L.Q * L.Z := by simp only [CornerFive.a₀]; ring
    have : L.u = 1 - L.v := rfl
    have : L.Z = 1 - L.z := rfl
    linarith
  have h3 := mul_lt_mul_of_pos_left h2 B.P0
  have h4 : L.P * (L.Q * L.Z) = L.l * L.τ * L.Z := by rw [← B.QP]; ring
  have h5 : L.Z = 1 - L.n - L.δ := by simp only [CornerFive.Z, CornerFive.z]; ring
  have h6 : L.τ = L.ρ - L.n := rfl
  rw [mul_sub, h4, h5] at h3
  linear_combination h3 + h1 - L.l * h6

/-- The failure of `Nums.FarRow`, with a smaller left side. -/
theorem CaseOne.nine' {L : CornerLetters} (S : CaseOne L) : L.t * L.u * (L.A + L.e) ≤ L.T * ((L.e + L.u) * (L.A - L.u + (L.n + L.t)) * L.F) := by
  have B := S.toCaseOneShape.basic
  have F0 := S.F0
  have T0 := B.T0
  have t0 := S.t0
  have X0 : 0 < L.A - L.u + (L.n + L.t) := by linarith [S.tX]
  have u0 : 0 < L.u := by linarith [B.zu, B.δ0, S.n0, show L.z = L.n + L.δ from rfl]
  have U0 : 0 < L.A + L.e := by linarith [S.tX, S.se]
  have h1 := mul_pos (mul_pos t0 (mul_pos T0 B.v0)) U0
  have h2 := mul_pos (mul_pos t0 B.v0) S.W0
  have h3 := mul_pos (mul_pos t0 (show 0 < 1 - (L.n + L.t) by linarith [S.tδ, B.z1, show L.z = L.n + L.δ from rfl])) (mul_pos T0 F0)
  have h4 := mul_pos (mul_pos (mul_pos T0 B.s0) X0) F0
  linarith [S.nine]

/-- `Nums.SqueezeWindow` fails, with fewer products. -/
theorem CaseOne.fourteen {L : CornerLetters} (S : CaseOne L) (L0 : 0 ≤ L.L₀) (A0 : 0 < L.H - L.L₀) :
    L.Z * (L.v - L.l * L.τ) / (L.α * L.v) ≤ L.L₀ + (L.δ - L.t) * (L.Q / (L.a₀ * L.v)) +
      L.j * L.H / L.Z * (L.t / L.ρ + L.h + 2 * L.L₀ + (L.δ - L.t) * (L.Q / (L.a₀ * L.v))) := by
  have B := S.toCaseOneShape.basic
  have h := S.fifteen A0
  have Z0 := B.Z0
  have a0 : 0 < L.a₀ := by have := B.QT; have := B.T1; simp only [CornerFive.a₀]; linarith
  have v0 := B.v0
  have α0 := B.α0
  have ρ0 : 0 < L.ρ := S.n0.trans S.nρ
  have e1 : L.Z * (L.v - L.l * L.τ) / (L.α * L.v) = L.H - (L.u - L.z) * (L.Q / (L.a₀ * L.v)) := by
    have h1 : L.Q / (L.a₀ * L.v) = L.l * L.τ / (L.α * L.v) := by
      have := B.P0
      rw [← B.QP, CornerFive.α]; field_simp
    have h2 : L.H = (L.α - L.δ) / L.α := by simp only [CornerFive.H, CornerFive.h]; field_simp
    have h3 : L.α = L.Z + L.δ - L.l * L.τ := by rw [← B.QP, CornerFive.α, CornerFive.a₀, ← B.PZ]; ring
    have h4 : L.u - L.z = L.Z - L.v := by simp only [CornerFive.u, CornerFive.Z]; ring
    rw [h1, h2, h4]; field_simp
    rw [h3]; ring
  have low : 0 ≤ L.Z * (L.v - L.l * L.τ) / (L.α * L.v) := by
    have := B.g0
    have := mul_pos a0 B.τ0
    exact div_nonneg (mul_nonneg Z0.le (by linarith)) (mul_pos α0 v0).le
  have y0 : 0 < L.j / L.Z := div_pos B.j0 Z0
  have G0 : 0 ≤ L.t / L.ρ + L.h + L.L₀ := add_nonneg (add_pos (div_pos S.t0 ρ0) B.h0).le L0
  have h5 := mul_nonneg y0.le (mul_nonneg L0 (add_nonneg G0 low))
  have e2 : L.j * L.H / L.Z = L.j / L.Z * L.H := by ring
  have e3 : L.u - (L.n + L.t) = L.u - L.z + (L.δ - L.t) := by simp only [CornerFive.z]; ring
  rw [e1] at h5 ⊢
  rw [e3] at h
  rw [e2]
  generalize L.Q / (L.a₀ * L.v) = r at *
  linear_combination h + h5

/-- The first bounds of `t`. -/
theorem CaseOne.t_le {L : CornerLetters} (S : CaseOne L) : L.t * L.u ≤ L.T * ((L.e + L.u) * (L.A - L.u + (L.n + L.t))) ∧
    L.t ≤ 3 * L.T * (L.A - L.u + (L.n + L.t)) := by
  have B := S.toCaseOneShape.basic
  have X0 : 0 < L.A - L.u + (L.n + L.t) := by linarith [S.tX, S.t0]
  have dz : L.z = L.n + L.δ := rfl
  have u0 : 0 < L.u := by linarith [B.zu, B.δ0, S.n0]
  have U0 : 0 < L.A + L.e := by linarith [S.tX, S.se, S.t0]
  have e0 : 0 < L.e := by linarith [S.se, S.n0, S.t0]
  have FU : L.F ≤ L.A + L.e := by
    have h1 := mul_pos S.l0 S.W0
    have h2 := mul_pos B.Q0 U0
    simp only [CornerLetters.F, CornerFive.a₀]; linarith
  have h1 : L.t * L.u ≤ L.T * ((L.e + L.u) * (L.A - L.u + (L.n + L.t))) := by
    refine le_of_mul_le_mul_right ?_ U0
    have h3 := mul_le_mul_of_nonneg_left FU (mul_pos B.T0 (mul_pos (add_pos e0 u0) X0)).le
    linarith [S.nine']
  refine ⟨h1, le_of_mul_le_mul_right ?_ u0⟩
  have h4 := mul_pos (mul_pos B.T0 X0) (show 0 < 2 * L.u - L.e by linarith [B.e2, B.zu])
  linarith

/-- The first bounds of the letters for `(1 - J) / c ≤ 1 / 50`. -/
theorem CaseOne.small_aux {L : CornerLetters} (S : CaseOne L) (hρ : L.ρ ≤ 1 / 50) : L.ρ * L.δ ≤ 1.02 * L.t ∧ L.A - L.u + (L.n + L.t) ≤ 1.12 * (L.l * L.n) ∧
    L.δ ≤ 1.3 * L.n ∧ 0.954 ≤ L.Z ∧ L.e ≤ 0.049 ∧ 0.98 * L.v ≤ L.ρ + 0.1115 * L.δ := by
  have B := S.toCaseOneShape.basic
  have sl := S.toCaseOneShape.slope'
  obtain ⟨tv, tw⟩ := S.toCaseOneShape.twelve
  obtain ⟨nn, n3⟩ := S.t_le
  obtain ⟨⟨n0, nρ, ρ1, l0, l1, t0, tδ, vZ, se, ej, H0, tX, AZ, slope, e4, j4, N0, W0, NU, QN, F0, six, ten⟩, _, _⟩ := S
  obtain ⟨P0, τ0, T0, T1, TP, QP, Q0, QT, α0, αP, δ0, Z0, PZ, δZ, v0, C0, n2, s0, z1, zu, e2, hh, h0, j0, g0⟩ := B
  have dP : L.P = 1 - L.n := rfl
  have dτ : L.τ = L.ρ - L.n := rfl
  have da : L.a₀ = 1 - L.Q := rfl
  have dα : L.α = L.a₀ * L.P := rfl
  have dz : L.z = L.n + L.δ := rfl
  have dZ : L.Z = 1 - L.z := rfl
  have du : L.u = 1 - L.v := rfl
  have ρ0 : 0 < L.ρ := by linarith
  have e0 : 0 < L.e := by linarith
  have hP : 0.98 ≤ L.P := by linarith
  have Tρ : L.T ≤ L.ρ := by
    refine le_of_mul_le_mul_right ?_ P0
    linarith [mul_nonneg n0.le (sub_nonneg.2 ρ1), congrArg (L.ρ * ·) dP]
  have ha : 0.98 ≤ L.a₀ := by linarith
  have ha1 : L.a₀ < 1 := by linarith
  have hα : 0.9604 ≤ L.α := by rw [dα]; linarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hP)]
  obtain ⟨X, hX⟩ : ∃ X, X = L.A - L.u + (L.n + L.t) := ⟨_, rfl⟩
  rw [← hX] at nn n3
  have X0 : 0 < X := by linarith
  have eX : L.A - L.u + L.z = X + L.δ - L.t := by rw [hX, dz]; ring
  rw [eX] at tw
  obtain ⟨y, hy⟩ : ∃ y, y = L.v / L.Z := ⟨_, rfl⟩
  rw [← hy] at tv tw
  have yZ : y * L.Z = L.v := by rw [hy]; exact div_mul_cancel₀ _ Z0.ne'
  have y0 : 0 < y := hy ▸ div_pos v0 Z0
  have y1 : y < 1 := by rw [hy]; exact (div_lt_one Z0).2 vZ
  have ln := mul_pos l0 n0
  have ln1 : L.l * L.n < L.n := mul_lt_of_lt_one_left n0 l1
  have lδ : L.l * L.δ < L.δ := mul_lt_of_lt_one_left δ0 l1
  have lδ0 := mul_pos l0 δ0
  have Xd : 0 < X + L.δ - L.t := by linarith
  have tw1 : 0.98 * (X + L.δ - L.t) ≤ 1.02 * (L.l * L.n) + (y + 0.02) * L.δ := by
    have h1 := mul_nonneg (sub_nonneg.2 hP) Xd.le
    have h2 := mul_nonneg (show 0 ≤ 0.02 - L.τ by linarith) ln.le
    have h3 := mul_nonneg (show 0 ≤ 0.02 - L.τ by linarith) lδ0.le
    have h4 := mul_nonneg (show 0 ≤ y + 0.02 by linarith) (sub_pos.2 lδ).le
    linarith
  have aZ : L.a₀ * L.Z ≤ 1 := by linarith [mul_pos (sub_pos.2 ha1) Z0]
  have sl1 : L.ρ * L.δ ≤ 1.02 * L.t := by
    linarith [mul_nonneg t0.le (show 0 ≤ 1.02 - (L.ρ + L.a₀ * L.Z) by linarith)]
  have eZ : L.e * L.Z ≤ L.z := by
    have h1 := mul_pos e0 (mul_pos (sub_pos.2 l1) τ0)
    have h2 := mul_pos (show 0 < 1 - L.α by linarith) (show 0 < L.z by linarith)
    linarith
  -- first round
  have t1 : L.t ≤ 3 * L.ρ * X := by linarith [mul_nonneg (sub_nonneg.2 Tρ) X0.le]
  have t2 : L.t ≤ 0.06 * X := by linarith [mul_nonneg (sub_nonneg.2 hρ) X0.le]
  have d1 : L.δ ≤ 3.06 * X := by
    refine le_of_mul_le_mul_left ?_ ρ0
    linarith
  have X1 : X ≤ 1.28 * (L.l * L.n) := by
    linarith [mul_nonneg (sub_pos.2 y1).le δ0.le]
  have d2 : L.δ ≤ 3.92 * L.n := by linarith
  have Z1 : 0.9016 ≤ L.Z := by linarith
  have e3 : L.e ≤ 0.1092 := by
    by_contra! c
    linarith [mul_le_mul c.le Z1 (by norm_num) e0.le]
  have v1 : L.v ≤ 0.1005 := by
    by_contra! c
    have h1 := mul_le_mul hP c.le (by norm_num) P0.le
    have h2 := mul_pos (sub_pos.2 l1) (add_pos ρ0 (mul_pos y0 δ0))
    have h3 := mul_nonneg (sub_pos.2 y1).le δ0.le
    linarith
  have y2 : y ≤ 0.1115 := by
    by_contra! c
    linarith [mul_le_mul c.le Z1 (by norm_num) y0.le]
  -- second round
  have X2 : X ≤ 1.12 * (L.l * L.n) := by
    linarith [mul_nonneg (sub_nonneg.2 y2) δ0.le]
  have t3 : L.t ≤ 1.13 * L.ρ * X := by
    have h1 : L.t ≤ 1.13 * (L.T * X) := by
      refine le_of_mul_le_mul_right ?_ (show 0 < L.u by linarith)
      linarith [mul_nonneg (mul_pos T0 X0).le (show 0 ≤ 1.13 * L.u - (L.e + L.u) by linarith)]
    linarith [mul_nonneg (sub_nonneg.2 Tρ) X0.le]
  have d3 : L.δ ≤ 1.16 * X := by
    refine le_of_mul_le_mul_left ?_ ρ0
    linarith [mul_pos ρ0 X0]
  have d4 : L.δ ≤ 1.3 * L.n := by linarith
  have Z2 : 0.954 ≤ L.Z := by linarith
  have e5 : L.e ≤ 0.049 := by
    by_contra! c
    linarith [mul_le_mul c.le Z2 (by norm_num) e0.le]
  have v2' : 0.98 * L.v ≤ L.ρ + 0.1115 * L.δ := by
    have h1 := mul_nonneg (sub_nonneg.2 hP) v0.le
    have h2 := mul_pos (sub_pos.2 l1) (add_pos ρ0 (mul_pos y0 δ0))
    have h3 := mul_nonneg (sub_nonneg.2 y2) δ0.le
    linarith
  exact ⟨sl1, hX ▸ X2, d4, Z2, e5, v2'⟩

/-- The failure of `Nums.FarRow` bounds `t` by a small multiple of `n k / c` if `(1 - J) / c ≤ 1 / 50`. -/
theorem CaseOne.small {L : CornerLetters} (S : CaseOne L) (hρ : L.ρ ≤ 1 / 50) : L.t ≤ 0.35 * L.τ * L.n := by
  have B := S.toCaseOneShape.basic
  obtain ⟨sl1, X2, d4, Z2, e5, v2'⟩ := S.small_aux hρ
  have n1 := S.nine'
  obtain ⟨⟨n0, nρ, ρ1, l0, l1, t0, tδ, vZ, se, ej, H0, tX, AZ, slope, e4, j4, N0, W0, NU, QN, F0, six, ten⟩, _, _⟩ := S
  obtain ⟨P0, τ0, T0, T1, TP, QP, Q0, QT, α0, αP, δ0, Z0, PZ, δZ, v0, C0, n2, s0, z1, zu, e2, hh, h0, j0, g0⟩ := B
  have dP : L.P = 1 - L.n := rfl
  have dτ : L.τ = L.ρ - L.n := rfl
  have da : L.a₀ = 1 - L.Q := rfl
  have dz : L.z = L.n + L.δ := rfl
  have du : L.u = 1 - L.v := rfl
  have dZ : L.Z = 1 - L.z := rfl
  have dW : L.W = L.u + L.T * (L.v - L.e) := rfl
  have dF : L.F = L.a₀ * (L.A + L.e) - L.l * L.W := rfl
  have e0 : 0 < L.e := by linarith
  have hP : 0.98 ≤ L.P := by linarith
  have Tρ : L.T ≤ L.ρ := by
    refine le_of_mul_le_mul_right ?_ P0
    linarith [mul_nonneg n0.le (sub_nonneg.2 ρ1), congrArg (L.ρ * ·) dP]
  have aZ : L.a₀ * L.Z ≤ 1 := by linarith [mul_pos Q0 Z0, show L.a₀ * L.Z = L.Z - L.Q * L.Z by rw [da]; ring]
  have v2 : L.v ≤ 0.0234 := by linarith
  obtain ⟨X, hX⟩ : ∃ X, X = L.A - L.u + (L.n + L.t) := ⟨_, rfl⟩
  rw [← hX] at X2 n1
  have X0 : 0 < X := by linarith
  -- the gain
  have U0 : 0 < L.A + L.e := by linarith
  have WU : 0.88 * (L.A + L.e) ≤ L.W := by
    have h1 := mul_le_mul (show L.T ≤ 0.02 by linarith) e5 e0.le (by norm_num)
    have h2 := mul_pos T0 v0
    rw [dW]; linarith
  have FU : L.F ≤ (L.A + L.e) * (1 - 0.88 * L.l) := by
    have h1 := mul_le_mul_of_nonneg_left WU l0.le
    have h2 := mul_pos Q0 U0
    rw [dF, da]; linarith
  have t4 : L.t ≤ 1.052 * (L.T * X * (1 - 0.88 * L.l)) := by
    refine le_of_mul_le_mul_right ?_ (mul_pos (show 0 < L.u by linarith) U0)
    have h1 := mul_le_mul_of_nonneg_left FU (mul_pos (mul_pos T0 X0) (add_pos e0 (show 0 < L.u by linarith))).le
    have h2 := mul_nonneg (mul_pos (mul_pos (mul_pos T0 X0) (show 0 < 1 - 0.88 * L.l by linarith)) U0).le (show 0 ≤ 1.052 * L.u - (L.e + L.u) by linarith)
    linarith
  have t5 : L.t ≤ 0.35 * L.τ * L.n := by
    have h1 := mul_nonneg (mul_pos T0 (show 0 < 1 - 0.88 * L.l by linarith)).le (sub_nonneg.2 X2)
    have h2 := mul_nonneg (mul_pos T0 n0).le (sq_nonneg (1.76 * L.l - 1))
    have h3 := mul_nonneg (mul_pos T0 n0).le (sub_nonneg.2 hP)
    have h4 := congrArg (L.n * ·) TP
    linarith [mul_pos T0 n0]
  exact t5

/-- **`(1 - J) / c > 1 / 50`.** -/
theorem CaseOne.ρ_big {L : CornerLetters} (S : CaseOne L) : 1 / 50 < L.ρ := by
  by_contra! hρ
  have B := S.toCaseOneShape.basic
  have t5 := S.small hρ
  obtain ⟨sl1, X2, d4, Z2, e5, v2'⟩ := S.small_aux hρ
  have F4 := S.fourteen
  obtain ⟨⟨n0, nρ, ρ1, l0, l1, t0, tδ, vZ, se, ej, H0, tX, AZ, slope, e4, j4, N0, W0, NU, QN, F0, six, ten⟩, _, _⟩ := S
  obtain ⟨P0, τ0, T0, T1, TP, QP, Q0, QT, α0, αP, δ0, Z0, PZ, δZ, v0, C0, n2, s0, z1, zu, e2, hh, h0, j0, g0⟩ := B
  have dP : L.P = 1 - L.n := rfl
  have dτ : L.τ = L.ρ - L.n := rfl
  have da : L.a₀ = 1 - L.Q := rfl
  have dα : L.α = L.a₀ * L.P := rfl
  have dz : L.z = L.n + L.δ := rfl
  have dH : L.H = 1 - L.h := rfl
  have ρ0 : 0 < L.ρ := by linarith
  have hP : 0.98 ≤ L.P := by linarith
  have Tρ : L.T ≤ L.ρ := by
    refine le_of_mul_le_mul_right ?_ P0
    linarith [mul_nonneg n0.le (sub_nonneg.2 ρ1), congrArg (L.ρ * ·) dP]
  have ha : 0.98 ≤ L.a₀ := by linarith
  have hα : 0.9604 ≤ L.α := by rw [dα]; linarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hP)]
  have X3 : L.A - L.u + (L.n + L.t) ≤ 1.12 * L.n := by linarith [mul_lt_of_lt_one_left n0 l1]
  clear X2 slope e4 j4 W0 NU QN F0 six ten ej se vZ AZ e2 zu z1 n2 C0 δZ PZ T1 TP nρ ρ1
  obtain ⟨x, hx⟩ : ∃ x, x = L.τ / L.ρ := ⟨_, rfl⟩
  have xρ : x * L.ρ = L.τ := by rw [hx]; exact div_mul_cancel₀ _ ρ0.ne'
  have x0 : 0 < x := hx ▸ div_pos τ0 ρ0
  have x1 : x ≤ 1 := by rw [hx]; exact (div_le_one ρ0).2 (by linarith)
  have xn := mul_pos x0 n0
  have xn1 : x * L.n ≤ 0.02 * x := by linarith [mul_nonneg x0.le (show 0 ≤ 0.02 - L.n by linarith)]
  have xn2 : x * L.n ≤ L.n := mul_le_of_le_one_left n0.le x1
  have δx : L.δ ≤ 0.357 * (x * L.n) := by
    refine le_of_mul_le_mul_left ?_ ρ0
    have : L.ρ * (0.357 * (x * L.n)) = 0.357 * (L.τ * L.n) := by rw [← xρ]; ring
    rw [this]; linarith
  have Bx : L.t / L.ρ ≤ 0.007 * x := by
    rw [div_le_iff₀ ρ0]
    have h1 := mul_nonneg τ0.le (show 0 ≤ 0.02 - L.n by linarith)
    linarith
  have hx1 : L.h ≤ 0.0075 * x := by
    refine le_of_mul_le_mul_left ?_ α0
    rw [hh]
    linarith [mul_nonneg (sub_nonneg.2 hα) x0.le]
  have v3 : L.v ≤ 1.07 * L.ρ := by linarith
  have eL : L.L₀ * (L.n + L.t) = (L.δ - L.t) * (1 + L.t / L.ρ) := div_mul_cancel₀ _ s0.ne'
  have B0 : 0 < L.t / L.ρ := div_pos t0 ρ0
  have L0 : 0 ≤ L.L₀ := div_nonneg (mul_nonneg (by linarith) (by linarith)) s0.le
  have Lx : L.L₀ ≤ 0.36 * x := by
    refine le_of_mul_le_mul_right ?_ s0
    rw [eL]
    have h1 := mul_nonneg δ0.le (show 0 ≤ 0.007 - L.t / L.ρ by linarith)
    have h2 := mul_pos t0 B0
    have h3 := mul_pos x0 t0
    linarith
  have r1 : (L.δ - L.t) * (L.Q / (L.a₀ * L.v)) ≤ 0.0075 * x := by
    have h1 : L.Q / (L.a₀ * L.v) ≤ 1.05 := by
      rw [div_le_iff₀ (mul_pos (by linarith) v0)]
      refine le_of_mul_le_mul_right ?_ P0
      rw [QP]
      have h2 : 1.05 * (L.a₀ * L.v) * L.P = 1.05 * (L.α * L.v) := by rw [dα]; ring
      have h3 := mul_nonneg (sub_nonneg.2 hα) v0.le
      have h4 := mul_pos (show 0 < L.a₀ by linarith) τ0
      rw [h2]; linarith
    have h2 : 0 ≤ L.Q / (L.a₀ * L.v) := (div_pos Q0 (mul_pos (by linarith) v0)).le
    linarith [mul_nonneg (sub_pos.2 tδ).le (sub_nonneg.2 h1)]
  have F5 := F4 L0 (by linarith)
  have k1 : L.j * L.H / L.Z ≤ 0.084 := by
    rw [div_le_iff₀ Z0]; linarith
  have low : 0.88 * x ≤ L.Z * (L.v - L.l * L.τ) / (L.α * L.v) := by
    rw [le_div_iff₀ (mul_pos α0 v0)]
    have a0 : 0 < L.a₀ := by linarith
    have h1 := mul_lt_mul_of_pos_left g0 Z0
    have h2 := mul_nonneg (mul_pos a0 τ0).le (sub_nonneg.2 Z2)
    have h3 := mul_nonneg (mul_pos x0 a0).le (sub_nonneg.2 v3)
    have h4 := mul_nonneg (mul_pos (mul_pos x0 a0) v0).le (show 0 ≤ 1 - L.P by linarith)
    have h5 : x * L.a₀ * L.ρ = L.a₀ * L.τ := by rw [← xρ]; ring
    have h6 : 0.88 * x * (L.α * L.v) = 0.88 * (x * L.a₀ * L.v * L.P) := by rw [dα]; ring
    rw [h6]; linarith [mul_pos a0 τ0]
  have up := mul_le_mul k1 (show L.t / L.ρ + L.h + 2 * L.L₀ + (L.δ - L.t) * (L.Q / (L.a₀ * L.v)) ≤ 0.75 * x by linarith)
    (by have := (div_pos Q0 (mul_pos (show 0 < L.a₀ by linarith) v0)).le
        have := mul_nonneg (sub_pos.2 tδ).le this
        linarith) (by norm_num)
  linarith

/-- `F / (c U + v W + (1 - s) T F)` increases with `U` and decreases with `W`. -/
theorem quotient_mono {a l u v T U W F U' W' F' s E X X' t : ℝ} (hF : F = a * U - l * W) (hF' : F' = a * U' - l * W') (c0 : 0 ≤ u + T * v) (v0 : 0 ≤ v)
    (l0 : 0 ≤ l) (a0 : 0 ≤ a) (T0 : 0 < T) (F0 : 0 < F) (F0' : 0 < F') (UW : W' * U ≤ W * U') (XX : X ≤ X') (hE : 0 < E) (t0 : 0 ≤ t)
    (h : t * ((u + T * v) * U + v * W + (1 - s) * (T * F)) ≤ T * (E * X * F)) :
    t * ((u + T * v) * U' + v * W' + (1 - s) * (T * F')) ≤ T * E * F' * X' := by
  have h1 : F * ((u + T * v) * U' + v * W' + (1 - s) * (T * F')) ≤ F' * ((u + T * v) * U + v * W + (1 - s) * (T * F)) := by
    have p1 := mul_nonneg (mul_nonneg c0 l0) (sub_nonneg.2 UW)
    have p2 := mul_nonneg (mul_nonneg v0 a0) (sub_nonneg.2 UW)
    rw [hF, hF']; linear_combination p1 + p2
  refine le_of_mul_le_mul_left ?_ F0
  have p1 := mul_le_mul_of_nonneg_left h1 t0
  have p2 := mul_le_mul_of_nonneg_left h F0'.le
  have p3 := mul_le_mul_of_nonneg_left XX (mul_pos (mul_pos (mul_pos T0 hE) F0') F0).le
  linarith

/-- The bounds of `e` and of the numbers that are monotone in `e` and `A + e`. -/
structure CaseOneBounds (L : CornerLetters) : Prop where
  eU1 : L.e < L.eU
  UU1 : L.A + L.e ≤ L.UU
  WL1 : L.WL ≤ L.W
  Teu : L.T * L.eU < L.u
  WL0 : 0 < L.WL
  F1 : L.F ≤ L.a₀ * L.UU - L.l * L.WL

theorem CaseOneShape.bounds {L : CornerLetters} (S : CaseOneShape L) : CaseOneBounds L := by
  have B := S.basic
  obtain ⟨n0, nρ, ρ1, l0, l1, t0, tδ, vZ, se, ej, H0, tX, AZ, slope, e4, j4, N0, W0, NU, QN, F0, six, ten⟩ := S
  obtain ⟨P0, τ0, T0, T1, TP, QP, Q0, QT, α0, αP, δ0, Z0, PZ, δZ, v0, C0, n2, s0, z1, zu, e2, hh, h0, j0, g0⟩ := B
  have da : L.a₀ = 1 - L.Q := rfl
  have dz : L.z = L.n + L.δ := rfl
  have dZ : L.Z = 1 - L.z := rfl
  have du : L.u = 1 - L.v := rfl
  have dW : L.W = L.u + L.T * (L.v - L.e) := rfl
  have dF : L.F = L.a₀ * (L.A + L.e) - L.l * L.W := rfl
  have dUU : L.UU = L.a₀ * L.Z + L.eU := rfl
  have dWL : L.WL = L.u + L.T * (L.v - L.eU) := rfl
  have ρ0 : 0 < L.ρ := by linarith
  have a0 : 0 < L.a₀ := by linarith
  have e0 : 0 < L.e := by linarith
  have u0 : 0 < L.u := by linarith
  have aZ0 := mul_pos a0 Z0
  have aZ : L.a₀ * L.Z = L.Z - L.Q * L.Z := by rw [da]; ring
  have QZ := mul_pos Q0 Z0
  have τq := mul_pos (sub_pos.2 l1) τ0
  have den0 : 0 < L.Z + L.τ - L.l * L.τ := by linarith
  have eU1 : L.e < L.eU := (lt_div_iff₀ den0).2 e4
  have eU2 : L.eU < 2 * L.z := by
    rw [CornerFive.eU, div_lt_iff₀ den0]
    have h1 := mul_pos (show 0 < L.z by linarith) τq
    have h2 := mul_pos (show 0 < 2 * L.Z - L.α by linarith) (show 0 < L.z by linarith)
    linarith
  have eU0 : 0 < L.eU := e0.trans eU1
  have T1' : 0 < 1 - L.T := by linarith
  have U0 : 0 < L.A + L.e := by linarith
  have UU1 : L.A + L.e ≤ L.UU := by linarith
  have UU0 : 0 < L.UU := by linarith
  have WL1 : L.WL ≤ L.W := by
    rw [dWL, dW]; linarith [mul_pos T0 (sub_pos.2 eU1)]
  have Teu : L.T * L.eU < L.u := by
    have h1 := mul_lt_mul'' T1 (show L.eU < 2 * L.u by linarith) T0.le eU0.le
    linarith
  have WL0 : 0 < L.WL := by rw [dWL]; linarith [mul_pos T0 v0]
  have F1 : L.F ≤ L.a₀ * L.UU - L.l * L.WL := by
    rw [dF]
    linarith [mul_le_mul_of_nonneg_left UU1 a0.le, mul_le_mul_of_nonneg_left WL1 l0.le]
  exact ⟨eU1, UU1, WL1, Teu, WL0, F1⟩

/-- The lower bound of `j`. -/
theorem CaseOneShape.jL_le {L : CornerLetters} (S : CaseOneShape L) :
    L.n + (L.δ + L.n * L.h) * (L.WL / (L.H * L.WL + L.T * L.UU)) ≤ L.j := by
  have B := S.basic
  obtain ⟨eU1, UU1, WL1, Teu, WL0, F1⟩ := S.bounds
  obtain ⟨n0, nρ, ρ1, l0, l1, t0, tδ, vZ, se, ej, H0, tX, AZ, slope, e4, j4, N0, W0, NU, QN, F0, six, ten⟩ := S
  obtain ⟨P0, τ0, T0, T1, TP, QP, Q0, QT, α0, αP, δ0, Z0, PZ, δZ, v0, C0, n2, s0, z1, zu, e2, hh, h0, j0, g0⟩ := B
  have dz : L.z = L.n + L.δ := rfl
  have dH : L.H = 1 - L.h := rfl
  have e0 : 0 < L.e := by linarith
  have en : L.n ≤ L.e := by linarith
  have U0 : 0 < L.A + L.e := by linarith
  have UU0 : 0 < L.UU := by linarith
  have UW : L.WL * (L.A + L.e) ≤ L.W * L.UU := mul_le_mul WL1 UU1 U0.le W0.le
  have q0 : 0 < L.H * L.W + L.T * (L.A + L.e) := add_pos (mul_pos H0 W0) (mul_pos T0 U0)
  have q0' : 0 < L.H * L.WL + L.T * L.UU := add_pos (mul_pos H0 WL0) (mul_pos T0 UU0)
  have h1 : L.WL / (L.H * L.WL + L.T * L.UU) ≤ L.W / (L.H * L.W + L.T * (L.A + L.e)) := by
    rw [div_le_div_iff₀ q0' q0]
    linarith [mul_le_mul_of_nonneg_left UW T0.le]
  have h2 : L.n * L.h ≤ L.e * L.h := mul_le_mul_of_nonneg_right en h0.le
  have h3 : L.n + (L.δ + L.n * L.h) * (L.WL / (L.H * L.WL + L.T * L.UU)) ≤ L.e + (L.δ + L.e * L.h) * (L.W / (L.H * L.W + L.T * (L.A + L.e))) :=
    add_le_add en (mul_le_mul (by linarith) h1 (div_pos WL0 q0').le (by linarith [mul_pos e0 h0]))
  refine h3.trans ?_
  rw [← mul_div_assoc, ← le_sub_iff_add_le', div_le_iff₀ q0]
  have h4 := mul_pos (show 0 < L.A - L.u + L.n by linarith) W0
  rw [dz] at NU
  rw [dH] at NU ⊢
  linarith

/-- The upper bound of `t` from the failure of `Nums.FarRow`. -/
theorem CaseOne.t_upper {L : CornerLetters} (S : CaseOne L) :
    L.t * (L.u + L.T * L.v + L.v * L.r + (1 - (L.n + L.t)) * L.X) ≤ (L.u + L.eU - (L.n + L.t)) * L.X * (L.C + L.t) := by
  have B := S.toCaseOneShape.basic
  obtain ⟨eU1, UU1, WL1, Teu, WL0, F1⟩ := S.toCaseOneShape.bounds
  obtain ⟨⟨n0, nρ, ρ1, l0, l1, t0, tδ, vZ, se, ej, H0, tX, AZ, slope, e4, j4, N0, W0, NU, QN, F0, six, ten⟩, nine, fifteen⟩ := S
  obtain ⟨P0, τ0, T0, T1, TP, QP, Q0, QT, α0, αP, δ0, Z0, PZ, δZ, v0, C0, n2, s0, z1, zu, e2, hh, h0, j0, g0⟩ := B
  have da : L.a₀ = 1 - L.Q := rfl
  have dz : L.z = L.n + L.δ := rfl
  have dZ : L.Z = 1 - L.z := rfl
  have du : L.u = 1 - L.v := rfl
  have dF : L.F = L.a₀ * (L.A + L.e) - L.l * L.W := rfl
  have dC : L.C = L.v - L.δ - L.Q * L.Z := rfl
  have a0 : 0 < L.a₀ := by linarith
  have u0 : 0 < L.u := by linarith
  have aZ : L.a₀ * L.Z = L.Z - L.Q * L.Z := by rw [da]; ring
  have CX : L.A - L.u + L.n < L.C := by linarith
  have U0 : 0 < L.A + L.e := by linarith
  have UU0 : 0 < L.UU := by linarith
  have UW : L.WL * (L.A + L.e) ≤ L.W * L.UU := mul_le_mul WL1 UU1 U0.le W0.le
  obtain ⟨F', hF'⟩ : ∃ F', F' = L.a₀ * L.UU - L.l * L.WL := ⟨_, rfl⟩
  have FU0 : 0 < F' := by linarith
  -- first the larger `e` in `E`
  have h1 : L.t * ((L.u + L.T * L.v) * (L.A + L.e) + L.v * L.W + (1 - (L.n + L.t)) * (L.T * L.F)) ≤
      L.T * ((L.u + L.eU - (L.n + L.t)) * (L.A - L.u + (L.n + L.t)) * L.F) := by
    refine nine.trans ?_
    have := mul_pos (mul_pos (mul_pos T0 (sub_pos.2 eU1)) (show 0 < L.A - L.u + (L.n + L.t) by linarith)) F0
    linarith
  have h2 := quotient_mono dF hF' (by linarith [mul_pos T0 v0]) v0.le l0.le a0.le T0 F0 FU0 UW (show L.A - L.u + (L.n + L.t) ≤ L.C + L.t by linarith)
    (show 0 < L.u + L.eU - (L.n + L.t) by linarith) t0.le h1
  have hr : L.r * L.UU = L.WL := div_mul_cancel₀ _ UU0.ne'
  have hX : L.X * L.UU = L.T * F' := by rw [CornerFive.X, hF', ← hr]; ring
  refine le_of_mul_le_mul_right ?_ UU0
  linear_combination h2 + (L.t * L.v) * hr + (L.t * (1 - (L.n + L.t)) - (L.u + L.eU - (L.n + L.t)) * (L.C + L.t)) * hX

/-- The facts for the cover. -/
theorem caseOneFacts_of_caseOne {L : CornerLetters} (S : CaseOne L) : CaseOneFacts L.toCornerFive L.t L.j := by
  have B := S.toCaseOneShape.basic
  have D := S.toCaseOneShape.bounds
  have h6 := S.toCaseOneShape.jL_le
  have h9 := S.t_upper
  have ρ50 := S.ρ_big
  obtain ⟨tv, _⟩ := S.toCaseOneShape.twelve
  obtain ⟨⟨n0, nρ, ρ1, l0, l1, t0, tδ, vZ, se, ej, H0, tX, AZ, slope, e4, j4, N0, W0, NU, QN, F0, six, ten⟩, nine, fifteen⟩ := S
  obtain ⟨P0, τ0, T0, T1, TP, QP, Q0, QT, α0, αP, δ0, Z0, PZ, δZ, v0, C0, n2, s0, z1, zu, e2, hh, h0, j0, g0⟩ := B
  have da : L.a₀ = 1 - L.Q := rfl
  have dz : L.z = L.n + L.δ := rfl
  have dZ : L.Z = 1 - L.z := rfl
  have du : L.u = 1 - L.v := rfl
  have aZ : L.a₀ * L.Z = L.Z - L.Q * L.Z := by rw [da]; ring
  have eU1 := D.eU1
  have QZ := mul_pos Q0 Z0
  exact ⟨n0, nρ, ρ50.le, ρ1, l0, l1, δ0, by linarith, by linarith, vZ.le, H0, T1.le, by linarith, g0.le, by linarith, D.WL0, h6, t0, tδ.le, slope, by linarith, j4.le, h9, fifteen⟩

/-- **If `CaseOneFacts` has no solution, `Nums.FarRow` holds for every shape in the case**, also if the corner is on the far wall. -/
theorem farRow_of_no_facts (h : ∀ (L : CornerFive) (t j : ℝ), ¬ CaseOneFacts L t j) {N : Nums} (L : N.Label) (F : N.LowFCorner) (C : N.CornerLeft) (S : ¬ N.SqueezeWindow)
    (B : (N.b * (1 - N.f) + N.d * (N.m - N.a)) * (N.b * N.J - (1 - N.c)) + (N.i * N.b - N.d) * (N.b * N.k + (N.a - N.m) * (1 - N.c)) ≤ 0) : N.FarRow :=
  Classical.byContradiction fun W => h _ _ _ (caseOneFacts_of_caseOne (caseOne_of_class L F C B S W))

end MinimalityExtra.PentagonalBipyramid
