module

public import MinimalityExtra.TricappedCapDirectionRows
public import MinimalityExtra.PathInTheBasePlane
public import MinimalityExtra.TricappedInequalities.Statements1
public import MinimalityExtra.TricappedInequalities.Statements2

@[expose] public section

open scoped RealInnerProductSpace
open Finset MinimalityExtra Minimality.TricappedViews Minimality.TricappedInterval

namespace Minimality.TricappedRows

/-! ### The sum of the rows -/

/-- The five rows `R₁` to `R₅` in the products `gᵢⱼ` of the edges `l`, `m`, `w` at the hub. `R₃` is the corner `l` against the hub. -/
theorem baseLine_alg {s p q t h he g11 g22 g33 g12 g13 g23 : ℝ} (s0 : 0 < s) (sp : s < p) (p1 : p < 1) (t0 : 0 < t) (h0 : 0 < h) (h1 : h < 1) (he1 : he < 1)
    (E : 0 < p + q - 1) (D : g13 < g12) (N : g23 < g33)
    (R1 : 0 ≤ (1 - h) * g11 + p * g22 - h * q * g33 - (1 + p * (1 - h)) * g12 + (h - q * (1 - h)) * g13 + (q - h * p) * g23)
    (R2 : 0 ≤ g11 - p * t / h * g22 + (1 - p) * t * g33 + (t / h - p) * g12 - (t + 1 - p) * g13 + (p * t - (1 - p) * t / h) * g23)
    (R3 : 0 ≤ -(1 - he) * g11 + g12 - he * g13)
    (R4 : 0 ≤ s * g22 - (1 - s) * g33 - g12 + g13 + (1 - 2 * s) * g23)
    (R5 : 0 ≤ -p * g22 + q * g33 + g12 - g13 + (p - q) * g23)
    (c : s * q - p * (1 - s) ≤ 0 ∨
      (s * q - p * (1 - s)) * (t * (1 - he) * (p * (1 - p) - (p - s) * q) - s * t * (1 - he) * h * (1 - p) + s * (1 - he) * (1 - p) * (p + q) * h
        + s * he * ((1 - h) * t + (p + q) * h)) < p * (p + q - 1) * (p - s) * (1 - s + h * s) * t * (1 - he)) : False := by
  set lW := (p + q) * h / t with hlW
  set w3 := ((1 - h) + lW) / (1 - he) with hw3
  set CV := (p * (1 - p) - (p - s) * q) / s - h * (1 - p) + (1 - p) * lW + ((1 - h) + lW) * he / (1 - he) with hCV
  set z := p * (p + q - 1) * (1 - s + h * s) / s with hz
  have d1 : 0 < 1 - he := by linarith
  have p0 : 0 < p := s0.trans sp
  have k : 0 < 1 - s + h * s := by
    have := mul_pos h0 s0
    linarith
  have z0 : 0 < z := div_pos (mul_pos (mul_pos p0 E) k) s0
  have lW0 : 0 < lW := div_pos (mul_pos (by linarith) h0) t0
  have S4 : ∀ w : ℝ,
      (((1 - h) * g11 + p * g22 - h * q * g33 - (1 + p * (1 - h)) * g12 + (h - q * (1 - h)) * g13 + (q - h * p) * g23)
      + lW * (g11 - p * t / h * g22 + (1 - p) * t * g33 + (t / h - p) * g12 - (t + 1 - p) * g13 + (p * t - (1 - p) * t / h) * g23)
      + w3 * (-(1 - he) * g11 + g12 - he * g13)
      + p * (p + q - 1) / s * (s * g22 - (1 - s) * g33 - g12 + g13 + (1 - 2 * s) * g23))
      + w * (-p * g22 + q * g33 + g12 - g13 + (p - q) * g23)
      + p * w / s * (s * g22 - (1 - s) * g33 - g12 + g13 + (1 - 2 * s) * g23)
      = (CV - w * (p - s) / s) * (g12 - g13) + (w * (s * q - p * (1 - s)) / s - z) * (g33 - g23) := by
    intro w
    have := s0.ne'
    have := t0.ne'
    have := h0.ne'
    have := d1.ne'
    rw [hw3, hCV, hz, hlW]
    field_simp
    ring
  have pos : ∀ w : ℝ, 0 ≤ w → 0 ≤ (CV - w * (p - s) / s) * (g12 - g13) + (w * (s * q - p * (1 - s)) / s - z) * (g33 - g23) := by
    intro w w0
    rw [← S4]
    have a3 : 0 ≤ w3 := div_nonneg (by linarith) d1.le
    have a4 : 0 ≤ p * (p + q - 1) / s := (div_pos (mul_pos p0 E) s0).le
    have a5 : 0 ≤ p * w / s := div_nonneg (mul_nonneg p0.le w0) s0.le
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg R1 (mul_nonneg lW0.le R2)) (mul_nonneg a3 R3)) (mul_nonneg a4 R4))
      (mul_nonneg w0 R5)) (mul_nonneg a5 R4)
  have D0 : 0 < g12 - g13 := sub_pos.2 D
  have N0 : 0 < g33 - g23 := sub_pos.2 N
  have ps : 0 < p - s := sub_pos.2 sp
  rcases le_or_gt (s * q - p * (1 - s)) 0 with nu | nu
  · set w := s * (|CV| + 1) / (p - s) with hw
    have w0 : 0 ≤ w := div_nonneg (mul_nonneg s0.le (by positivity)) ps.le
    have e : CV - w * (p - s) / s = CV - |CV| - 1 := by
      have := s0.ne'
      have := ps.ne'
      rw [hw]; field_simp; ring
    have c1 : (CV - w * (p - s) / s) * (g12 - g13) < 0 := mul_neg_of_neg_of_pos (by rw [e]; linarith [le_abs_self CV]) D0
    have c2 : (w * (s * q - p * (1 - s)) / s - z) * (g33 - g23) ≤ 0 := by
      have : w * (s * q - p * (1 - s)) / s ≤ 0 := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos w0 nu) s0.le
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) N0.le
    linarith [pos w w0]
  · have c := c.resolve_left (not_le.2 nu)
    set ν := s * q - p * (1 - s) with hν
    set w := p * (p + q - 1) * (1 - s + h * s) / ν with hw
    have w0 : 0 ≤ w := div_nonneg (mul_nonneg (mul_pos p0 E).le k.le) nu.le
    have e2 : w * ν / s - z = 0 := by rw [hw, hz, div_mul_cancel₀ _ nu.ne', sub_self]
    have e1 : (CV - w * (p - s) / s) * (s * t * (1 - he) * ν) =
        ν * (t * (1 - he) * (p * (1 - p) - (p - s) * q) - s * t * (1 - he) * h * (1 - p) + s * (1 - he) * (1 - p) * (p + q) * h
        + s * he * ((1 - h) * t + (p + q) * h)) - p * (p + q - 1) * (p - s) * (1 - s + h * s) * t * (1 - he) := by
      have := s0.ne'
      have := t0.ne'
      have := d1.ne'
      have := nu.ne'
      rw [hw, hCV, hlW]
      field_simp
    have c1 : CV - w * (p - s) / s < 0 := by
      have m : 0 < s * t * (1 - he) * ν := mul_pos (mul_pos (mul_pos s0 t0) d1) nu
      by_contra hc
      have := mul_nonneg (not_lt.1 hc) m.le
      linarith
    have := pos w w0
    rw [e2, zero_mul, add_zero] at this
    linarith [mul_neg_of_neg_of_pos c1 D0]

/-- The hypotheses of `baseLine_alg` on the numbers of the shape hold for the example `ex30` below (the rows and the two signs of the metric cannot, by the theorem). -/
example : let s : ℝ := 9444 / 10000; let p : ℝ := 9933 / 10000; let q : ℝ := 8548 / 10000; let t : ℝ := 1632 / 10000; let h : ℝ := 2495 / 10000
    let he : ℝ := 85252653 / 28424676653
    0 < s ∧ s < p ∧ p < 1 ∧ 0 < t ∧ 0 < h ∧ h < 1 ∧ he < 1 ∧ 0 < p + q - 1 ∧
    (s * q - p * (1 - s)) * (t * (1 - he) * (p * (1 - p) - (p - s) * q) - s * t * (1 - he) * h * (1 - p) + s * (1 - he) * (1 - p) * (p + q) * h
      + s * he * ((1 - h) * t + (p + q) * h)) < p * (p + q - 1) * (p - s) * (1 - s + h * s) * t * (1 - he) := by norm_num

/-! ### In the letters -/

/-- **The rows along the base plane contradict each other.** `he` is `η`, or the smaller number that row B allows. -/
theorem baseLine_closed {L : Letters} {he : ℝ} (S : Shape L) (G : Gram L) (R : Rows30 L)
    (hB : L.d1 + L.d3 - 1 < L.b32 → (1 + L.b32 - L.d3 - L.d1) * (L.g11 - L.g13) ≤ (L.b32 - L.b12) * (L.g12 - L.g13))
    (hhe : he = L.η ∨ L.d1 + L.d3 - 1 < L.b32 ∧ he * (L.b32 - L.b12) = L.d1 + L.d3 - 1 - L.b12)
    (c : L.s * L.q - L.p * (1 - L.s) ≤ 0 ∨
      (L.s * L.q - L.p * (1 - L.s)) * (L.t * (1 - he) * (L.p * (1 - L.p) - (L.p - L.s) * L.q) - L.s * L.t * (1 - he) * L.η * (1 - L.p)
        + L.s * (1 - he) * (1 - L.p) * (L.p + L.q) * L.η + L.s * he * ((1 - L.η) * L.t + (L.p + L.q) * L.η))
      < L.p * (L.p + L.q - 1) * (L.p - L.s) * (1 - L.s + L.η * L.s) * L.t * (1 - he)) : False := by
  have P := S.pos
  have T := S.ratios
  obtain ⟨g33, g12⟩ := basicRows S G R
  have qs := quadW S R le_rfl T.sp.le
  have qp := quadW S R T.sp.le le_rfl
  have ql := quadL S R
  have r3 : 0 ≤ L.dot L.uL vy := by
    have k := R.p132.capAgainstBase (show L.d3 ≤ L.b32 from S.h32.le)
    rw [h_swap, show perm132 5 = 5 by decide, h_five P] at k
    have := mul_nonneg k P.lam.le
    rwa [div_mul_cancel₀ _ P.lam.ne'] at this
  have hη : L.η < 1 := T.hr.trans T.r1
  have hk : L.k = L.t / L.η := by
    unfold Letters.k Letters.η Letters.t
    have := P.b31.ne'
    have := P.b32.ne'
    have := P.d3.ne'
    field_simp
  have R1 := ql.2
  have R2 := qp.2.1
  have R4 := qs.2.2.1
  have R5 := r3
  have R3 : he < 1 ∧ 0 ≤ -(1 - he) * L.g11 + L.g12 - he * L.g13 := by
    rcases hhe with rfl | ⟨b, e⟩
    · have := ql.1
      simp only [Letters.dot] at this
      exact ⟨hη, by linear_combination this⟩
    · have m : 0 < L.b32 - L.b12 := by linarith [S.h12, S.d3]
      have e' : (L.b32 - L.b12) * (1 - he) = 1 + L.b32 - L.d3 - L.d1 := by linear_combination -e
      refine ⟨sub_pos.1 (pos_of_mul_pos_right (by rw [e']; linarith) m.le), ?_⟩
      refine nonneg_of_mul_nonneg_right ?_ m
      have := hB b
      rw [← e'] at this
      linear_combination this
  simp only [Letters.dot, Letters.uL, Letters.uW, vw, vy, hk] at R1 R2 R4 R5
  refine baseLine_alg (g11 := L.g11) (g22 := L.g22) (g33 := L.g33) (g12 := L.g12) (g13 := L.g13) (g23 := L.g23)
    T.s0 T.sp T.p1 T.t0 T.h0 hη R3.1 (by linarith [T.sp, T.tq, T.st]) g12 g33 ?_ ?_ R3.2 ?_ ?_ c
  · linear_combination R1
  · linear_combination R2
  · linear_combination R4
  · linear_combination R5

end Minimality.TricappedRows

/-! ### The theorem -/

open Minimality.TricappedRows Minimality.PathInTheBasePlane

theorem MinimalityExtra.tricappedWithRowsAlongBaseLocally : TricappedWithRowsAlongBaseLocally := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ p q s t h he hS n1 n2 n3 c1 c2 c3 h12 h13 h23 ep eq es et eh hhe ν A B c
  replace hS : Solid x := hS
  let L : Letters := ⟨d₁, b₁₂, b₁₃, d₂, b₂₁, b₂₃, d₃, b₃₁, b₃₂, ⟪x 1 - x 0, x 1 - x 0⟫, ⟪x 2 - x 0, x 2 - x 0⟫, ⟪x 3 - x 0, x 3 - x 0⟫,
    ⟪x 1 - x 0, x 2 - x 0⟫, ⟪x 1 - x 0, x 3 - x 0⟫, ⟪x 2 - x 0, x 3 - x 0⟫⟩
  have M : Model x L := ⟨hS.injective, hS, n1, n2, n3, rfl, rfl, rfl, rfl, rfl, rfl⟩
  by_contra hN
  have hB : d₁ + d₃ - 1 < b₃₂ → (1 + b₃₂ - d₃ - d₁) * (L.g11 - L.g13) ≤ (b₃₂ - b₁₂) * (L.g12 - L.g13) := fun g =>
    not_lt.1 fun l => hN (tricappedWithCornerAtLevelOfHubLocally x _ _ _ _ _ _ _ _ _ hS n1 n2 n3 h12.le h13.le h23.le
      (Or.inr ⟨by linarith, g⟩) l)
  refine hN (isLocallyRupert_of_shape (L := L) (fun S G R => ?_) M c1 c2 c3 h12 h13 h23)
  have P := S.pos
  have d1 : d₁ ≠ 0 := P.d1.ne'
  have b21 : b₂₁ ≠ 0 := P.b21.ne'
  have b31 : b₃₁ ≠ 0 := P.b31.ne'
  have b32 : b₃₂ ≠ 0 := P.b32.ne'
  have fp : L.p = p := by change b₁₂ / d₁ = p; rw [div_eq_iff d1, mul_comm, ep]
  have fq : L.q = q := by change b₁₃ / d₁ = q; rw [div_eq_iff d1, mul_comm, eq]
  have fs : L.s = s := by change d₂ / b₂₁ = s; rw [div_eq_iff b21, mul_comm, es]
  have ft : L.t = t := by change d₃ / b₃₁ = t; rw [div_eq_iff b31, mul_comm, et]
  have fh : L.η = h := by change d₃ / b₃₂ = h; rw [div_eq_iff b32, mul_comm, eh]
  refine baseLine_closed (he := he) S G R hB (by rw [fh]; exact hhe) ?_
  rw [fp, fq, fs, ft, fh]
  exact c

namespace Minimality.TricappedRows

/-! ### An example -/

/-- A solid with the numbers `d = 1.1705, 1.1447, 1.0007`, `p, q, r = .9933, .8548, .8633`, `s, t, h = .9444, .1632, .2495`. -/
noncomputable def ex30 : Fin 7 → ℝ³ :=
  ![0, !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1],
    !₂[3120933125 / 5162004839, 2041428000 / 5162004839, -509336286 / 5162004839],
    !₂[-23410000 / 39854021, 23253153 / 39854021, 20010868 / 39854021],
    !₂[286175000000 / 485329956311, -270263670000 / 485329956311, 233318626311 / 485329956311]]

theorem ex30_solid : Solid ex30 := by
  have key : ∀ (f : Finset (Fin 7)) (a c e : ℝ), (∀ i ∈ f, ∀ j, (j ∈ f → ⟪!₂[a, c, e], ex30 j⟫ = ⟪!₂[a, c, e], ex30 i⟫) ∧ (j ∉ f → ⟪!₂[a, c, e], ex30 j⟫ < ⟪!₂[a, c, e], ex30 i⟫)) →
      ∃ m, IsOuterNormal ex30 f m := fun f a c e h => ⟨_, h⟩
  intro f hf
  simp only [faces, mem_insert, mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  on_goal 1 => refine key _ 0 (-499) (-2000) ?_
  on_goal 2 => refine key _ 0 (-8633) (-10000) ?_
  on_goal 3 => refine key _ (-102) 0 (-625) ?_
  on_goal 4 => refine key _ (-2137) 0 (-2500) ?_
  on_goal 5 => refine key _ (-9933) (-10000) 0 ?_
  on_goal 6 => refine key _ (-2361) (-2500) 0 ?_
  on_goal 7 => refine key _ 1 1 1 ?_
  on_goal 8 => refine key _ 10007 10007 7 ?_
  on_goal 9 => refine key _ 11447 1447 11447 ?_
  on_goal 10 => refine key _ 341 2341 2341 ?_
  all_goals
    intro i hi j
    fin_cases i <;> first | (exact absurd hi (by decide)) | (fin_cases j <;> simp [ex30, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)

theorem ex30_numbers : IsCapWithNumbers ex30 1 2 3 5 (2341 / 2000) (23253153 / 20000000) (5002717 / 5000000) ∧
    IsCapWithNumbers ex30 2 1 3 6 (11447 / 10000) (11447 / 9444) (98821951 / 100000000) ∧
    IsCapWithNumbers ex30 3 1 2 4 (10007 / 10000) (10007 / 1632) (10007 / 2495) := by
  refine ⟨?_, ?_, ?_⟩ <;> · unfold IsCapWithNumbers; ext l; fin_cases l <;> norm_num [ex30]

/-- Every linear image of the example is locally Rupert. -/
theorem ex30_isLocallyRupert (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (ex30 i)) := by
  obtain ⟨n1, n2, n3⟩ := ex30_numbers
  have lin : ∀ {i j k p : Fin 7} {d b c : ℝ}, IsCapWithNumbers ex30 i j k p d b c → IsCapWithNumbers (fun i => A (ex30 i)) i j k p d b c :=
    fun h => by
      have := congrArg A h
      simp only [map_add, map_smul] at this
      exact this
  have solid : ∀ f ∈ faces, ∃ m, IsOuterNormal (fun i => A (ex30 i)) f m := fun f hf => by
    obtain ⟨m, hm⟩ := ex30_solid f hf
    refine ⟨LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) m, ?_⟩
    have e : ∀ v, ⟪LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) m, A v⟫ = ⟪m, v⟫ := fun v => by
      rw [LinearMap.adjoint_inner_left]; simp
    intro i hi j
    simp only [e]
    exact hm i hi j
  exact tricappedWithRowsAlongBaseLocally _ _ _ _ _ _ _ _ _ _ (9933 / 10000) (8548 / 10000) (9444 / 10000) (1632 / 10000) (2495 / 10000)
    (85252653 / 28424676653) solid (lin n1) (lin n2) (lin n3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num⟩) (Or.inr (by norm_num))

end Minimality.TricappedRows
