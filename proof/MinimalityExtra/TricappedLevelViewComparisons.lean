module

public import MinimalityExtra.TricappedSweepViews
public import MinimalityExtra.BipyramidSweepRows
public import MinimalityExtra.LinearMotion

@[expose] public section

/-!
# A tetrahedron with three caps: comparisons of heights at views with two level corners

The hub is `0`, `l`, `m`, `w` are the vectors from the hub to `1`, `2`, `3`, and the view `vec x v` is `v 0 • l + v 1 • m + v 2 • w`.

* `form`: the signs of the ten faces in the view `vec x v` are the signs of ten linear forms in `v`.
* `row`: if the outline of the views next to `v` (on one side) is a quadrilateral, and one of its diagonals is in front there, then in the
  view `vec x v` each corner of the diagonal in front is not lower than each corner of the other diagonal.
* `H13`, `H16`, `H24`, `H25`, `H46`, `H19`: six comparisons.
-/

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality.TricappedViews Minimality.TricappedInterval Minimality.HubInFront Minimality.TricappedSweep

namespace Minimality.LevelCornerRows

variable {x : Fin 7 → ℝ³} {d : Fin 7 → ℝ} {b : Fin 7 → Fin 7 → ℝ} {E F G : ℝ³}

/-- The ten faces. -/
def face : Fin 10 → Finset (Fin 7) := ![{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}, {1, 2, 3}]

/-- Up to positive factors, the products of the outer normals of the ten faces with `vec x v`. -/
def form (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) (v : Fin 3 → ℝ) : Fin 10 → ℝ :=
  ![-(d 3 * v 1 + b 3 2 * v 2), -(d 2 * v 2 + b 2 3 * v 1), -(d 3 * v 0 + b 3 1 * v 2), -(d 1 * v 2 + b 1 3 * v 0), -(d 1 * v 1 + b 1 2 * v 0),
    -(d 2 * v 0 + b 2 1 * v 1), d 3 * (v 0 + v 1 + v 2) - v 2, d 2 * (v 0 + v 1 + v 2) - v 1, d 1 * (v 0 + v 1 + v 2) - v 0, v 0 + v 1 + v 2]

/-- `1` for a visible face, `-1` for a hidden one. -/
def sg (s : Bool) : ℝ := if s then 1 else -1

theorem form_add (v z : Fin 3 → ℝ) (t : ℝ) (i : Fin 10) : form d b (fun n => v n + t * z n) i = form d b v i + t * form d b z i := by
  fin_cases i <;> simp [form] <;> ring

theorem facing (Fr : Frame x d b E F G) (v : Fin 3 → ℝ) (i : Fin 10) (m : ℝ³) (hm : IsOuterNormal x (face i) m) :
    ∃ K : ℝ, 0 < K ∧ ⟪m, vec x v⟫ = K * form d b v i := by
  have ce : ⟪E, vec x v⟫ = v 0 := by
    simp only [vec, inner_add_right, real_inner_smul_right, Fr.e1, Fr.e2, Fr.e3]; ring
  have cf : ⟪F, vec x v⟫ = v 1 := by
    simp only [vec, inner_add_right, real_inner_smul_right, Fr.f1, Fr.f2, Fr.f3]; ring
  have cg : ⟪G, vec x v⟫ = v 2 := by
    simp only [vec, inner_add_right, real_inner_smul_right, Fr.g1, Fr.g2, Fr.g3]; ring
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ := Fr.signs
  simp only [E2] at s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
  fin_cases i
  · obtain ⟨K, K0, k⟩ := s7 m hm
    exact ⟨K, K0, by rw [k]; simp [form, *]; exact Or.inl (by ring)⟩
  · obtain ⟨K, K0, k⟩ := s5 m hm
    exact ⟨K, K0, by rw [k]; simp [form, *]; exact Or.inl (by ring)⟩
  · obtain ⟨K, K0, k⟩ := s6 m hm
    exact ⟨K, K0, by rw [k]; simp [form, *]; exact Or.inl (by ring)⟩
  · obtain ⟨K, K0, k⟩ := s3 m hm
    exact ⟨K, K0, by rw [k]; simp [form, *]; exact Or.inl (by ring)⟩
  · obtain ⟨K, K0, k⟩ := s2 m hm
    exact ⟨K, K0, by rw [k]; simp [form, *]; exact Or.inl (by ring)⟩
  · obtain ⟨K, K0, k⟩ := s4 m hm
    exact ⟨K, K0, by rw [k]; simp [form, *]; exact Or.inl (by ring)⟩
  · obtain ⟨K, K0, k⟩ := s10 m hm
    exact ⟨K, K0, by rw [k]; simp [form, *]; ring⟩
  · obtain ⟨K, K0, k⟩ := s9 m hm
    exact ⟨K, K0, by rw [k]; simp [form, *]; ring⟩
  · obtain ⟨K, K0, k⟩ := s8 m hm
    exact ⟨K, K0, by rw [k]; simp [form, *]; ring⟩
  · obtain ⟨K, K0, k⟩ := s1 m hm
    exact ⟨K, K0, by rw [k]; simp [form, *]; ring⟩

/-- Positive, or zero and increasing. -/
def Pos (s t : ℝ) : Prop := 0 < s ∨ s = 0 ∧ 0 < t

theorem of_pos {s t : ℝ} (h : 0 < s) : Pos s t := Or.inl h

theorem Pos.ev {s t : ℝ} (h : Pos s t) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < s + ε * t := by
  rcases h with h | ⟨h, k⟩
  · have c : Continuous fun ε : ℝ => s + ε * t := by fun_prop
    exact nhdsWithin_le_nhds (c.continuousAt.eventually (lt_mem_nhds (by simpa using h)))
  · exact eventually_nhdsWithin_of_forall fun ε (e : 0 < ε) => by rw [h, zero_add]; exact mul_pos e k

theorem ev_nonneg {s t : ℝ} (h : 0 < s ∨ s = 0 ∧ 0 ≤ t) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ s + ε * t := by
  rcases h with h | ⟨h, k⟩
  · exact (Pos.ev (Or.inl h)).mono fun _ h => h.le
  · exact eventually_nhdsWithin_of_forall fun ε (e : 0 < ε) => by rw [h, zero_add]; exact mul_nonneg e.le k

/-- **One comparison from a quadrilateral outline.** `σ` are the signs of the ten faces in the views `v + ε z` with small `ε > 0`. The four edges of
`r` are between a visible and a hidden face. `c k` are the coordinates of the corner `r k`. The numbers `A`, `B` (for `r 1`, `r 3`) and `C`, `D`
(for `r 0`, `r 2`), each of the form `s + ε t`, show that the diagonal from `r 1` to `r 3` is in front. -/
theorem row (hS : Solid x) (Fr : Frame x d b E F G) (hN : ¬ IsLocallyRupert (univ.image x)) (r : Fin 4 → Fin 7) (hr : Function.Injective r)
    (σ : Fin 10 → Bool)
    (sides : ∀ k : Fin 4, ∃ i j : Fin 10, σ i = true ∧ σ j = false ∧ r k ∈ face i ∧ r (k + 1) ∈ face i ∧ r k ∈ face j ∧ r (k + 1) ∈ face j ∧
      ∀ n ∈ face i, n ∈ face j → n = r k ∨ n = r (k + 1))
    (v z : Fin 3 → ℝ) (signs : ∀ i, Pos (sg (σ i) * form d b v i) (sg (σ i) * form d b z i))
    (c : Fin 4 → Fin 3 → ℝ) (hc : ∀ k, x (r k) - x 0 = vec x (c k))
    (A A' B B' C C' D D' : ℝ) (hA : 0 < A ∨ A = 0 ∧ 0 ≤ A') (hB : 0 < B ∨ B = 0 ∧ 0 ≤ B') (hC : 0 < C ∨ C = 0 ∧ 0 ≤ C')
    (hD : 0 < D ∨ D = 0 ∧ 0 ≤ D') (hAB : 0 < A + B) (sum : A + B = C + D) (sum' : A' + B' = C' + D')
    (cross : ∀ n, A * c 1 n + B * c 3 n - C * c 0 n - D * c 2 n = v n)
    (cross' : ∀ n, A' * c 1 n + B' * c 3 n - C' * c 0 n - D' * c 2 n = z n) :
    max ⟪x (r 0), vec x v⟫ ⟪x (r 2), vec x v⟫ ≤ min ⟪x (r 1), vec x v⟫ ⟪x (r 3), vec x v⟫ := by
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ³, w = fun ε => vec x (fun n => v n + ε * z n) := ⟨_, rfl⟩
  have cont : Continuous w := by rw [hw]; unfold vec; fun_prop
  have w0 : w 0 = vec x v := by simp [hw]
  have near : ∀ᶠ ε in 𝓝[>] (0 : ℝ), max ⟪x (r 0), w ε⟫ ⟪x (r 2), w ε⟫ ≤ min ⟪x (r 1), w ε⟫ ⟪x (r 3), w ε⟫ := by
    have cell : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, 0 < sg (σ i) * form d b v i + ε * (sg (σ i) * form d b z i) :=
      eventually_all.2 fun i => (signs i).ev
    have sAB : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (A + B) + ε * (A' + B') := Pos.ev (Or.inl hAB)
    refine (cell.and (sAB.and ((ev_nonneg hA).and ((ev_nonneg hB).and ((ev_nonneg hC).and (ev_nonneg hD)))))).mono
      fun ε ⟨k, s0, a0, b0, c0, d0⟩ => ?_
    have mem : ∀ i, face i ∈ TricappedViews.faces := fun i => by fin_cases i <;> decide
    have fac : ∀ i m, IsOuterNormal x (face i) m → ∃ K : ℝ, 0 < K ∧ ⟪m, w ε⟫ = K * form d b (fun n => v n + ε * z n) i :=
      fun i m hm => by rw [hw]; exact facing Fr _ i m hm
    have fr : ∀ i, σ i = true → Front x (face i) (w ε) := fun i h => by
      refine front_of (hS _ (mem i)) (fac i) ?_
      have := k i
      rw [form_add]
      simp only [h, sg, ite_true, one_mul] at this
      exact this
    have bk : ∀ i, σ i = false → Back x (face i) (w ε) := fun i h => by
      refine back_of (hS _ (mem i)) (fac i) ?_
      have := k i
      rw [form_add]
      simp only [h, sg, Bool.false_eq_true, ite_false, neg_one_mul] at this
      linarith
    have ne : w ε ≠ 0 := fun h => by
      obtain ⟨i, _, hi, -⟩ := sides 0
      obtain ⟨m, -, p⟩ := fr i hi
      rw [h, inner_zero_right] at p
      exact lt_irrefl _ p
    have ho : HasOutline x (w ε) r := by
      refine ⟨ne, fun k => ?_⟩
      obtain ⟨i, j, hi, hj, m1, m2, m3, m4, m5⟩ := sides k
      exact edge (fr i hi) (bk j hj) _ _ ⟨m1, m2, m3, m4, m5⟩
    obtain ⟨S, hS'⟩ : ∃ S, S = (A + B) + ε * (A' + B') := ⟨_, rfl⟩
    rw [← hS'] at s0
    have S0 := s0.ne'
    have key : (A + ε * A') • (x (r 1) - x 0) + (B + ε * B') • (x (r 3) - x 0) - (C + ε * C') • (x (r 0) - x 0)
        - (D + ε * D') • (x (r 2) - x 0) = w ε := by
      have e : ∀ n, v n + ε * z n = (A + ε * A') * c 1 n + (B + ε * B') * c 3 n - (C + ε * C') * c 0 n - (D + ε * D') * c 2 n :=
        fun n => by rw [← cross n, ← cross' n]; ring
      simp only [hw, hc, vec, e]
      module
    have sum2 : (C + ε * C') + (D + ε * D') = S := by rw [hS']; linear_combination -sum - ε * sum'
    have eA : (A + ε * A') / S ≤ 1 := (div_le_one s0).2 (by linarith)
    have eC : (C + ε * C') / S ≤ 1 := (div_le_one s0).2 (by linarith)
    have e1 : 1 - (A + ε * A') / S = (B + ε * B') / S := by field_simp; rw [hS']; ring
    have e2 : 1 - (C + ε * C') / S = (D + ε * D') / S := by field_simp; rw [← sum2]; ring
    refine SweepThroughAFace.quad_front (t := 1 / S) hS.injective hr ho hN (div_nonneg a0 s0.le) eA (div_nonneg c0 s0.le) eC (one_div_pos.2 s0) ?_
    have q : ((A + ε * A') / S) • x (r 1) + ((B + ε * B') / S) • x (r 3) - (((C + ε * C') / S) • x (r 0) + ((D + ε * D') / S) • x (r 2))
        = (1 / S) • ((A + ε * A') • (x (r 1) - x 0) + (B + ε * B') • (x (r 3) - x 0) - (C + ε * C') • (x (r 0) - x 0)
          - (D + ε * D') • (x (r 2) - x 0)) := by
      have z0 : (A + ε * A') + (B + ε * B') - (C + ε * C') - (D + ε * D') = 0 := by linear_combination sum + ε * sum'
      rw [show (A + ε * A') • (x (r 1) - x 0) + (B + ε * B') • (x (r 3) - x 0) - (C + ε * C') • (x (r 0) - x 0)
          - (D + ε * D') • (x (r 2) - x 0) = (A + ε * A') • x (r 1) + (B + ε * B') • x (r 3) - (C + ε * C') • x (r 0)
          - (D + ε * D') • x (r 2) - ((A + ε * A') + (B + ε * B') - (C + ε * C') - (D + ε * D')) • x 0 by module, z0]
      module
    rw [e1, e2, q, key]
  rw [← w0]
  have h0 : ∀ k, Tendsto (fun ε => ⟪x (r k), w ε⟫) (𝓝[>] (0 : ℝ)) (𝓝 ⟪x (r k), w 0⟫) := fun k =>
    ((continuous_const.inner cont).tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto ((h0 0).max (h0 2)) ((h0 1).min (h0 3)) near

/-! ### The shapes -/

/-- The nine numbers of the caps, in the letters `dl`, `dm`, `dw`, `a`, `bb`, `c`, `p`, `q`, `u`. -/
structure Caps (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) (dl dm dw a bb c p q u : ℝ) : Prop where
  d1 : d 1 = dl
  b12 : b 1 2 = a * dl
  b13 : b 1 3 = bb * dl
  d2 : d 2 = dm
  b21 : b 2 1 = dm / u
  b23 : b 2 3 = c * dm
  d3 : d 3 = dw
  b31 : b 3 1 = dw / p
  b32 : b 3 2 = dw / q

/-- The range of the letters. The letter `bb` is `b` in the usual notation. -/
structure Range (dl dm dw a bb c p q u : ℝ) : Prop where
  dl1 : 1 ≤ dl
  dm1 : 1 ≤ dm
  dw0 : 0 < dw
  dw1 : dw ≤ 1
  u0 : 0 < u
  u1 : u < 1
  ua : u < a
  a1 : a ≤ 1
  p0 : 0 < p
  pb : p < bb
  b1 : bb < 1
  pm : p * dm < 1
  q0 : 0 < q
  qc : q < c
  c1 : c < 1
  cb : c * dm < bb * dl
  tie : a < 1 ∨ dw < 1

variable {dl dm dw a bb c p q u : ℝ}

/-! ### The corners in coordinates -/

theorem c0 : x 0 - x 0 = vec x ![0, 0, 0] := by simp [vec]
theorem c1 : x 1 - x 0 = vec x ![1, 0, 0] := by simp [vec]
theorem c2 : x 2 - x 0 = vec x ![0, 1, 0] := by simp [vec]
theorem c3 : x 3 - x 0 = vec x ![0, 0, 1] := by simp [vec]

/-- The denominators of the three caps. -/
noncomputable def FL (dl a bb : ℝ) : ℝ := 1 - dl + a * dl + bb * dl
noncomputable def FM (dm c u : ℝ) : ℝ := 1 - dm + dm / u + c * dm
noncomputable def FW (dw p q : ℝ) : ℝ := 1 - dw + dw / p + dw / q

theorem c4 (Fr : Frame x d b E F G) (K : Caps d b dl dm dw a bb c p q u) :
    x 4 - x 0 = vec x ![dw / p / FW dw p q, dw / q / FW dw p q, -dw / FW dw p q] := by
  have e : D d b 3 1 2 = FW dw p q := by simp only [D, K.d3, K.b31, K.b32, FW]
  have D0 := e ▸ Fr.T.ck.D0
  have h := Fr.T.ck.eq
  rw [e, K.d3, K.b31, K.b32] at h
  refine smul_right_injective ℝ³ D0.ne' (h.trans ?_)
  simp only [vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_add, smul_smul, mul_div_cancel₀ _ D0.ne']
  module

theorem c5 (Fr : Frame x d b E F G) (K : Caps d b dl dm dw a bb c p q u) :
    x 5 - x 0 = vec x ![-dl / FL dl a bb, a * dl / FL dl a bb, bb * dl / FL dl a bb] := by
  have e : D d b 1 2 3 = FL dl a bb := by simp only [D, K.d1, K.b12, K.b13, FL]
  have D0 := e ▸ Fr.T.ci.D0
  have h := Fr.T.ci.eq
  rw [e, K.d1, K.b12, K.b13] at h
  refine smul_right_injective ℝ³ D0.ne' (h.trans ?_)
  simp only [vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_add, smul_smul, mul_div_cancel₀ _ D0.ne']

theorem c6 (Fr : Frame x d b E F G) (K : Caps d b dl dm dw a bb c p q u) :
    x 6 - x 0 = vec x ![dm / u / FM dm c u, -dm / FM dm c u, c * dm / FM dm c u] := by
  have e : D d b 2 1 3 = FM dm c u := by simp only [D, K.d2, K.b21, K.b23, FM]
  have D0 := e ▸ Fr.T.cj.D0
  have h := Fr.T.cj.eq
  rw [e, K.d2, K.b21, K.b23] at h
  refine smul_right_injective ℝ³ D0.ne' (h.trans ?_)
  simp only [vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_add, smul_smul, mul_div_cancel₀ _ D0.ne']
  module

/-! ### The six comparisons -/

theorem basic (R : Range dl dm dw a bb c p q u) : 0 < dl ∧ 0 < dm ∧ 0 < p ∧ 0 < bb ∧ 0 < c ∧ 0 < a :=
  ⟨zero_lt_one.trans_le R.dl1, zero_lt_one.trans_le R.dm1, R.p0, R.p0.trans R.pb, R.q0.trans R.qc, R.u0.trans R.ua⟩

theorem low {i k : Fin 7} {w : ℝ³} (h : ⟪x i, w⟫ ≤ ⟪x k, w⟫) : 0 ≤ ⟪x k - x i, w⟫ := by
  rw [inner_sub_left]; linarith

/-- Outline `0, 5, 3, 6` in the view `c l + bb m - bb c w`: the cap `6` is not lower than `3`. -/
theorem H13 (hS : Solid x) (Fr : Frame x d b E F G) (hN : ¬ IsLocallyRupert (univ.image x)) (K : Caps d b dl dm dw a bb c p q u)
    (R : Range dl dm dw a bb c p q u) : 0 ≤ ⟪x 6 - x 3, vec x ![c, bb, -(bb * c)]⟫ := by
  obtain ⟨dl0, dm0, p0, b0, c0', a0⟩ := basic R
  have q0 := R.q0
  have u0 := R.u0
  have bc : 0 < bb * c := mul_pos b0 c0'
  have j0 : 0 < c + bb + -(bb * c) := by nlinarith [mul_pos c0' (sub_pos.2 R.b1)]
  have jb : bb < c + bb + -(bb * c) := by nlinarith [mul_pos c0' (sub_pos.2 R.b1)]
  have jc : c < c + bb + -(bb * c) := by nlinarith [mul_pos b0 (sub_pos.2 R.c1)]
  have au : 0 < a - u := sub_pos.2 R.ua
  have FL0 : 0 < FL dl a bb := by
    have e : D d b 1 2 3 = FL dl a bb := by simp only [D, K.d1, K.b12, K.b13, FL]
    exact e ▸ Fr.T.ci.D0
  have FM0 : 0 < FM dm c u := by
    have e : D d b 2 1 3 = FM dm c u := by simp only [D, K.d2, K.b21, K.b23, FM]
    exact e ▸ Fr.T.cj.D0
  obtain ⟨A1, hA1⟩ : ∃ A1, A1 = (bb + u * c) / (a - u) := ⟨_, rfl⟩
  obtain ⟨B1, hB1⟩ : ∃ B1, B1 = u * (c * a + bb) / (a - u) := ⟨_, rfl⟩
  have A10 : 0 < A1 := hA1 ▸ div_pos (add_pos b0 (mul_pos u0 c0')) au
  have B10 : 0 < B1 := hB1 ▸ div_pos (mul_pos u0 (add_pos (mul_pos c0' a0) b0)) au
  obtain ⟨A, hA⟩ : ∃ A, A = A1 * FL dl a bb / dl := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = B1 * FM dm c u / dm := ⟨_, rfl⟩
  have A0 : 0 < A := hA ▸ div_pos (mul_pos A10 FL0) dl0
  have B0 : 0 < B := hB ▸ div_pos (mul_pos B10 FM0) dm0
  obtain ⟨Dw, hDw⟩ : ∃ Dw, Dw = bb * A1 + c * B1 + bb * c := ⟨_, rfl⟩
  have Dw0 : 0 < Dw := by rw [hDw]; have := mul_pos b0 A10; have := mul_pos c0' B10; linarith
  have C0 : 0 < A + B - Dw := by
    have e : A + B - Dw = (c + bb + -(bb * c)) + A1 / dl + B1 / dm := by
      have au' := au.ne'
      have e1 : A = A1 / dl - A1 + a * A1 + bb * A1 := by rw [hA, FL]; field_simp
      have e2 : B = B1 / dm - B1 + B1 / u + c * B1 := by rw [hB, FM]; field_simp
      have e3 : B1 / u = A1 + c := by rw [hA1, hB1]; field_simp; ring
      have e4 : B1 = u * (A1 + c) := by rw [hA1, hB1]; field_simp; ring
      have e6 : (a - u) * A1 = bb + u * c := by rw [hA1]; field_simp
      linear_combination e1 + e2 + e3 - hDw - e4 + e6
    have := div_pos A10 dl0
    have := div_pos B10 dm0
    rw [e]; linarith
  have h := row hS Fr hN ![0, 5, 3, 6] (by decide) ![true, true, true, true, false, false, true, true, true, true] (by decide)
    ![c, bb, -(bb * c)] ![0, 0, -1] (fun i => by
      fin_cases i <;> simp [sg, form, K.d1, K.d2, K.d3, K.b12, K.b13, K.b21, K.b23, K.b31, K.b32]
      · refine of_pos ?_
        rw [show dw / q * (bb * c) + -(dw * bb) = dw * bb * (c - q) / q by field_simp; ring]
        exact div_pos (mul_pos (mul_pos R.dw0 b0) (sub_pos.2 R.qc)) q0
      · exact Or.inr ⟨by ring, dm0⟩
      · refine of_pos ?_
        rw [show dw / p * (bb * c) + -(dw * c) = dw * c * (bb - p) / p by field_simp; ring]
        exact div_pos (mul_pos (mul_pos R.dw0 c0') (sub_pos.2 R.pb)) p0
      · exact Or.inr ⟨by ring, dl0⟩
      · refine of_pos ?_; have := mul_pos dl0 b0; have := mul_pos (mul_pos a0 dl0) c0'; linarith
      · refine of_pos ?_; have := mul_pos dm0 c0'; have := mul_pos (div_pos dm0 u0) b0; linarith
      · refine of_pos ?_; have := mul_pos R.dw0 j0; linarith
      · refine of_pos ?_; nlinarith [mul_le_mul_of_nonneg_right R.dm1 j0.le]
      · refine of_pos ?_; nlinarith [mul_le_mul_of_nonneg_right R.dl1 j0.le]
      · exact of_pos j0)
    ![![0, 0, 0], ![-dl / FL dl a bb, a * dl / FL dl a bb, bb * dl / FL dl a bb], ![0, 0, 1],
      ![dm / u / FM dm c u, -dm / FM dm c u, c * dm / FM dm c u]]
    (fun k => by fin_cases k; exacts [c0, c5 Fr K, c3, c6 Fr K])
    A 0 B 0 (A + B - Dw) (-1) Dw 1 (Or.inl A0) (Or.inl B0) (Or.inl C0) (Or.inl Dw0) (add_pos A0 B0) (by ring) (by ring)
    (fun n => by
      have au' := au.ne'
      have dl' := dl0.ne'
      have dm' := dm0.ne'
      have u' := u0.ne'
      have FL' := FL0.ne'
      have FM' := FM0.ne'
      fin_cases n <;> simp [hA, hB, hDw, hA1, hB1] <;> field_simp <;> ring)
    (fun n => by fin_cases n <;> simp)
  exact low ((le_max_right _ _).trans (h.trans (min_le_right _ _)))

/-- Outline `1, 3, 5, 0` in the view `(1 - c) l - m + c w`: the hub is not lower than the cap `5`. -/
theorem H16 (hS : Solid x) (Fr : Frame x d b E F G) (hN : ¬ IsLocallyRupert (univ.image x)) (K : Caps d b dl dm dw a bb c p q u)
    (R : Range dl dm dw a bb c p q u) : 0 ≤ ⟪x 0 - x 5, vec x ![1 - c, -1, c]⟫ := by
  obtain ⟨dl0, dm0, p0, b0, c0', a0⟩ := basic R
  have q0 := R.q0
  have u0 := R.u0
  have c1' : 0 < 1 - c := sub_pos.2 R.c1
  have FL0 : 0 < FL dl a bb := by
    have e : D d b 1 2 3 = FL dl a bb := by simp only [D, K.d1, K.b12, K.b13, FL]
    exact e ▸ Fr.T.ci.D0
  have C0 : 0 < 1 / a - (1 - c) := by
    have : 1 ≤ 1 / a := by rw [le_div_iff₀ a0]; linarith [R.a1]
    linarith
  have A0 : 0 < c + bb / a := add_pos c0' (div_pos b0 a0)
  have B0 : 0 < 1 / (a * dl) := div_pos one_pos (mul_pos a0 dl0)
  have D0 : 0 < FL dl a bb / (a * dl) := div_pos FL0 (mul_pos a0 dl0)
  have h := row hS Fr hN ![1, 3, 5, 0] (by decide) ![false, true, false, false, true, true, false, true, false, false] (by decide)
    ![1 - c, -1, c] ![0, 0, -1] (fun i => by
      fin_cases i <;> simp [sg, form, K.d1, K.d2, K.d3, K.b12, K.b13, K.b21, K.b23, K.b31, K.b32]
      · refine of_pos ?_
        have e1 : dw / q * c - dw = dw * (c - q) / q := by field_simp
        have := div_pos (mul_pos R.dw0 (sub_pos.2 R.qc)) q0
        linarith
      · exact Or.inr ⟨by ring, dm0⟩
      · refine of_pos ?_; have := mul_pos R.dw0 c1'; have := mul_pos (div_pos R.dw0 p0) c0'; linarith
      · refine of_pos ?_; have := mul_pos dl0 c0'; have := mul_pos (mul_pos b0 dl0) c1'; linarith
      · refine of_pos ?_; nlinarith [mul_pos dl0 c0', mul_le_mul_of_nonneg_right R.a1 (mul_pos dl0 c1').le]
      · refine of_pos ?_
        have : dm < dm / u := by rw [lt_div_iff₀ u0]; nlinarith [mul_lt_mul_of_pos_left R.u1 dm0]
        nlinarith [mul_pos dm0 c0']
      · refine of_pos ?_; rw [show 1 - c + -1 + c = (0 : ℝ) by ring]; linarith
      · refine of_pos ?_; rw [show 1 - c + -1 + c = (0 : ℝ) by ring]; linarith
      · refine of_pos ?_; rw [show 1 - c + -1 + c = (0 : ℝ) by ring]; linarith
      · exact Or.inr ⟨by ring, one_pos⟩)
    ![![1, 0, 0], ![0, 0, 1], ![-dl / FL dl a bb, a * dl / FL dl a bb, bb * dl / FL dl a bb], ![0, 0, 0]]
    (fun k => by fin_cases k; exacts [c1, c3, c5 Fr K, c0])
    (c + bb / a) (-1) (1 / (a * dl)) 1 (1 / a - (1 - c)) 0 (FL dl a bb / (a * dl)) 0 (Or.inl A0) (Or.inl B0) (Or.inl C0) (Or.inl D0)
    (add_pos A0 B0) (by rw [FL]; field_simp; ring) (by ring)
    (fun n => by
      have a' := a0.ne'
      have dl' := dl0.ne'
      have FL' := FL0.ne'
      fin_cases n <;> simp <;> field_simp <;> ring)
    (fun n => by fin_cases n <;> simp)
  exact low ((le_max_right _ _).trans (h.trans (min_le_right _ _)))

/-- Outline `0, 2, 1, 3` in the view `-l + a m + p w`: the corner `3` is not lower than `1`. -/
theorem H24 (hS : Solid x) (Fr : Frame x d b E F G) (hN : ¬ IsLocallyRupert (univ.image x)) (K : Caps d b dl dm dw a bb c p q u)
    (R : Range dl dm dw a bb c p q u) (hp : 1 - u ≤ p) : 0 ≤ ⟪x 3 - x 1, vec x ![-1, a, p]⟫ := by
  obtain ⟨dl0, dm0, p0, b0, c0', a0⟩ := basic R
  have q0 := R.q0
  have u0 := R.u0
  have ap : 0 < a + p - 1 := by linarith [R.ua, hp]
  have h := row hS Fr hN ![0, 2, 1, 3] (by decide) ![false, false, false, true, true, false, false, false, true, true] (by decide)
    ![-1, a, p] ![0, -1, 1] (fun i => by
      fin_cases i <;> simp [sg, form, K.d1, K.d2, K.d3, K.b12, K.b13, K.b21, K.b23, K.b31, K.b32]
      · refine of_pos ?_; have := mul_pos R.dw0 a0; have := mul_pos (div_pos R.dw0 q0) p0; linarith
      · refine of_pos ?_; have := mul_pos dm0 p0; have := mul_pos (mul_pos c0' dm0) a0; linarith
      · exact Or.inr ⟨by field_simp; ring, div_pos R.dw0 p0⟩
      · refine of_pos ?_; nlinarith [mul_pos dl0 (sub_pos.2 R.pb)]
      · exact Or.inr ⟨by ring, dl0⟩
      · refine of_pos ?_
        have e1 : dm / u * a - dm = dm * (a - u) / u := by field_simp
        have := div_pos (mul_pos dm0 (sub_pos.2 R.ua)) u0
        linarith
      · -- the face `124`, hidden
        have h1 : dw * (-1 + a + p) ≤ -1 + a + p := by nlinarith [mul_le_mul_of_nonneg_right R.dw1 ap.le]
        rcases (show dw * (-1 + a + p) ≤ p by linarith [R.a1]).eq_or_lt with e | e
        · exact Or.inr ⟨by linarith, by norm_num⟩
        · exact of_pos (by linarith)
      · refine of_pos ?_
        nlinarith [R.pm, mul_le_mul_of_nonneg_right R.a1 (sub_nonneg.2 R.dm1)]
      · refine of_pos ?_; nlinarith [mul_pos dl0 ap]
      · refine of_pos ?_; linarith)
    ![![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![0, 0, 1]]
    (fun k => by fin_cases k; exacts [c0, c2, c1, c3])
    a (-1) p 1 (a + p - 1) 0 1 0 (Or.inl a0) (Or.inl p0) (Or.inl ap) (Or.inl one_pos) (add_pos a0 p0) (by ring) (by ring)
    (fun n => by fin_cases n <;> simp) (fun n => by fin_cases n <;> simp)
  exact low ((le_max_right _ _).trans (h.trans (min_le_right _ _)))

/-- Outline `0, 2, 1, 3` in the view `-l + u m + p w`: the corner `2` is not lower than the hub. -/
theorem H25 (hS : Solid x) (Fr : Frame x d b E F G) (hN : ¬ IsLocallyRupert (univ.image x)) (K : Caps d b dl dm dw a bb c p q u)
    (R : Range dl dm dw a bb c p q u) (hp : 1 - u ≤ p) : 0 ≤ ⟪x 2 - x 0, vec x ![-1, u, p]⟫ := by
  obtain ⟨dl0, dm0, p0, b0, c0', a0⟩ := basic R
  have q0 := R.q0
  have u0 := R.u0
  have up : 0 ≤ u + p - 1 := by linarith [hp]
  have h := row hS Fr hN ![0, 2, 1, 3] (by decide) ![false, false, false, true, true, false, false, false, true, true] (by decide)
    ![-1, u, p] ![0, 1, 1] (fun i => by
      fin_cases i <;> simp [sg, form, K.d1, K.d2, K.d3, K.b12, K.b13, K.b21, K.b23, K.b31, K.b32]
      · refine of_pos ?_; have := mul_pos R.dw0 u0; have := mul_pos (div_pos R.dw0 q0) p0; linarith
      · refine of_pos ?_; have := mul_pos dm0 p0; have := mul_pos (mul_pos c0' dm0) u0; linarith
      · exact Or.inr ⟨by field_simp; ring, div_pos R.dw0 p0⟩
      · refine of_pos ?_; nlinarith [mul_pos dl0 (sub_pos.2 R.pb)]
      · refine of_pos ?_; nlinarith [mul_pos dl0 (sub_pos.2 R.ua)]
      · exact Or.inr ⟨by field_simp; ring, div_pos dm0 u0⟩
      · refine of_pos ?_; nlinarith [mul_le_mul_of_nonneg_right R.dw1 up, R.u1]
      · refine of_pos ?_
        nlinarith [R.pm, mul_nonneg (sub_nonneg.2 R.dm1) (sub_pos.2 R.u1).le]
      · refine of_pos ?_; nlinarith [mul_nonneg dl0.le up]
      · rcases up.eq_or_lt with e | e
        · exact Or.inr ⟨by linarith, by norm_num⟩
        · refine of_pos ?_; linarith)
    ![![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![0, 0, 1]]
    (fun k => by fin_cases k; exacts [c0, c2, c1, c3])
    u 1 p 1 (u + p - 1) 2 1 0 (Or.inl u0) (Or.inl p0)
    (up.eq_or_lt.elim (fun e => Or.inr ⟨e.symm, by norm_num⟩) Or.inl) (Or.inl one_pos) (add_pos u0 p0) (by ring) (by ring)
    (fun n => by fin_cases n <;> simp) (fun n => by fin_cases n <;> simp)
  exact low ((le_max_left _ _).trans (h.trans (min_le_left _ _)))

/-- Outline `3, 2, 4, 0` in the view `-l + a m + (1 - a) w`: the hub is not lower than the cap `4`. -/
theorem H46 (hS : Solid x) (Fr : Frame x d b E F G) (hN : ¬ IsLocallyRupert (univ.image x)) (K : Caps d b dl dm dw a bb c p q u)
    (R : Range dl dm dw a bb c p q u) (hp : 1 - u ≤ p) : 0 ≤ ⟪x 0 - x 4, vec x ![-1, a, 1 - a]⟫ := by
  obtain ⟨dl0, dm0, p0, b0, c0', a0⟩ := basic R
  have q0 := R.q0
  have u0 := R.u0
  have dw0 := R.dw0
  have ap : 0 < a + p - 1 := by linarith [R.ua, hp]
  have a1' : 0 ≤ 1 - a := sub_nonneg.2 R.a1
  have FW0 : 0 < FW dw p q := by
    have e : D d b 3 1 2 = FW dw p q := by simp only [D, K.d3, K.b31, K.b32, FW]
    exact e ▸ Fr.T.ck.D0
  have A0 : 0 < a + p / q := add_pos a0 (div_pos p0 q0)
  have B0 : 0 < p / dw := div_pos p0 R.dw0
  have D0 : 0 < p * FW dw p q / dw := div_pos (mul_pos p0 FW0) R.dw0
  have h := row hS Fr hN ![3, 2, 4, 0] (by decide) ![false, false, true, true, true, false, false, false, true, false] (by decide)
    ![-1, a, 1 - a] ![0, -1, 0] (fun i => by
      fin_cases i <;> simp [sg, form, K.d1, K.d2, K.d3, K.b12, K.b13, K.b21, K.b23, K.b31, K.b32]
      · refine of_pos ?_; have := mul_pos R.dw0 a0; have := mul_nonneg (div_pos R.dw0 q0).le a1'; linarith
      · refine of_pos ?_; have := mul_nonneg dm0.le a1'; have := mul_pos (mul_pos c0' dm0) a0; linarith
      · refine of_pos ?_
        have e1 : dw - dw / p * (1 - a) = dw * (a + p - 1) / p := by field_simp; ring
        have := div_pos (mul_pos R.dw0 ap) p0
        linarith
      · refine of_pos ?_; nlinarith [mul_pos dl0 (show 0 < a + bb - 1 by linarith [R.pb])]
      · exact Or.inr ⟨by ring, dl0⟩
      · refine of_pos ?_
        have e1 : dm / u * a - dm = dm * (a - u) / u := by field_simp
        have := div_pos (mul_pos dm0 (sub_pos.2 R.ua)) u0
        linarith
      · rcases a1'.eq_or_lt with e | e
        · exact Or.inr ⟨by linarith, by exact R.dw0⟩
        · refine of_pos ?_; linarith
      · refine of_pos ?_; exact a0
      · refine of_pos ?_; exact one_pos
      · exact Or.inr ⟨by ring, one_pos⟩)
    ![![0, 0, 1], ![0, 1, 0], ![dw / p / FW dw p q, dw / q / FW dw p q, -dw / FW dw p q], ![0, 0, 0]]
    (fun k => by fin_cases k; exacts [c3, c2, c4 Fr K, c0])
    (a + p / q) (-1) (p / dw) 1 (a + p - 1) 0 (p * FW dw p q / dw) 0 (Or.inl A0) (Or.inl B0) (Or.inl ap) (Or.inl D0)
    (add_pos A0 B0) (by rw [FW]; field_simp; ring) (by ring)
    (fun n => by
      have dw' := dw0.ne'
      have p' := p0.ne'
      have q' := q0.ne'
      have FW' := FW0.ne'
      fin_cases n <;> simp <;> field_simp <;> ring)
    (fun n => by fin_cases n <;> simp)
  exact low ((le_max_right _ _).trans (h.trans (min_le_right _ _)))

/-- Outline `0, 1, 2, 5` in the view `(1 - c) l - (1 - v) m + c (1 - v) w` with `v = 1 / dl`: the corner `1` is not lower than the hub. -/
theorem H19 (hS : Solid x) (Fr : Frame x d b E F G) (hN : ¬ IsLocallyRupert (univ.image x)) (K : Caps d b dl dm dw a bb c p q u)
    (R : Range dl dm dw a bb c p q u) (ha : a * (1 - c) < 1 - 1 / dl) (hf : dw * (1 - c) * (1 / dl) < c * (1 - 1 / dl)) :
    0 ≤ ⟪x 1 - x 0, vec x ![1 - c, -(1 - 1 / dl), c * (1 - 1 / dl)]⟫ := by
  obtain ⟨dl0, dm0, p0, b0, c0', a0⟩ := basic R
  have q0 := R.q0
  have u0 := R.u0
  have c1' : 0 < 1 - c := sub_pos.2 R.c1
  obtain ⟨k, hk⟩ : ∃ k, k = 1 - 1 / dl := ⟨_, rfl⟩
  have edl : 1 / dl = 1 - k := by rw [hk]; ring
  rw [← hk] at ha hf ⊢
  have k0 : 0 < k := (mul_pos a0 c1').trans ha
  have k1 : 0 < 1 - k := by rw [← edl]; exact div_pos one_pos dl0
  have dlk : dl * (1 - k) = 1 := by rw [← edl]; field_simp
  have S0 : 0 < 1 - c + -k + c * k := by nlinarith [mul_pos c1' k1]
  have FL0 : 0 < FL dl a bb := by
    have e : D d b 1 2 3 = FL dl a bb := by simp only [D, K.d1, K.b12, K.b13, FL]
    exact e ▸ Fr.T.ci.D0
  obtain ⟨B1, hB1⟩ : ∃ B1, B1 = c * k / bb := ⟨_, rfl⟩
  have B10 : 0 < B1 := hB1 ▸ div_pos (mul_pos c0' k0) b0
  obtain ⟨B1', hB1'⟩ : ∃ B1', B1' = -(1 + c) / bb := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = 1 - c + B1 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = B1 * FL dl a bb / dl := ⟨_, rfl⟩
  obtain ⟨Dm, hDm⟩ : ∃ Dm, Dm = a * B1 + k := ⟨_, rfl⟩
  have A0 : 0 < A := by rw [hA]; linarith
  have B0 : 0 < B := hB ▸ div_pos (mul_pos B10 FL0) dl0
  have Dm0 : 0 < Dm := by rw [hDm]; have := mul_pos a0 B10; linarith
  have C0 : 0 < A + B - Dm := by
    have e : A + B - Dm = (1 - c) * (1 - k) + B1 * (1 - k) := by
      have e1 : B = B1 * (1 - k) - B1 + a * B1 + bb * B1 := by rw [hB, FL, ← edl]; field_simp
      have e2 : bb * B1 = c * k := by rw [hB1]; field_simp
      linear_combination hA + e1 - hDm + e2
    have := mul_pos c1' k1
    have := mul_pos B10 k1
    rw [e]; linarith
  have h := row hS Fr hN ![0, 1, 2, 5] (by decide) ![false, true, false, false, true, true, false, true, true, true] (by decide)
    ![1 - c, -k, c * k] ![0, 2, -(1 + c)] (fun i => by
      fin_cases i <;> simp [sg, form, K.d1, K.d2, K.d3, K.b12, K.b13, K.b21, K.b23, K.b31, K.b32]
      · refine of_pos ?_
        have e1 : dw / q * (c * k) - dw * k = dw * k * (c - q) / q := by field_simp
        have := div_pos (mul_pos (mul_pos R.dw0 k0) (sub_pos.2 R.qc)) q0
        linarith
      · exact Or.inr ⟨by ring, by nlinarith [mul_pos dm0 c1']⟩
      · refine of_pos ?_; have := mul_pos R.dw0 c1'; have := mul_pos (div_pos R.dw0 p0) (mul_pos c0' k0); linarith
      · refine of_pos ?_; have := mul_pos dl0 (mul_pos c0' k0); have := mul_pos (mul_pos b0 dl0) c1'; linarith
      · refine of_pos ?_; nlinarith [mul_lt_mul_of_pos_left ha dl0]
      · refine of_pos ?_
        have h1 : u * (1 - c) < k := (mul_lt_mul_of_pos_right R.ua c1').trans ha
        have e1 : dm / u * k - dm * (1 - c) = dm * (k - u * (1 - c)) / u := by field_simp
        have := div_pos (mul_pos dm0 (sub_pos.2 h1)) u0
        linarith
      · refine of_pos ?_
        have : dw * (1 - c + -k + c * k) = dw * (1 - c) * (1 / dl) := by rw [edl]; ring
        (rw [show 1 - c + -k + c * k = (1 - c) * (1 / dl) by rw [edl]; ring]; linarith)
      · refine of_pos ?_; have := mul_pos dm0 S0; linarith
      · refine Or.inr ⟨by linear_combination (1 - c) * dlk, by nlinarith [mul_pos dl0 c1']⟩
      · refine of_pos ?_; exact S0)
    ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![-dl / FL dl a bb, a * dl / FL dl a bb, bb * dl / FL dl a bb]]
    (fun k => by fin_cases k; exacts [c0, c1, c2, c5 Fr K])
    A B1' B (B1' * FL dl a bb / dl) (A + B - Dm) (B1' + B1' * FL dl a bb / dl - (a * B1' - 2)) Dm (a * B1' - 2)
    (Or.inl A0) (Or.inl B0) (Or.inl C0) (Or.inl Dm0) (add_pos A0 B0) (by ring) (by ring)
    (fun n => by
      have dl' := dl0.ne'
      have b' := b0.ne'
      have FL' := FL0.ne'
      fin_cases n <;> simp [hA, hB, hDm, hB1] <;> field_simp <;> ring)
    (fun n => by
      have dl' := dl0.ne'
      have b' := b0.ne'
      have FL' := FL0.ne'
      fin_cases n <;> simp [hB1'] <;> field_simp <;> ring)
  exact low ((le_max_left _ _).trans (h.trans (min_le_left _ _)))

end Minimality.LevelCornerRows
