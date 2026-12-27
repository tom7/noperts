module

public import MinimalityExtra.WideCover
public import MinimalityExtra.PlanePolytope
public import MinimalityExtra.StrictSeptOnlyGlobal

/-!
# From a cover of the views to rigidity, for solids with at most 14 vertices

`rigid_of_covers` turns the six covers of `MinimalityExtra.WideCover` (three cube faces, two triangles each) into
`RigidToFirstOrder`. The points `v` times a common denominator `L` are integers. The list `P` of these integers is padded
with copies of the origin, which is harmless since the origin lies in the convex hull.
`plane_facts` contains the integer tests that identify the hull of the points with a polytope given by planes.
-/

@[expose] public section

namespace MinimalityExtra
open scoped RealInnerProductSpace

namespace WideCover
open ViewCover (V3 Bad spd inner3 exists_sign)

theorem cover {S : List V3} (h0 : Good S [] (-2048, -2048, 2048) (2048, -2048, 2048) (-2048, 2048, 2048))
    (h1 : Good S [] (2048, 2048, 2048) (2048, -2048, 2048) (-2048, 2048, 2048))
    {x y z w0 w1 w2 t0 t1 t2 : ℝ} (hz : 0 < z) (hx : |x| ≤ z) (hy : |y| ≤ z)
    (hB : Bad S x y z w0 w1 w2 t0 t1 t2) : w0 = 0 ∧ w1 = 0 ∧ w2 = 0 := by
  rw [abs_le] at hx hy
  rcases le_total (x + y) 0 with h | h
  · refine h0 (-(x + y) / 4096) ((z + x) / 4096) ((z + y) / 4096) x y z w0 w1 w2 t0 t1 t2 (by linarith)
      (by linarith) (by linarith) hz ?_ ?_ ?_ hB (by simp) <;> push_cast <;> ring
  · refine h1 ((x + y) / 4096) ((z - y) / 4096) ((z - x) / 4096) x y z w0 w1 w2 t0 t1 t2 (by linarith)
      (by linarith) (by linarith) hz ?_ ?_ ?_ hB (by simp) <;> push_cast <;> ring

/-- The points `v`, times `L`, are the first `n` entries of `P`, and the other entries are zero. -/
def Scaled {n : ℕ} (v : Fin n → ℝ³) (L : ℕ) (P : List V3) : Prop :=
  (P.length = 14 ∧ n ≤ 14 ∧ 0 < L) ∧
  (∀ i : Fin n, ((P.getD i (0, 0, 0)).1 : ℝ) = L * v i 0 ∧ ((P.getD i (0, 0, 0)).2.1 : ℝ) = L * v i 1 ∧
    ((P.getD i (0, 0, 0)).2.2 : ℝ) = L * v i 2) ∧
  ∀ i, n ≤ i → P.getD i (0, 0, 0) = (0, 0, 0)

theorem getD_map0 (P : List V3) {g : V3 → V3} (hg : g (0, 0, 0) = (0, 0, 0)) (i : ℕ) :
    (P.map g).getD i (0, 0, 0) = g (P.getD i (0, 0, 0)) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases P[i]? <;> simp [hg]

/-- A motion without an outward direction at the view `u` is bad for the integer points. The coordinates
are permuted by `k ↦ i k`. -/
theorem bad_of {n : ℕ} {v : Fin n → ℝ³} {L : ℕ} {P S : List V3} (hP : Scaled v L P)
    (h0 : (0 : ℝ³) ∈ convexHull ℝ (Set.range v)) {i0 i1 i2 : Fin 3}
    (hc : (i0 = 0 ∧ i1 = 1 ∧ i2 = 2 ∧ S = P.map fun p => (p.1, p.2.1, p.2.2)) ∨
      (i0 = 1 ∧ i1 = 2 ∧ i2 = 0 ∧ S = P.map fun p => (p.2.1, p.2.2, p.1)) ∨
      (i0 = 2 ∧ i1 = 0 ∧ i2 = 1 ∧ S = P.map fun p => (p.2.2, p.1, p.2.1)))
    {u ω τ : ℝ³} (h : ∀ m : ℝ³, ⟪m, u⟫ = 0 → ∃ i, (∀ j, ⟪m, v j⟫ ≤ ⟪m, v i⟫) ∧
      ⟪m, cross ω (v i) + τ⟫ ≤ 0) {s : ℝ} (hs : s ≠ 0) :
    Bad S (s * u i0) (s * u i1) (s * u i2) (ω i0) (ω i1) (ω i2) (L * τ i0) (L * τ i1) (L * τ i2) := by
  obtain ⟨⟨hl, hn, hL⟩, hv, hpad⟩ := hP
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hSl : S.length = 14 := by
    rcases hc with ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ <;> rw [List.length_map, hl]
  have hS : ∀ i : Fin n, ((S.getD i (0, 0, 0)).1 : ℝ) = L * v i i0 ∧
      ((S.getD i (0, 0, 0)).2.1 : ℝ) = L * v i i1 ∧ ((S.getD i (0, 0, 0)).2.2 : ℝ) = L * v i i2 := by
    intro i
    obtain ⟨a, b, c⟩ := hv i
    rcases hc with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · rw [getD_map0 _ rfl]; exact ⟨a, b, c⟩
    · rw [getD_map0 _ rfl]; exact ⟨b, c, a⟩
    · rw [getD_map0 _ rfl]; exact ⟨c, a, b⟩
  have hS0 : ∀ i, n ≤ i → S.getD i (0, 0, 0) = (0, 0, 0) := by
    intro i hi
    have := hpad i hi
    rcases hc with ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩
    · rw [getD_map0 _ rfl, this]
    · rw [getD_map0 _ rfl, this]
    · rw [getD_map0 _ rfl, this]
  intro m0 m1 m2 hm
  have hm' : m0 * u i0 + m1 * u i1 + m2 * u i2 = 0 :=
    (mul_eq_zero.mp (by linear_combination hm : s * (m0 * u i0 + m1 * u i1 + m2 * u i2) = 0)).resolve_left hs
  obtain ⟨m, e0, e1, e2⟩ : ∃ m : ℝ³, m i0 = m0 ∧ m i1 = m1 ∧ m i2 = m2 := by
    rcases hc with ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩
    · exact ⟨!₂[m0, m1, m2], rfl, rfl, rfl⟩
    · exact ⟨!₂[m2, m0, m1], rfl, rfl, rfl⟩
    · exact ⟨!₂[m1, m2, m0], rfl, rfl, rfl⟩
  have hin : ∀ b : ℝ³, ⟪m, b⟫ = m0 * b i0 + m1 * b i1 + m2 * b i2 := by
    intro b
    rw [inner3, ← e0, ← e1, ← e2]
    rcases hc with ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩ <;> ring
  obtain ⟨i, hi, hle⟩ := h m (by rw [hin]; exact hm')
  obtain ⟨b0, b1, b2⟩ := hS i
  have e : ∀ k : Fin n, m0 * ((S.getD k (0, 0, 0)).1 : ℝ) + m1 * (S.getD k (0, 0, 0)).2.1 +
      m2 * (S.getD k (0, 0, 0)).2.2 = L * ⟪m, v k⟫ := by
    intro k
    obtain ⟨a0, a1, a2⟩ := hS k
    rw [a0, a1, a2, hin]; ring
  have hpos : 0 ≤ ⟪m, v i⟫ := by
    have := convexHull_min (t := {y : ℝ³ | ⟪m, y⟫ ≤ ⟪m, v i⟫}) (by rintro _ ⟨j, rfl⟩; exact hi j)
      (convex_halfSpace_le (innerₗ ℝ³ m).isLinear _) h0
    simpa using this
  refine ⟨i, by rw [hSl]; exact i.2.trans_le hn, fun j _ => ?_, ?_⟩
  · rw [e i]
    by_cases hj : j < n
    · rw [e ⟨j, hj⟩]
      exact mul_le_mul_of_nonneg_left (hi _) hL'.le
    · rw [hS0 j (not_lt.mp hj)]
      simpa using mul_nonneg hL'.le hpos
  · have e : spd m0 m1 m2 (ω i0) (ω i1) (ω i2) (L * τ i0) (L * τ i1) (L * τ i2)
        (S.getD i (0, 0, 0)) = L * ⟪m, cross ω (v i) + τ⟫ := by
      rw [spd, b0, b1, b2, hin]
      rcases hc with ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩ <;>
        simp only [cross, PiLp.add_apply, Matrix.cons_val] <;> ring
    rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos hL'.le hle

theorem rigid_of_covers {n : ℕ} {v : Fin n → ℝ³} {L : ℕ} {P : List V3} (hP : Scaled v L P)
    (h0 : (0 : ℝ³) ∈ convexHull ℝ (Set.range v))
    (c00 : Good (P.map fun p => (p.2.1, p.2.2, p.1)) [] (-2048, -2048, 2048) (2048, -2048, 2048) (-2048, 2048, 2048))
    (c01 : Good (P.map fun p => (p.2.1, p.2.2, p.1)) [] (2048, 2048, 2048) (2048, -2048, 2048) (-2048, 2048, 2048))
    (c10 : Good (P.map fun p => (p.2.2, p.1, p.2.1)) [] (-2048, -2048, 2048) (2048, -2048, 2048) (-2048, 2048, 2048))
    (c11 : Good (P.map fun p => (p.2.2, p.1, p.2.1)) [] (2048, 2048, 2048) (2048, -2048, 2048) (-2048, 2048, 2048))
    (c20 : Good (P.map fun p => (p.1, p.2.1, p.2.2)) [] (-2048, -2048, 2048) (2048, -2048, 2048) (-2048, 2048, 2048))
    (c21 : Good (P.map fun p => (p.1, p.2.1, p.2.2)) [] (2048, 2048, 2048) (2048, -2048, 2048) (-2048, 2048, 2048)) :
    RigidToFirstOrder v := by
  intro u ω τ hu hω
  by_contra hcon
  have h : ∀ m : ℝ³, ⟪m, u⟫ = 0 → ∃ i, (∀ j, ⟪m, v j⟫ ≤ ⟪m, v i⟫) ∧ ⟪m, cross ω (v i) + τ⟫ ≤ 0 := by
    intro m hm
    by_contra hc
    push Not at hc
    exact hcon ⟨m, hm, hc⟩
  have hu' : ¬ (u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0) := fun ⟨a, b, c⟩ => hu (by ext i; fin_cases i <;> simp [a, b, c])
  have hω' : ¬ (ω 0 = 0 ∧ ω 1 = 0 ∧ ω 2 = 0) := fun ⟨a, b, c⟩ => hω (by ext i; fin_cases i <;> simp [a, b, c])
  have pos : ∀ {a b c : ℝ}, |a| ≤ |c| → |b| ≤ |c| → c = 0 → a = 0 ∧ b = 0 := by
    rintro a b c ha hb rfl
    rw [abs_zero] at ha hb
    exact ⟨abs_nonpos_iff.mp ha, abs_nonpos_iff.mp hb⟩
  have h3 : (|u 0| ≤ |u 2| ∧ |u 1| ≤ |u 2|) ∨ (|u 1| ≤ |u 0| ∧ |u 2| ≤ |u 0|) ∨ (|u 2| ≤ |u 1| ∧ |u 0| ≤ |u 1|) := by
    grind
  rcases h3 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain ⟨s, hs, p, q, r⟩ := exists_sign (fun hc => hu' ⟨(pos ha hb hc).1, (pos ha hb hc).2, hc⟩) ha hb
    exact hω' (cover c20 c21 p q r (bad_of hP h0 (Or.inl ⟨rfl, rfl, rfl, rfl⟩) h hs))
  · obtain ⟨s, hs, p, q, r⟩ := exists_sign (fun hc => hu' ⟨hc, (pos ha hb hc).1, (pos ha hb hc).2⟩) ha hb
    obtain ⟨a, b, c⟩ := cover c00 c01 p q r (bad_of hP h0 (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)) h hs)
    exact hω' ⟨c, a, b⟩
  · obtain ⟨s, hs, p, q, r⟩ := exists_sign (fun hc => hu' ⟨(pos ha hb hc).2, hc, (pos ha hb hc).1⟩) ha hb
    obtain ⟨a, b, c⟩ := cover c10 c11 p q r (bad_of hP h0 (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)) h hs)
    exact hω' ⟨b, c, a⟩

/-! ### Planes -/

/-- The inner product of integer vectors, and three determinants for Cramer's rule. -/
def dz (a b : V3) : ℤ := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2
def crz (a b : V3) : V3 := (a.2.1 * b.2.2 - a.2.2 * b.2.1, a.2.2 * b.1 - a.1 * b.2.2, a.1 * b.2.1 - a.2.1 * b.1)
def dtz (a b d : V3) : ℤ := dz a (crz b d)
/-- The point on the three planes `⟪a, x⟫ = ⟪b, x⟫ = ⟪d, x⟫ = 1`, times the determinant. -/
def ptz (a b d : V3) : V3 :=
  ((crz b d).1 + (crz d a).1 + (crz a b).1, (crz b d).2.1 + (crz d a).2.1 + (crz a b).2.1,
    (crz b d).2.2 + (crz d a).2.2 + (crz a b).2.2)

/-- The integer vector as a point. -/
noncomputable def toR (a : V3) : ℝ³ := !₂[(a.1 : ℝ), (a.2.1 : ℝ), (a.2.2 : ℝ)]

/-- The tests: The points `P` (times `L`) lie in the polytope `⟪M f, x⟫ ≤ c`. Three planes meet in one of the points, or are
dependent, or meet outside the polytope. `T i` are three planes through the point `i`, and every other point lies strictly
below one of them. -/
def PlanesOk {m n : ℕ} (M : Fin m → V3) (c : ℤ) (L : ℕ) (P : Fin n → V3) (T : Fin n → Fin m × Fin m × Fin m) : Prop :=
  (∀ i f, dz (M f) (P i) ≤ c * L) ∧
  (∀ a b d, dtz (M a) (M b) (M d) = 0 ∨
    (∃ i, dz (M a) (P i) = c * L ∧ dz (M b) (P i) = c * L ∧ dz (M d) (P i) = c * L) ∨
    ∃ f, c * dtz (M a) (M b) (M d) ^ 2 < c * dz (M f) (ptz (M a) (M b) (M d)) * dtz (M a) (M b) (M d)) ∧
  ∀ i, (dz (M (T i).1) (P i) = c * L ∧ dz (M (T i).2.1) (P i) = c * L ∧ dz (M (T i).2.2) (P i) = c * L) ∧
    ∀ j ≠ i, dz (M (T i).1) (P j) + dz (M (T i).2.1) (P j) + dz (M (T i).2.2) (P j) < 3 * c * L

variable {m n : ℕ} {M : Fin m → V3} {c : ℤ} {L : ℕ} {P : Fin n → V3} {T : Fin n → Fin m × Fin m × Fin m} {v : Fin n → ℝ³}

theorem inner_toR (hv : ∀ i, toR (P i) = (L : ℝ) • v i) (f : Fin m) (i : Fin n) :
    (L : ℝ) * ⟪toR (M f), v i⟫ = dz (M f) (P i) := by
  rw [← inner_smul_right, ← hv, inner3]
  simp [toR, dz]

theorem det_ne {a b d : V3} (h : LinearIndependent ℝ ![toR a, toR b, toR d]) : dtz a b d ≠ 0 := by
  intro h0
  have h0' : (dtz a b d : ℝ) = 0 := by exact_mod_cast h0
  -- the cross products are a relation between the rows
  have hm : Matrix.det !![(a.1 : ℝ), a.2.1, a.2.2; (b.1 : ℝ), b.2.1, b.2.2; (d.1 : ℝ), d.2.1, d.2.2] = 0 := by
    rw [Matrix.det_fin_three, ← h0']
    simp [dtz, dz, crz]
    ring
  obtain ⟨w, hw, hw0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hm
  apply hw
  refine funext (Fintype.linearIndependent_iff.mp h w ?_)
  ext k
  have := congrFun hw0 k
  fin_cases k <;> simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three, toR] using this

theorem hull_of_planes (hL : 0 < L) (hT : PlanesOk M c L P T) (hv : ∀ i, toR (P i) = (L : ℝ) • v i)
    (hb : Bornology.IsBounded {x : ℝ³ | ∀ f, ⟪toR (M f), x⟫ ≤ c}) :
    convexHull ℝ (Set.range v) = {x : ℝ³ | ∀ f, ⟪toR (M f), x⟫ ≤ c} := by
  obtain ⟨h1, h2, -⟩ := hT
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have on : ∀ {f i}, dz (M f) (P i) = c * L → ⟪toR (M f), v i⟫ = c := by
    intro f i h
    have e := inner_toR (M := M) hv f i
    rw [h] at e
    push_cast at e
    exact mul_left_cancel₀ hL'.ne' (by linarith)
  refine PlanePolytope.hull_eq hb (fun i f => ?_) fun x hx g hg hi => ?_
  · have e := inner_toR (M := M) hv f i
    have : ((dz (M f) (P i) : ℤ) : ℝ) ≤ c * L := by exact_mod_cast h1 i f
    exact le_of_mul_le_mul_left (by linarith) hL'
  have hi' : LinearIndependent ℝ ![toR (M (g 0)), toR (M (g 1)), toR (M (g 2))] := by
    convert hi using 1
    ext k
    fin_cases k <;> rfl
  have hD := det_ne hi'
  rcases h2 (g 0) (g 1) (g 2) with h | ⟨i, p, q, r⟩ | ⟨f, h⟩
  · exact absurd h hD
  · exact ⟨i, PlanePolytope.eq_of_three hi' (by rw [on p, hg]) (by rw [on q, hg]) (by rw [on r, hg])⟩
  · exfalso
    have hf := hx f
    have g0 := hg 0
    have g1 := hg 1
    have g2 := hg 2
    have hD2 : (0 : ℝ) < (dtz (M (g 0)) (M (g 1)) (M (g 2)) : ℝ) ^ 2 := by
      have : (dtz (M (g 0)) (M (g 1)) (M (g 2)) : ℝ) ≠ 0 := by exact_mod_cast hD
      positivity
    have h' : (c : ℝ) * (dtz (M (g 0)) (M (g 1)) (M (g 2)) : ℝ) ^ 2 <
        c * dz (M f) (ptz (M (g 0)) (M (g 1)) (M (g 2))) * dtz (M (g 0)) (M (g 1)) (M (g 2)) := by exact_mod_cast h
    have key : (c : ℝ) * dz (M f) (ptz (M (g 0)) (M (g 1)) (M (g 2))) =
        dtz (M (g 0)) (M (g 1)) (M (g 2)) * ⟪toR (M f), x⟫ := by
      rw [inner3] at g0 g1 g2 ⊢
      simp only [toR, Matrix.cons_val] at g0 g1 g2 ⊢
      generalize M f = F at *
      generalize M (g 0) = A at *
      generalize M (g 1) = B at *
      generalize M (g 2) = C at *
      simp only [dtz, dz, ptz, crz]
      push_cast
      linear_combination -((F.1 : ℝ) * (B.2.1 * C.2.2 - B.2.2 * C.2.1) + F.2.1 * (B.2.2 * C.1 - B.1 * C.2.2) + F.2.2 * (B.1 * C.2.1 - B.2.1 * C.1)) * g0
        - ((F.1 : ℝ) * (C.2.1 * A.2.2 - C.2.2 * A.2.1) + F.2.1 * (C.2.2 * A.1 - C.1 * A.2.2) + F.2.2 * (C.1 * A.2.1 - C.2.1 * A.1)) * g1
        - ((F.1 : ℝ) * (A.2.1 * B.2.2 - A.2.2 * B.2.1) + F.2.1 * (A.2.2 * B.1 - A.1 * B.2.2) + F.2.2 * (A.1 * B.2.1 - A.2.1 * B.1)) * g2
    rw [key] at h'
    linarith only [h', mul_le_mul_of_nonneg_left hf hD2.le]

theorem isBounded_of_coords {S : Set ℝ³} (h : ∀ x ∈ S, ∀ k, |x k| ≤ 2) : Bornology.IsBounded S := by
  refine isBounded_iff_forall_norm_le.mpr ⟨4, fun x hx => ?_⟩
  have h0 := abs_le.mp (h x hx 0)
  have h1 := abs_le.mp (h x hx 1)
  have h2 := abs_le.mp (h x hx 2)
  refine le_of_sq_le_sq ?_ (by norm_num)
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  nlinarith only [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

theorem linearIndependent_of_det {a b d : V3} {x y z : ℝ³} (h : dtz a b d ≠ 0)
    (hx : toR a = (L : ℝ) • x) (hy : toR b = (L : ℝ) • y) (hz : toR d = (L : ℝ) • z) :
    LinearIndependent ℝ ![x, y, z] := by
  have hm : Matrix.det !![(a.1 : ℝ), a.2.1, a.2.2; (b.1 : ℝ), b.2.1, b.2.2; (d.1 : ℝ), d.2.1, d.2.2] ≠ 0 := by
    have h' : (dtz a b d : ℝ) ≠ 0 := by exact_mod_cast h
    convert h' using 1
    rw [Matrix.det_fin_three]
    simp [dtz, dz, crz]
    ring
  rw [Fintype.linearIndependent_iff]
  intro w hw
  refine congrFun (Matrix.eq_zero_of_vecMul_eq_zero hm (funext fun k => ?_))
  have h1 : w 0 • toR a + w 1 • toR b + w 2 • toR d = 0 := by
    rw [hx, hy, hz, smul_comm (w 0), smul_comm (w 1), smul_comm (w 2), ← smul_add, ← smul_add]
    simp only [Fin.sum_univ_three, Matrix.cons_val] at hw
    rw [hw, smul_zero]
  have := congrFun (congrArg (fun p : ℝ³ => p.ofLp) h1) k
  fin_cases k <;> simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three, toR] using this

/-- Every point is a vertex. -/
theorem vertex_of_planes (hL : 0 < L) (hT : PlanesOk M c L P T) (hv : ∀ i, toR (P i) = (L : ℝ) • v i) (i : Fin n) :
    v i ∉ convexHull ℝ (v '' {j | j ≠ i}) := by
  obtain ⟨⟨p, q, r⟩, h⟩ := hT.2.2 i
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have e : ∀ j, (L : ℝ) * ⟪toR (M (T i).1) + toR (M (T i).2.1) + toR (M (T i).2.2), v j⟫ =
      ((dz (M (T i).1) (P j) + dz (M (T i).2.1) (P j) + dz (M (T i).2.2) (P j) : ℤ) : ℝ) := by
    intro j
    rw [inner_add_left, inner_add_left, mul_add, mul_add, inner_toR hv, inner_toR hv, inner_toR hv]
    push_cast; ring
  intro hmem
  have := convexHull_min
    (t := {y : ℝ³ | ⟪toR (M (T i).1) + toR (M (T i).2.1) + toR (M (T i).2.2), y⟫ <
      ⟪toR (M (T i).1) + toR (M (T i).2.1) + toR (M (T i).2.2), v i⟫})
    (by
      rintro _ ⟨j, hj, rfl⟩
      refine lt_of_mul_lt_mul_left (a := (L : ℝ)) ?_ hL'.le
      rw [e, e, p, q, r]
      have := h j hj
      exact_mod_cast (by linarith : dz (M (T i).1) (P j) + dz (M (T i).2.1) (P j) + dz (M (T i).2.2) (P j) < c * L + c * L + c * L))
    (convex_halfSpace_lt (innerₗ ℝ³ _).isLinear _) hmem
  simp at this

/-- Everything about a solid given by planes, from the integer tests and the covers. `F f` are three points in the plane `f`. -/
theorem solid {Q : List V3} (hn : Q.length = 14 ∧ n ≤ 14 ∧ 0 < L) (hpad : ∀ i, n ≤ i → Q.getD i (0, 0, 0) = (0, 0, 0))
    (hc : 0 ≤ c) (hT : PlanesOk M c L (fun i : Fin n => Q.getD i (0, 0, 0)) T)
    (F : Fin m → Fin n × Fin n × Fin n)
    (hF : ∀ f, dz (M f) (Q.getD (F f).1 (0, 0, 0)) = c * L ∧ dz (M f) (Q.getD (F f).2.1 (0, 0, 0)) = c * L ∧
      dz (M f) (Q.getD (F f).2.2 (0, 0, 0)) = c * L ∧
      dtz (Q.getD (F f).1 (0, 0, 0)) (Q.getD (F f).2.1 (0, 0, 0)) (Q.getD (F f).2.2 (0, 0, 0)) ≠ 0)
    (hb : ∀ x : ℝ³, (∀ f, ⟪toR (M f), x⟫ ≤ c) → ∀ k, |x k| ≤ 2)
    (c00 : Good (Q.map fun p => (p.2.1, p.2.2, p.1)) [] (-2048, -2048, 2048) (2048, -2048, 2048) (-2048, 2048, 2048))
    (c01 : Good (Q.map fun p => (p.2.1, p.2.2, p.1)) [] (2048, 2048, 2048) (2048, -2048, 2048) (-2048, 2048, 2048))
    (c10 : Good (Q.map fun p => (p.2.2, p.1, p.2.1)) [] (-2048, -2048, 2048) (2048, -2048, 2048) (-2048, 2048, 2048))
    (c11 : Good (Q.map fun p => (p.2.2, p.1, p.2.1)) [] (2048, 2048, 2048) (2048, -2048, 2048) (-2048, 2048, 2048))
    (c20 : Good (Q.map fun p => (p.1, p.2.1, p.2.2)) [] (-2048, -2048, 2048) (2048, -2048, 2048) (-2048, 2048, 2048))
    (c21 : Good (Q.map fun p => (p.1, p.2.1, p.2.2)) [] (2048, 2048, 2048) (2048, -2048, 2048) (-2048, 2048, 2048)) :
    ∃ v : Fin n → ℝ³, convexHull ℝ (Set.range v) = {x : ℝ³ | ∀ f, ⟪toR (M f), x⟫ ≤ c} ∧
      (∀ i, v i ∉ convexHull ℝ (v '' {j | j ≠ i})) ∧
      (∀ f, ∃ i j k, LinearIndependent ℝ ![v i, v j, v k] ∧
        ⟪toR (M f), v i⟫ = c ∧ ⟪toR (M f), v j⟫ = c ∧ ⟪toR (M f), v k⟫ = c) ∧
      RigidToFirstOrder v := by
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hn.2.2.ne'
  obtain ⟨v, hvd⟩ : ∃ v : Fin n → ℝ³, ∀ i, v i = (L : ℝ)⁻¹ • toR (Q.getD i (0, 0, 0)) := ⟨_, fun _ => rfl⟩
  have hv : ∀ i : Fin n, toR (Q.getD i (0, 0, 0)) = (L : ℝ) • v i := fun i => by rw [hvd, smul_inv_smul₀ hL']
  have hull := hull_of_planes hn.2.2 hT hv (isBounded_of_coords hb)
  have on : ∀ {f} {i : Fin n}, dz (M f) (Q.getD i (0, 0, 0)) = c * L → ⟪toR (M f), v i⟫ = c := by
    intro f i h
    have e := inner_toR (M := M) (P := fun i : Fin n => Q.getD i (0, 0, 0)) hv f i
    rw [h] at e
    push_cast at e
    exact mul_left_cancel₀ hL' (by linarith only [e])
  refine ⟨v, hull, vertex_of_planes hn.2.2 hT hv, fun f => ?_, rigid_of_covers (L := L) ⟨hn, fun i => ?_, hpad⟩ ?_ c00 c01 c10 c11 c20 c21⟩
  · obtain ⟨p, q, r, d⟩ := hF f
    exact ⟨_, _, _, linearIndependent_of_det d (hv _) (hv _) (hv _), on p, on q, on r⟩
  · have e := hv i
    refine ⟨?_, ?_, ?_⟩
    · simpa [toR] using congrFun (congrArg (fun p : ℝ³ => p.ofLp) e) 0
    · simpa [toR] using congrFun (congrArg (fun p : ℝ³ => p.ofLp) e) 1
    · simpa [toR] using congrFun (congrArg (fun p : ℝ³ => p.ofLp) e) 2
  · rw [hull]
    intro f
    rw [inner_zero_right]
    exact_mod_cast hc

end WideCover

end MinimalityExtra
