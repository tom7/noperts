module

public import MathlibSubset
public import MinimalityExtra.FamilyCubeBounds
public import SeptopertFamilyWithin.Values

/-!
# The solids of a box, and the sides of their shadows

`vertexPoly M c` are the coordinates of the vertex `c` as polynomials in the parameters. `normalPoly M w s` is the normal vector of the side `s` in the picture
with the view `w`. `insideSpeedPoly M w N m q s` is the velocity with which the point of `s` moves to the inside of the side, if the displacement is the unit
vector `q` and the motion is that of the map `m`.
-/

@[expose] public section

namespace NearSept.Within
open NearSept.Cube
open scoped Matrix

/-! ## The vertices -/

/-- The three coordinates of a vertex, as affine functions of the parameters. -/
def vertexCoord (M : SolidFamily) (c : Fin 7) : Fin 3 → AffineFn := ![(M.vertex c).x, (M.vertex c).y, (M.vertex c).z]

/-- The three coordinates of a vertex, as polynomials. -/
noncomputable def vertexPoly (M : SolidFamily) (c : Fin 7) (i : Fin 3) : Poly := affinePoly (vertexCoord M c i).p (vertexCoord M c i).q (vertexCoord M c i).r
    (vertexCoord M c i).s

/-- The place of a vertex in the center of the box. -/
def centerVertex (M : SolidFamily) (c : Fin 7) (i : Fin 3) : ℤ := (vertexCoord M c i).p

theorem value_vertex (M : SolidFamily) (t : Fin 3 → ℝ) (c : Fin 7) (i : Fin 3) : value t (vertexPoly M c i) = M.solid t c i := by
  rw [vertexPoly, value_affine]; fin_cases i <;> rfl

/-- The list that `withVertices` computes. -/
def vertexList (M : SolidFamily) : List Vertex :=
  let c (u : AffineFn) : SignedNat := .ofInt u.p
  let p (u : AffineFn) : SignedNat := Affine.num basis ⟨.ofInt u.p, .ofInt u.q, .ofInt u.r, .ofInt u.s⟩
  (List.finRange 7).map fun v => ⟨⟨c (M.vertex v).x, c (M.vertex v).y, c (M.vertex v).z⟩, ⟨p (M.vertex v).x, p (M.vertex v).y, p (M.vertex v).z⟩⟩

/-- The solids of the box are not too large, and the box is small. -/
def VerticesOK (M : SolidFamily) : Prop := vertexOK M.a M.b = true ∧ vertexOK M.c M.d = true ∧ vertexOK M.h M.h = true

theorem withVertices_spec {M : SolidFamily} {k : List Vertex → Bool} (h : withVertices basis M k = true) : VerticesOK M ∧ k (vertexList M) = true := by
  simp only [withVertices, letSigned_eq, Bool.and_eq_true] at h
  exact ⟨⟨h.1.1.1, h.1.1.2, h.1.2⟩, h.2⟩

theorem vertexAt_vertexList (M : SolidFamily) (c : Fin 7) : toIntVec (vertexAt (vertexList M) c).center = centerVertex M c ∧
    toIntVec (vertexAt (vertexList M) c).poly = fun i => num (vertexPoly M c i) := by
  have e : vertexAt (vertexList M) c = ⟨⟨.ofInt (M.vertex c).x.p, .ofInt (M.vertex c).y.p, .ofInt (M.vertex c).z.p⟩,
      ⟨Affine.num basis ⟨.ofInt (M.vertex c).x.p, .ofInt (M.vertex c).x.q, .ofInt (M.vertex c).x.r, .ofInt (M.vertex c).x.s⟩,
        Affine.num basis ⟨.ofInt (M.vertex c).y.p, .ofInt (M.vertex c).y.q, .ofInt (M.vertex c).y.r, .ofInt (M.vertex c).y.s⟩,
        Affine.num basis ⟨.ofInt (M.vertex c).z.p, .ofInt (M.vertex c).z.q, .ofInt (M.vertex c).z.r, .ofInt (M.vertex c).z.s⟩⟩⟩ := by
    fin_cases c <;> rfl
  rw [e]
  constructor
  · funext i; fin_cases i <;> simp [toIntVec, toInt_ofInt, centerVertex, vertexCoord]
  · funext i; fin_cases i <;> simp [toIntVec, toInt_num, Affine.poly, toInt_ofInt, vertexPoly, vertexCoord]

/-- The largest change of an affine function in the box. -/
def variation (u : AffineFn) : ℤ := |u.q| + |u.r| + |u.s|

theorem vertexOK_spec {u v : AffineFn} (h : vertexOK u v = true) : variation u ^ 2 + 2 * variation v ^ 2 ≤ 2300000 ^ 2 ∧
    (|u.p| + variation u) ^ 2 + 2 * (|v.p| + variation v) ^ 2 ≤ 140000000 ^ 2 := by
  simp only [vertexOK, letNat_eq, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have h1 := Nat.le_of_ble_eq_true h1
  have h2 := Nat.le_of_ble_eq_true h2
  simp only [Nat.add_eq, Nat.mul_eq] at h1 h2
  have h1 : (_ : ℤ) ≤ _ := Int.ofNat_le.mpr h1
  have h2 : (_ : ℤ) ≤ _ := Int.ofNat_le.mpr h2
  push_cast at h1 h2
  simp only [variation]
  constructor <;> linarith

theorem variation_sq_le {M : SolidFamily} (h : VerticesOK M) (c : Fin 7) : ∑ i, variation (vertexCoord M c i) ^ 2 ≤ 2300000 ^ 2 ∧
    ∑ i, (|(vertexCoord M c i).p| + variation (vertexCoord M c i)) ^ 2 ≤ 140000000 ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := h
  have h1 := vertexOK_spec h1
  have h2 := vertexOK_spec h2
  have h3 := vertexOK_spec h3
  simp only [Fin.sum_univ_three]
  fin_cases c <;> simp [vertexCoord, SolidFamily.vertex] <;> constructor <;> linarith

theorem eval_sub_le {t : Fin 3 → ℝ} (ht : ∀ i, |t i| ≤ 1) (u : AffineFn) : |u.eval t - u.p| ≤ variation u := by
  have m : ∀ (n : ℤ) i, |(n : ℝ) * t i| ≤ |n| := fun n i => by
    rw [abs_mul, Int.cast_abs]; exact mul_le_of_le_one_right (abs_nonneg _) (ht i)
  rw [AffineFn.eval, show (u.p + u.q * t 0 + u.r * t 1 + u.s * t 2 - u.p : ℝ) = u.q * t 0 + u.r * t 1 + u.s * t 2 by ring, variation]
  push_cast
  exact (abs_add_three _ _ _).trans (add_le_add (add_le_add (by exact_mod_cast m u.q 0) (by exact_mod_cast m u.r 1)) (by exact_mod_cast m u.s 2))

/-- Three real numbers as a vector. -/
noncomputable def realVec (u : Fin 3 → ℝ) : ℝ³ := WithLp.toLp 2 u

/-- Three integers as a vector. -/
noncomputable def intVec (u : Fin 3 → ℤ) : ℝ³ := realVec fun i => u i

theorem norm_realVec_le {u : Fin 3 → ℝ} {v : Fin 3 → ℤ} {B : ℕ} (h : ∀ i, |u i| ≤ v i) (hB : ∑ i, v i ^ 2 ≤ (B : ℤ) ^ 2) : ‖realVec u‖ ≤ B := by
  refine le_of_sq_le_sq ?_ (Nat.cast_nonneg _)
  rw [EuclideanSpace.norm_sq_eq]
  have : ((∑ i, v i ^ 2 : ℤ) : ℝ) ≤ ((B : ℤ) ^ 2 : ℤ) := by exact_mod_cast hB
  push_cast at this
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) this
  exact pow_le_pow_left₀ (norm_nonneg _) (h i) 2

section
variable {M : SolidFamily} (hM : VerticesOK M) {t : Fin 3 → ℝ} (ht : ∀ i, |t i| ≤ 1)
include hM

theorem bounded_vertex (c : Fin 7) (i : Fin 3) : Bounded 1 (2 ^ 31) (vertexPoly M c i) := by
  have h := (variation_sq_le hM c).2
  have h1 : (|(vertexCoord M c i).p| + variation (vertexCoord M c i)) ^ 2 ≤ 140000000 ^ 2 :=
    (Finset.single_le_sum (f := fun i => (|(vertexCoord M c i).p| + variation (vertexCoord M c i)) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans h
  have h2 := abs_le_of_sq_le_sq' h1 (by norm_num)
  refine (bounded_affine (B := 140000000) ?_).mono (by norm_num)
  have := h2.2
  unfold variation at this
  linarith

include ht

theorem norm_solid_le (c : Fin 7) : ‖M.solid t c‖ ≤ 140000000 := by
  refine norm_realVec_le (u := fun i => (vertexCoord M c i).eval t) (v := fun i => |(vertexCoord M c i).p| + variation (vertexCoord M c i)) (B := 140000000)
    (fun i => ?_) (variation_sq_le hM c).2 |>.trans_eq' ?_
  · have h1 := eval_sub_le ht (vertexCoord M c i)
    have h2 := abs_sub_abs_le_abs_sub ((vertexCoord M c i).eval t) (vertexCoord M c i).p
    push_cast; linarith
  · congr 1; ext i; fin_cases i <;> rfl

theorem norm_solid_sub_le (c : Fin 7) : ‖M.solid t c - intVec (centerVertex M c)‖ ≤ 2300000 := by
  refine norm_realVec_le (u := fun i => (vertexCoord M c i).eval t - (vertexCoord M c i).p) (v := fun i => variation (vertexCoord M c i)) (B := 2300000)
    (fun i => eval_sub_le ht _) (variation_sq_le hM c).1 |>.trans_eq' ?_
  congr 1; ext i; fin_cases i <;> rfl
end

open MvPolynomial

/-! ## Integers as polynomials -/

theorem num_C (n : ℤ) : num (C n) = n := by simp [num]

theorem value_C (t : Fin 3 → ℝ) (n : ℤ) : value t (C n) = n := by simp [value]

theorem bounded_one : Bounded 1 8 onePoly := by simpa [affinePoly] using bounded_affine (c := 1) (x := 0) (y := 0) (z := 0) (B := 1) (by simp)

theorem Bounded.crossProduct {n n' : ℕ} {b b' : ℤ} {u v : Fin 3 → Poly} (hu : ∀ i, Bounded n b (u i)) (hv : ∀ i, Bounded n' b' (v i)) (i : Fin 3) :
    Bounded (n + n') (2 * (b * b')) (crossProduct u v i) := by
  have h : ∀ j k, Bounded (n + n') (2 * (b * b')) (u j * v k - u k * v j) := fun j k => (((hu j).mul (hv k)).sub ((hu k).mul (hv j))).mono (by linarith)
  fin_cases i
  exacts [h 1 2, h 2 0, h 0 1]

theorem Bounded.dotProduct {n n' : ℕ} {b b' : ℤ} {u v : Fin 3 → Poly} (hu : ∀ i, Bounded n b (u i)) (hv : ∀ i, Bounded n' b' (v i)) :
    Bounded (n + n') (3 * (b * b')) (dotProduct u v) := by
  rw [Matrix.vec3_dotProduct]
  exact ((((hu 0).mul (hv 0)).add ((hu 1).mul (hv 1))).add ((hu 2).mul (hv 2))).mono (by linarith)

/-! ## Sides -/

/-- The numbers of the vertices are less than 7. -/
def Side.Ok (s : Side) : Prop := s.point < 7 ∧ s.start < 7 ∧ s.stop < 7

/-- The vertex with a number, or the last one if there is none. -/
def fin7 (i : ℕ) : Fin 7 := if h : i < 7 then ⟨i, h⟩ else 6

theorem fin7_val {i : ℕ} (h : i < 7) : (fin7 i : ℕ) = i := by simp [fin7, h]

section
variable (M : SolidFamily) (w : Fin 3 → ℤ) (N : ℤ)

/-- The vector from the vertex `a` to `b`. -/
noncomputable def edgePoly (a b : ℕ) (i : Fin 3) : Poly := vertexPoly M (fin7 b) i - vertexPoly M (fin7 a) i

/-- The normal vector of a side in the picture. -/
noncomputable def normalPoly (s : Side) : Fin 3 → Poly := crossProduct (fun i => C (w i)) (edgePoly M s.start s.stop)

/-- Twice the area of the triangle of a side and its point in the picture, times the length of the view. It is positive if the point lies to the left. -/
noncomputable def orientationPoly (s : Side) : Poly := dotProduct (normalPoly M w s) (edgePoly M s.start s.point)

variable {M w}

theorem bounded_edge (hM : VerticesOK M) (a b : ℕ) (i : Fin 3) : Bounded 1 (2 ^ 32) (edgePoly M a b i) :=
    ((bounded_vertex hM _ i).sub (bounded_vertex hM _ i)).mono (by norm_num)

theorem bounded_normal (hM : VerticesOK M) (hw : ∀ i, |w i| ≤ 2 ^ 14) (s : Side) (i : Fin 3) : Bounded 1 (2 ^ 47) (normalPoly M w s i) :=
  (Bounded.crossProduct (fun i => (Bounded.const (w i)).mono (hw i)) (bounded_edge hM s.start s.stop) i).mono (by norm_num)

theorem bounded_orientation (hM : VerticesOK M) (hw : ∀ i, |w i| ≤ 2 ^ 14) (s : Side) : Bounded 2 (2 ^ 81) (orientationPoly M w s) :=
  ((Bounded.dotProduct (bounded_normal hM hw s) (bounded_edge hM s.start s.point))).mono (by norm_num)

theorem toIntVec_edge {a b : ℕ} (ha : a < 7) (hb : b < 7) :
    toIntVec ((vertexAt (vertexList M) b).poly.sub (vertexAt (vertexList M) a).poly) = fun i => num (edgePoly M a b i) := by
  have h1 := (vertexAt_vertexList M (fin7 a)).2
  have h2 := (vertexAt_vertexList M (fin7 b)).2
  rw [fin7_val ha] at h1
  rw [fin7_val hb] at h2
  rw [toIntVec_sub, h1, h2]
  funext i; simp [edgePoly]

theorem toIntVec_normal {W : SignedVector} (hW : toIntVec W = w) {s : Side} (hs : s.Ok) :
    toIntVec (W.cross ((vertexAt (vertexList M) s.stop).poly.sub (vertexAt (vertexList M) s.start).poly)) = fun i => num (normalPoly M w s i) := by
  rw [toIntVec_cross, toIntVec_edge hs.2.1 hs.2.2, hW, normalPoly, map_crossProduct]
  simp only [num_C]

theorem trianglesOK_spec {W : SignedVector} (hW : toIntVec W = w) (hM : VerticesOK M) (hw : ∀ i, |w i| ≤ 2 ^ 14) {l o : ℕ} (hl : l ≤ 2 ^ 80)
    (ho : (o : ℤ) = num onePoly) : ∀ {L : List Side}, (∀ s ∈ L, s.Ok) →
    trianglesOK W (vertexList M) (l.mul (o.mul o)) (signBits 1) L = true → ∀ s ∈ L, ∀ t : Fin 3 → ℝ, (∀ i, |t i| ≤ 1) → (l : ℝ) ≤ value t
      (orientationPoly M w s)
  | [], _, _ => fun _ h => absurd h List.not_mem_nil
  | s :: L, hL, h => by
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp hL
    simp only [trianglesOK, letVector_eq, letSigned_eq, Bool.and_eq_true] at h
    obtain ⟨⟨a1, a2⟩, a3⟩ := h
    refine List.forall_mem_cons.mpr ⟨fun t ht => ?_, trianglesOK_spec hW hM hw hl ho h2 a3⟩
    have e2 : toInt ((W.cross ((vertexAt (vertexList M) s.stop).poly.sub (vertexAt (vertexList M) s.start).poly)).dot
      ((vertexAt (vertexList M) s.point).poly.sub (vertexAt (vertexList M) s.start).poly)) = num (orientationPoly M w s) := by
      rw [toInt_dot, toIntVec_normal hW h1, toIntVec_edge h1.2.1 h1.1, orientationPoly, map_dotProduct]
    have b1 : Bounded 2 (2 ^ 175 - 1) (orientationPoly M w s - C (l : ℤ) * (onePoly * onePoly)) := by
      refine ((bounded_orientation hM hw s).sub ((bounded_one.mul bounded_one).smul (l : ℤ))).mono ?_
      rw [abs_of_nonneg (Int.natCast_nonneg l)]
      have : (l : ℤ) ≤ 2 ^ 80 := by exact_mod_cast hl
      linarith [show (2 : ℤ) ^ 81 + 2 ^ 80 * (8 * 8) ≤ 2 ^ 175 - 1 by norm_num]
    have := num_nonneg (by norm_num) (by norm_num) b1 (V := _) ?_ (Nat.eq_of_beq_eq_true a2) ht
    · rw [map_sub, map_mul, map_mul, value_one, value_C] at this
      push_cast at this
      linarith
    · rw [map_sub, map_mul, map_mul, num_C, ← ho, ← e2, toInt]
      have := Nat.le_of_ble_eq_true a1
      simp only [Nat.sub_eq, Nat.add_eq, Nat.mul_eq] at this ⊢
      push_cast [this]; ring

end

/-! ## The velocity to the inside of a side -/

/-- How the vertex `c` moves if the displacement is the unit vector `q`. -/
def unitMove (q : Fin 6) (c : ℕ) : Fin 3 → ℤ :=
  match c with
  | 1 => ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], 0, 0, 0] q
  | 2 => ![![-1, 0, 0], ![0, 0, -1], ![0, -1, 0], 0, 0, 0] q
  | 4 => ![0, 0, 0, ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] q
  | 5 => ![0, 0, 0, ![-1, 0, 0], ![0, 0, -1], ![0, -1, 0]] q
  | _ => 0

theorem abs_unitMove_le (q : Fin 6) (i : Fin 3) : ∀ c, |unitMove q c i| ≤ 1
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => by revert q i; decide
  | _ + 7 => by simp [unitMove]

/-- The angular velocities of the map. -/
noncomputable def rotationPoly (m : Fin 6 → Motion) (q : Fin 6) : Fin 3 → Poly := ![(m q).x.poly, (m q).y.poly, (m q).z.poly]

/-- The velocities of the map. -/
noncomputable def velocityPoly (m : Fin 6 → Motion) (q : Fin 6) : Fin 3 → Poly := ![(m q).u.poly, (m q).v.poly, (m q).w.poly]

/-- The part of `insideSpeedPoly` that comes from the displacement. -/
noncomputable def displacementTerm (M : SolidFamily) (w : Fin 3 → ℤ) (N : ℤ) (q : Fin 6) (s : Side) : Poly :=
    dotProduct (fun i => C N * (onePoly * onePoly) * normalPoly M w s i) fun i => C (unitMove q s.point i)

/-- The factor of the angular velocity in `insideSpeedPoly`. -/
noncomputable def momentPoly (M : SolidFamily) (w : Fin 3 → ℤ) (s : Side) : Fin 3 → Poly := crossProduct (vertexPoly M (fin7 s.point)) (normalPoly M w s)

/-- The factor of the velocity in `insideSpeedPoly`. -/
noncomputable def scaledNormal (M : SolidFamily) (w : Fin 3 → ℤ) (s : Side) (i : Fin 3) : Poly := C (2 ^ 27) * onePoly * normalPoly M w s i

/-- `N` times the velocity of the point of `s` to the inside of the side, times the length of the side and of the view. -/
noncomputable def insideSpeedPoly (M : SolidFamily) (w : Fin 3 → ℤ) (N : ℤ) (m : Fin 6 → Motion) (q : Fin 6) (s : Side) : Poly :=
  displacementTerm M w N q s + dotProduct (rotationPoly m q) (momentPoly M w s) + dotProduct (velocityPoly m q) (scaledNormal M w s)

/-- The coefficients of an affine function are small. -/
def Affine.Small (u : Affine) : Prop := |toInt u.const| + |toInt u.x| + |toInt u.y| + |toInt u.z| ≤ 2 ^ 19

/-- The coefficients of a motion are small. -/
structure Motion.Small (m : Motion) : Prop where
  x : m.x.Small
  y : m.y.Small
  z : m.z.Small
  u : m.u.Small
  v : m.v.Small
  w : m.w.Small

theorem Affine.Small.bounded {u : Affine} (h : u.Small) : Bounded 1 (2 ^ 22) u.poly := (bounded_affine h).mono (by norm_num)

section
variable {M : SolidFamily} {w : Fin 3 → ℤ} {N : ℤ} {m : Fin 6 → Motion} (hM : VerticesOK M) (hw : ∀ i, |w i| ≤ 2 ^ 14) (hN : |N| ≤ 2 ^ 42)
    (hm : ∀ q, (m q).Small)
include hM hw hN hm

theorem bounded_insideSpeedPoly (q : Fin 6) (s : Side) : Bounded 3 (2 ^ 106) (insideSpeedPoly M w N m q s) := by
  have hn := bounded_normal hM hw s
  have ho : ∀ i, Bounded 1 (2 ^ 22) (rotationPoly m q i) := fun i => by fin_cases i; exacts [(hm q).x.bounded, (hm q).y.bounded, (hm q).z.bounded]
  have ht : ∀ i, Bounded 1 (2 ^ 22) (velocityPoly m q i) := fun i => by fin_cases i; exacts [(hm q).u.bounded, (hm q).v.bounded, (hm q).w.bounded]
  have hv : ∀ i, Bounded 0 1 (C (unitMove q s.point i)) := fun i => (Bounded.const _).mono (abs_unitMove_le q i s.point)
  have h1 : Bounded 3 (3 * (2 ^ 42 * (8 * 8) * 2 ^ 47 * 1)) (displacementTerm M w N q s) :=
    Bounded.dotProduct (n := 3) (n' := 0) (fun i => (((bounded_one.mul bounded_one).smul N).mul (hn i)).mono (by
      have := mul_le_mul_of_nonneg_right hN (show (0 : ℤ) ≤ 8 * 8 * 2 ^ 47 by norm_num)
      linarith)) hv
  have h2 := Bounded.dotProduct ho (Bounded.crossProduct (bounded_vertex hM (fin7 s.point)) hn)
  have h3 : Bounded 3 (3 * (2 ^ 22 * (2 ^ 27 * 8 * 2 ^ 47))) (dotProduct (velocityPoly m q) (scaledNormal M w s)) :=
    Bounded.dotProduct (n := 1) (n' := 2) ht fun i =>
    ((bounded_one.smul (2 ^ 27)).mul (hn i)).mono (by norm_num)
  exact ((h1.add h2).add h3).mono (by norm_num)
end

end NearSept.Within
