module

public import MathlibSubset
public import SeptopertFamilyWithin.Leaf

/-!
# What the test of a rule says

`RuleData` are the numbers of a rule, and `RulePasses` is the content of its test, in terms of integers and polynomials. `ruleOK_spec` proves it from the
program.
-/

@[expose] public section

namespace NearSept.Within
open NearSept.Cube
open scoped Matrix

/-! ## Outlines -/

/-- The same as a `Cube.Hold`. -/
def HoldCode.toHold : HoldCode → Hold
  | .inner a b d => .inner (fin7 a) (fin7 b) (fin7 d)
  | .corner a b => .corner (fin7 a) (fin7 b)

/-- The triangles for the vertex `c`. -/
def trianglesAt (c : ℕ) : HoldCode → List Side
  | .inner a b d => [⟨d, a, b⟩, ⟨c, a, b⟩, ⟨c, b, d⟩, ⟨c, d, a⟩]
  | .corner a b => [⟨b, c, a⟩]

/-- The sides that bound the motion of the vertex `c`. -/
def cornerSidesAt (c : ℕ) : HoldCode → List Side
  | .inner .. => []
  | .corner a b => [⟨c, c, a⟩, ⟨c, b, c⟩]

theorem triangles_eq : ∀ (C : List HoldCode) (c : ℕ), triangles C c = (C.zipIdx c).flatMap fun k => trianglesAt k.2 k.1
  | [], _ => rfl
  | .inner .. :: C, c | .corner .. :: C, c => by rw [triangles, triangles_eq C]; rfl

theorem cornerSides_eq : ∀ (C : List HoldCode) (c : ℕ), cornerSides C c = (C.zipIdx c).flatMap fun k => cornerSidesAt k.2 k.1
  | [], _ => rfl
  | .inner .. :: C, c | .corner .. :: C, c => by rw [cornerSides, cornerSides_eq C]; rfl

section
variable {C : List HoldCode} (h : outlineOK C = true)
include h

theorem outline_length : C.length = 7 := by
  simp only [outlineOK, Bool.and_eq_true] at h
  exact Nat.eq_of_beq_eq_true h.1

/-- How the vertex `c` is caught. -/
def holdAt (C : List HoldCode) (c : Fin 7) : HoldCode := C.getD c (.corner 0 0)

theorem holdAt_mem (c : Fin 7) : (holdAt C c, (c : ℕ)) ∈ C.zipIdx 0 := by
  have hc : (c : ℕ) < C.length := by rw [outline_length h]; exact c.isLt
  rw [List.mem_zipIdx_iff_getElem?, holdAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]; rfl

theorem triangles_mem (c : Fin 7) : ∀ s ∈ trianglesAt c (holdAt C c), s ∈ triangles C 0 := fun _ hs => by
  rw [triangles_eq]; exact List.mem_flatMap.mpr ⟨_, holdAt_mem h c, hs⟩

theorem cornerSides_mem (c : Fin 7) : ∀ s ∈ cornerSidesAt c (holdAt C c), s ∈ cornerSides C 0 := fun _ hs => by
  rw [cornerSides_eq]; exact List.mem_flatMap.mpr ⟨_, holdAt_mem h c, hs⟩

theorem outline_get {k : HoldCode × ℕ} (hk : k ∈ C.zipIdx 0) : k.2 < 7 ∧ k.1.ok = true := by
  obtain ⟨h1, h2, h3⟩ := List.mem_zipIdx hk
  have hl := outline_length h
  simp only [outlineOK, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨by omega, h3 ▸ h.2 _ (List.getElem_mem _)⟩

theorem triangles_ok : ∀ s ∈ triangles C 0, s.Ok := fun s hs => by
  rw [triangles_eq] at hs
  obtain ⟨⟨k, c⟩, hk, hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨hc, hk⟩ := outline_get h hk
  cases k <;> simp only [HoldCode.ok, Bool.and_eq_true, Nat.blt_eq] at hk <;> simp only [trianglesAt, List.mem_cons, List.not_mem_nil, or_false] at hs
  · rcases hs with rfl | rfl | rfl | rfl <;> simp only [Side.Ok] <;> omega
  · subst hs; simp only [Side.Ok]; omega

theorem cornerSides_ok : ∀ s ∈ cornerSides C 0, s.Ok := fun s hs => by
  rw [cornerSides_eq] at hs
  obtain ⟨⟨k, c⟩, hk, hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨hc, hk⟩ := outline_get h hk
  cases k <;> simp only [HoldCode.ok, Bool.and_eq_true, Nat.blt_eq] at hk <;> simp only [cornerSidesAt, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> simp only [Side.Ok] <;> omega
end

/-! ## The map -/

/-- The angular velocities in the center of the box. -/
def centerRotation (m : Fin 6 → Motion) (q : Fin 6) : Fin 3 → ℤ := ![toInt (m q).x.const, toInt (m q).y.const, toInt (m q).z.const]

/-- The velocities in the center of the box. -/
def centerVelocity (m : Fin 6 → Motion) (q : Fin 6) : Fin 3 → ℤ := ![toInt (m q).u.const, toInt (m q).v.const, toInt (m q).w.const]

/-- The sum of the squares of the coefficients of the parameters. -/
def Affine.slopeSqInt (u : Affine) : ℤ := toInt u.x ^ 2 + toInt u.y ^ 2 + toInt u.z ^ 2

theorem slopeSq_eq (u : Affine) : (u.slopeSq : ℤ) = u.slopeSqInt := by
  change ((u.x.sq + u.y.sq + u.z.sq : ℕ) : ℤ) = _
  push_cast; rw [toInt_sq, toInt_sq, toInt_sq]; rfl

theorem mapSquares_spec (m : Fin 6 → Motion) {o o' u' : ℕ} (h : mapSquares [m 0, m 1, m 2, m 3, m 4, m 5] = ⟨o, o', u'⟩) :
    (o : ℤ) = ∑ q, dotProduct (centerRotation m q) (centerRotation m q) ∧ (o' : ℤ) = ∑ q, ((m q).x.slopeSqInt + (m q).y.slopeSqInt + (m q).z.slopeSqInt) ∧
      (u' : ℤ) = ∑ q, ((m q).u.slopeSqInt + (m q).v.slopeSqInt + (m q).w.slopeSqInt) := by
  simp only [mapSquares, MapSquares.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  simp only [Fin.sum_univ_six, Nat.add_eq]
  push_cast
  simp only [toInt_sq, slopeSq_eq]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.vec3_dotProduct, centerRotation, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  · ring
  · ring

/-- `N` times the velocity of the vertex `c` in the picture, in the center of the box, if the displacement is the unit vector `q`. -/
def centerSpeed (M : SolidFamily) (w : Fin 3 → ℤ) (N : ℤ) (m : Fin 6 → Motion) (q : Fin 6) (c : Fin 7) : Fin 3 → ℤ :=
  crossProduct w (N • unitMove q c + crossProduct (centerRotation m q) (centerVertex M c) + (2 ^ 27 : ℤ) • centerVelocity m q)

theorem centerMotions_eq (w : SignedVector) (s : SignedNat) (k : List CenterMotion → Bool) : ∀ L : List Motion, centerMotions w s L k =
    k (L.map fun m => ⟨⟨m.x.const, m.y.const, m.z.const⟩, w.dot ⟨m.x.const, m.y.const, m.z.const⟩, w.cross (.smul s ⟨m.u.const, m.v.const, m.w.const⟩)⟩)
  | [] => rfl
  | m :: L => by rw [centerMotions, letVector_eq, letSigned_eq, letVector_eq, centerMotions_eq w s _ L]; rfl

theorem toIntVec_unitDisplacement {W : SignedVector} {w : Fin 3 → ℤ} (hW : toIntVec W = w) (N : ℕ) (q : Fin 6) :
    ∀ c, toIntVec (unitDisplacement (W.cross ⟨⟨N, 0⟩, .zero, .zero⟩) (W.cross ⟨.zero, ⟨N, 0⟩, .zero⟩)
    (W.cross ⟨.zero, .zero, ⟨N, 0⟩⟩) c q) = crossProduct w ((N : ℤ) • unitMove q c)
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => by
    subst hW
    funext i
    fin_cases q <;> fin_cases i <;> simp [unitDisplacement, unitMove, toIntVec, SignedVector.neg, SignedVector.cross, SignedVector.zero, toInt_add,
      toInt_neg, toInt_mul, toInt_nat, toInt_zero, cross_apply]
  | c + 7 => by
    funext i
    have : unitDisplacement (W.cross ⟨⟨N, 0⟩, .zero, .zero⟩) (W.cross ⟨.zero, ⟨N, 0⟩, .zero⟩) (W.cross ⟨.zero, .zero, ⟨N, 0⟩⟩) (c + 7) q = .zero := rfl
    rw [this, toIntVec_zero]
    fin_cases i <;> simp [unitMove, cross_apply]

theorem centerSpeed_eq (w k o t v : Fin 3 → ℤ) : dotProduct w k • o + -dotProduct w o • k + (crossProduct w ((2 ^ 27 : ℤ) • t) + crossProduct w v) =
    crossProduct w (v + crossProduct o k + (2 ^ 27 : ℤ) • t) := by
  funext i
  fin_cases i <;> simp only [cross_apply, Matrix.vec3_dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.reduceFinMk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val,
    Fin.zero_eta, Fin.mk_one] <;> ring

theorem speedSq_spec {W : SignedVector} {w : Fin 3 → ℤ} (hW : toIntVec W = w) (M : SolidFamily) (N : ℕ) (m : Fin 6 → Motion) (c : Fin 7)
    {T : List CenterMotion} {E : ℕ} (hE : E = 2 ^ 27)
    (hT : T = [m 0, m 1, m 2, m 3, m 4, m 5].map fun m => ⟨⟨m.x.const, m.y.const, m.z.const⟩, W.dot ⟨m.x.const, m.y.const, m.z.const⟩,
      W.cross (.smul ⟨E, 0⟩ ⟨m.u.const, m.v.const, m.w.const⟩)⟩) :
    (speedSq (W.cross ⟨⟨N, 0⟩, .zero, .zero⟩) (W.cross ⟨.zero, ⟨N, 0⟩, .zero⟩) (W.cross ⟨.zero, .zero, ⟨N, 0⟩⟩) (vertexAt (vertexList M) c).center
      (W.dot (vertexAt (vertexList M) c).center) c T 0 : ℤ) = ∑ q, dotProduct (centerSpeed M w N m q c) (centerSpeed M w N m q c) := by
  have key : ∀ (m₀ : Motion) (q : Fin 6) (i : ℕ), m₀ = m q → i = q →
    toIntVec (((SignedVector.smul (W.dot (vertexAt (vertexList M) c).center) ⟨m₀.x.const, m₀.y.const, m₀.z.const⟩).add
      (.smul (W.dot ⟨m₀.x.const, m₀.y.const, m₀.z.const⟩).neg (vertexAt (vertexList M) c).center)).add
        ((W.cross (.smul ⟨E, 0⟩ ⟨m₀.u.const, m₀.v.const, m₀.w.const⟩)).add
      (unitDisplacement (W.cross ⟨⟨N, 0⟩, .zero, .zero⟩) (W.cross ⟨.zero, ⟨N, 0⟩, .zero⟩) (W.cross ⟨.zero, .zero, ⟨N, 0⟩⟩) c i))) =
        centerSpeed M w N m q c := by
    rintro _ q _ rfl rfl
    have e1 : toIntVec ⟨(m q).x.const, (m q).y.const, (m q).z.const⟩ = centerRotation m q := rfl
    have e2 : toIntVec ⟨(m q).u.const, (m q).v.const, (m q).w.const⟩ = centerVelocity m q := rfl
    rw [toIntVec_add, toIntVec_add, toIntVec_add, toIntVec_smul, toIntVec_smul, toIntVec_cross, toIntVec_smul, toInt_neg, toInt_dot, toInt_dot,
      toIntVec_unitDisplacement hW, e1, e2, (vertexAt_vertexList M c).1, hW, centerSpeed,
      show toInt ⟨E, 0⟩ = 2 ^ 27 by simp [toInt, hE]]
    exact centerSpeed_eq ..
  subst hT
  simp only [List.map_cons, List.map_nil, speedSq, letVector_eq, letNat_eq, Nat.add_eq]
  push_cast
  simp only [toIntVec_sq, Fin.sum_univ_six]
  rw [key (m 0) 0 0 rfl rfl, key (m 1) 1 1 rfl rfl, key (m 2) 2 2 rfl rfl, key (m 3) 3 3 rfl rfl, key (m 4) 4 4 rfl rfl, key (m 5) 5 5 rfl rfl]
  ring

theorem speeds_spec {w x y z : SignedVector} {d : ℕ} {L : List CenterMotion} : ∀ {V : List Vertex} {c : ℕ} {k : List ℕ → Bool},
    speeds w x y z d L V c k = true →
    ∃ S, k S = true ∧ ∀ i < V.length, S.getD i 0 = sqrtUp (speedSq x y z (vertexAt V i).center (w.dot (vertexAt V i).center) (c + i) L 0) + d
  | [], _, _, h => ⟨_, h, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | v :: V, c, k, h => by
    simp only [speeds, letSigned_eq, letNat_eq] at h
    obtain ⟨S, h, hS⟩ := speeds_spec h
    refine ⟨_, h, fun i hi => ?_⟩
    cases i with
    | zero => rfl
    | succ i =>
      have := hS i (by simpa using hi)
      rwa [show c.succ + i = c + (i + 1) by omega] at this

theorem le_largest : ∀ (S : List ℕ) (i : ℕ), S.getD i 0 ≤ largest S
  | [], _ => Nat.zero_le _
  | n :: S, i => by
    have h : n ≤ largest (n :: S) ∧ largest S ≤ largest (n :: S) := by
      rw [largest, letNat_eq]
      split
      · next h => exact ⟨Nat.le_of_ble_eq_true h, le_rfl⟩
      · next h => exact ⟨le_rfl, (not_le.mp fun h' => by rw [Nat.ble_eq_true_of_le h'] at h; exact absurd h (by decide)).le⟩
    cases i with
    | zero => exact h.1
    | succ i => exact (le_largest S i).trans h.2

/-! ## Decoding -/

theorem decodeAffine_spec {b d g D : ℕ} (hb : b < 16) (hd : d + g ≤ 17) {k : Affine → ℕ → Bool} (h : decodeAffine b d g D k = true) :
    ∃ u D', u.Small ∧ k u D' = true := by
  simp only [decodeAffine, letSigned_eq, letNat_eq] at h
  refine ⟨_, _, ?_, h⟩
  have co : ∀ D : ℕ, |toInt ⟨(D.mod (Nat.pow 2 d)).shiftLeft g, Nat.shiftLeft 1 ((d.sub 1).add g)⟩| ≤ 2 ^ 17 := fun D => by
    have h1 : D % 2 ^ d < 2 ^ d := Nat.mod_lt _ (Nat.two_pow_pos _)
    have h2 : D % 2 ^ d * 2 ^ g ≤ 2 ^ 17 := by
      calc _ ≤ 2 ^ d * 2 ^ g := Nat.mul_le_mul_right _ h1.le
        _ = 2 ^ (d + g) := (pow_add _ _ _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hd
    have h3 : 2 ^ (d - 1 + g) ≤ 2 ^ 17 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 := Nat.two_pow_pos (d - 1 + g)
    change |(((D % 2 ^ d) <<< g : ℕ) : ℤ) - ((1 <<< (d - 1 + g) : ℕ) : ℤ)| ≤ _
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, abs_le]
    omega
  have cc : |toInt ⟨D.mod (Nat.pow 2 b), Nat.pow 2 (b.sub 1)⟩| ≤ 2 ^ 15 := by
    have h1 : D % 2 ^ b < 2 ^ b := Nat.mod_lt _ (Nat.two_pow_pos _)
    have h2 : 2 ^ b ≤ 2 ^ 15 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ (b - 1) ≤ 2 ^ 15 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 := Nat.two_pow_pos (b - 1)
    change |((D % 2 ^ b : ℕ) : ℤ) - ((2 ^ (b - 1) : ℕ) : ℤ)| ≤ _
    rw [abs_le]; omega
  exact (add_le_add (add_le_add (add_le_add cc (co _)) (co _)) (co _)).trans (by norm_num : (2 : ℤ) ^ 15 + 2 ^ 17 + 2 ^ 17 + 2 ^ 17 ≤ 2 ^ 19)

theorem zero_small : Affine.zero.Small := by unfold Affine.Small; decide

theorem decodeMotion_spec {j b d g D : ℕ} (hb : b < 16) (hd : d + g ≤ 17) {k : Motion → ℕ → Bool} (h : decodeMotion j b d g D k = true) :
    ∃ m D', m.Small ∧ k m D' = true := by
  unfold decodeMotion at h
  obtain ⟨x, _, hx, h⟩ := decodeAffine_spec hb hd h
  obtain ⟨y, _, hy, h⟩ := decodeAffine_spec hb hd h
  obtain ⟨z, _, hz, h⟩ := decodeAffine_spec hb hd h
  obtain ⟨u, _, hu, h⟩ := decodeAffine_spec hb hd h
  obtain ⟨v, _, hv, h⟩ := decodeAffine_spec hb hd h
  match j, h with
  | 0, h => exact ⟨⟨x, y, z, .zero, u, v⟩, _, ⟨hx, hy, hz, zero_small, hu, hv⟩, h⟩
  | 1, h => exact ⟨⟨x, y, z, u, .zero, v⟩, _, ⟨hx, hy, hz, hu, zero_small, hv⟩, h⟩
  | _ + 2, h => exact ⟨⟨x, y, z, u, v, .zero⟩, _, ⟨hx, hy, hz, hu, hv, zero_small⟩, h⟩

theorem decodeMotions_spec {j b d g : ℕ} (hb : b < 16) (hd : d + g ≤ 17) : ∀ {n D : ℕ} {k : List Motion → Bool}, decodeMotions j b d g n D k = true →
    ∃ L, L.length = n ∧ (∀ m ∈ L, m.Small) ∧ k L = true
  | 0, _, _, h => ⟨_, rfl, fun _ h => absurd h List.not_mem_nil, h⟩
  | n + 1, D, k, h => by
    obtain ⟨m, _, hm, h⟩ := decodeMotion_spec hb hd h
    obtain ⟨L, hl, hL, h⟩ := decodeMotions_spec hb hd h
    exact ⟨_, by rw [List.length_cons, hl], List.forall_mem_cons.mpr ⟨hm, hL⟩, h⟩

theorem decodeMotions_six {j b d g D : ℕ} (hb : b < 16) (hd : d + g ≤ 17) {k : List Motion → Bool} (h : decodeMotions j b d g 6 D k = true) :
    ∃ m : Fin 6 → Motion, (∀ q, (m q).Small) ∧ k [m 0, m 1, m 2, m 3, m 4, m 5] = true := by
  obtain ⟨L, hl, hL, h⟩ := decodeMotions_spec hb hd h
  match L, hl with
  | [m₀, m₁, m₂, m₃, m₄, m₅], _ =>
    simp only [List.forall_mem_cons] at hL
    obtain ⟨h0, h1, h2, h3, h4, h5, -⟩ := hL
    exact ⟨![m₀, m₁, m₂, m₃, m₄, m₅], fun q => by fin_cases q; exacts [h0, h1, h2, h3, h4, h5], h⟩

/-! ## The rule -/

/-- What the program computes for a rule.
* `view`: the view `w`.
* `N`: the motions of the map are in units of `1 / N`.
* `map`: the motion for each coordinate of the displacement.
* `outline`: how each vertex is caught.
* `reach`: no vertex moves farther than this in the picture.
* `rot₀`, `rot'`, `tra'`: for a displacement of length 1, bounds for `N` times the angular velocity in the center of the box, for `N` times its change in
  the box, and for `N / 2 ^ 27` times the change of the velocity.
* `speed`: for a displacement of length 1, a bound for `N` times the velocity of each vertex in the picture.
* `margin`: for each corner side, the bound `κ` for the terms of higher order. -/
structure RuleData where
  view : Fin 3 → ℤ
  N : ℕ
  map : Fin 6 → Motion
  outline : List HoldCode
  reach : ℕ
  (rot₀ rot' tra' : ℕ)
  speed : ℕ → ℕ
  margin : Side → ℕ

/-- The content of the test of a rule. The numbers `R` are those of the rule `D`. -/
structure RulePasses (M : SolidFamily) (D : RuleData) (R : InsideSpeeds) : Prop where
  view_le : ∀ i, |D.view i| ≤ 2 ^ 14
  N_pos : 0 < D.N
  N_le : D.N ≤ 2 ^ 42
  map_small : ∀ q, (D.map q).Small
  outline_ok : outlineOK D.outline = true
  sum_rot₀ : ∑ q, centerRotation D.map q ⬝ᵥ centerRotation D.map q ≤ (D.rot₀ : ℤ) ^ 2
  sum_rot' : (∑ q, ((D.map q).x.slopeSqInt + (D.map q).y.slopeSqInt + (D.map q).z.slopeSqInt)) * 3 ≤ (D.rot' : ℤ) ^ 2
  sum_tra' : (∑ q, ((D.map q).u.slopeSqInt + (D.map q).v.slopeSqInt + (D.map q).w.slopeSqInt)) * 3 ≤ (D.tra' : ℤ) ^ 2
  speed_eq : ∀ c : Fin 7, ∃ v : ℕ, ∑ q, centerSpeed M D.view D.N D.map q c ⬝ᵥ centerSpeed M D.view D.N D.map q c ≤ (v : ℤ) ^ 2 ∧
    D.speed c = v + (D.rot' * 140000000 + D.rot₀ * 2300000 + D.tra' * 2 ^ 27) * 10050
  reach_le : ∀ c : Fin 7, D.speed c * 1200 / (D.N * 9950) + 1608 ≤ D.reach
  view_length : 9950 ^ 2 ≤ D.view ⬝ᵥ D.view ∧ D.view ⬝ᵥ D.view ≤ 10050 ^ 2
  N_large : (D.rot₀ + D.rot') * (2400 * 2048) ≤ D.N
  oriented : ∀ r ∈ triangles D.outline 0, ∀ t : Fin 3 → ℝ, (∀ i, |t i| ≤ 1) →
    (D.reach * (D.reach + 280000000) * (4 * 10050) + 1 : ℝ) ≤ value t (orientationPoly M D.view r)
  margin_eq : ∀ r ∈ cornerSides D.outline 0, ∃ v : ℕ,
    crossProduct D.view (centerVertex M (fin7 r.stop) - centerVertex M (fin7 r.start)) ⬝ᵥ crossProduct D.view
      (centerVertex M (fin7 r.stop) - centerVertex M (fin7 r.start)) ≤ (v : ℤ) ^ 2 ∧
    D.margin r = (D.rot₀ + D.rot') * 803 * v + D.reach * D.speed r.point + ((D.rot₀ + D.rot') * 803 * 10050 * (D.reach + 4600000) + 1)
  margin_le : ∀ r ∈ cornerSides D.outline 0, D.margin r ≤ 2 ^ 80
  speeds : InsideSpeedsOf M D.view D.N D.map D.margin (cornerSides D.outline 0) R

theorem centerVertex_sub {M : SolidFamily} {a b : ℕ} (ha : a < 7) (hb : b < 7) :
    toIntVec ((vertexAt (vertexList M) b).center.sub (vertexAt (vertexList M) a).center) = centerVertex M (fin7 b) - centerVertex M (fin7 a) := by
  have h1 := (vertexAt_vertexList M (fin7 a)).1
  have h2 := (vertexAt_vertexList M (fin7 b)).1
  rw [fin7_val ha] at h1
  rw [fin7_val hb] at h2
  rw [toIntVec_sub, h1, h2]

theorem le_sqrtUp_sq {n : ℕ} {k : ℤ} (h : (n : ℤ) = k) : k ≤ (sqrtUp n : ℤ) ^ 2 := by rw [← h]; exact_mod_cast le_sqrtUp n

/-- **The test of a rule.** -/
theorem ruleOK_spec {M : SolidFamily} (hM : VerticesOK M) {H : List (List HoldCode)} {D : ℕ} {k : InsideSpeeds → Bool}
    (h : ruleOK basis H (vertexList M) D k = true) :
    ∃ E R, k R = true ∧ RulePasses M E R := by
  unfold ruleOK at h
  have hp := basis_one
  generalize basis.one.plus = p at h hp
  obtain ⟨E, -, h⟩ := letNat_true h
  rw [letVector_eq] at h
  obtain ⟨N, hN, h⟩ := letNat_true h
  obtain ⟨d, -, h⟩ := letNat_true h
  obtain ⟨g, -, h⟩ := letNat_true h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h⟩ := h
  obtain ⟨m, hm, h⟩ := decodeMotions_six (Nat.mod_lt _ (by norm_num)) (Nat.le_of_ble_eq_true h1) h
  generalize hs : mapSquares _ = z at h
  obtain ⟨o, o', u'⟩ := z
  obtain ⟨s1, s2, s3⟩ := mapSquares_spec m hs
  obtain ⟨o₁, ho₁, h⟩ := letNat_true h
  obtain ⟨o₀, ho₀, h⟩ := letNat_true h
  obtain ⟨oo, hoo, h⟩ := letNat_true h
  obtain ⟨u₁, hu₁, h⟩ := letNat_true h
  obtain ⟨d', hd', h⟩ := letNat_true h
  rw [letVector_eq, letVector_eq, letVector_eq, centerMotions_eq] at h
  obtain ⟨S, h, hS⟩ := speeds_spec h
  obtain ⟨s, hs, h⟩ := letNat_true h
  obtain ⟨x, hx, h⟩ := letNat_true h
  generalize hW : (⟨⟨_, 16384⟩, ⟨_, 16384⟩, ⟨_, 16384⟩⟩ : SignedVector) = W at h hS
  have hw : ∀ i, |toIntVec W i| ≤ 2 ^ 14 := fun i => by
    have : ∀ n : ℕ, |toInt ⟨n.mod 32768, 16384⟩| ≤ 2 ^ 14 := fun n => by
      have := Nat.mod_lt n (show 0 < 32768 by norm_num)
      change |((n % 32768 : ℕ) : ℤ) - 16384| ≤ _
      rw [abs_le]; omega
    subst hW
    fin_cases i; exacts [this _, this _, this _]
  have hN1 : 0 < N ∧ N ≤ 2 ^ 42 := by
    rw [hN]
    refine ⟨Nat.two_pow_pos _, Nat.pow_le_pow_right (by norm_num) ?_⟩
    have := Nat.mod_lt (D.shiftRight 55) (show 0 < 16 by norm_num)
    change (D.shiftRight 55) % 16 + 27 ≤ 42
    omega
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, h⟩ := h
  have hout := c1
  replace c2 := Nat.le_of_ble_eq_true c2
  have hs' : s = largest S * 1200 / (N * 9950) + 1608 := hs
  have hoo' : oo = o₀ + o₁ := hoo
  obtain ⟨R', h, hκ, hR⟩ := sideNumbers_spec rfl hp (cornerSides_ok hout) h
  generalize hκ' : secondOrderBound W M _ _ _ _ = κ at hκ hR
  obtain ⟨R, h, hM'⟩ := insideSpeeds_spec hR h
  refine ⟨⟨toIntVec W, N, m, _, s, o₀, o₁, u₁, fun i => S.getD i 0, κ⟩, R, h, hw, hN1.1, hN1.2, hm, hout, ?_, ?_, ?_, fun c => ?_, fun c => ?_, ?_, ?_, ?_,
    fun r hr => ?_, hκ, hM'⟩
  · rw [ho₀]; exact le_sqrtUp_sq s1
  · rw [ho₁]; exact le_sqrtUp_sq (by rw [← s2]; exact Nat.cast_mul _ _)
  · rw [hu₁]; exact le_sqrtUp_sq (by rw [← s3]; exact Nat.cast_mul _ _)
  · have e := hS c (by simp [vertexList])
    rw [zero_add, hd'] at e
    exact ⟨_, le_sqrtUp_sq (speedSq_spec rfl M N m c rfl rfl), e⟩
  · rw [hs']
    exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.mul_le_mul_right _ (le_largest S c))) _
  · rw [← toIntVec_sq]
    exact ⟨by exact_mod_cast Nat.le_of_ble_eq_true c3, by exact_mod_cast Nat.le_of_ble_eq_true c4⟩
  · rw [← hoo']; exact Nat.le_of_ble_eq_true c5
  · intro r hr t ht
    have := trianglesOK_spec rfl hM hw ?_ hp (triangles_ok hout) c6 r hr t ht
    · refine le_trans (le_of_eq ?_) this
      simp only [Nat.add_eq, Nat.mul_eq]; push_cast; ring
    · simp only [Nat.add_eq, Nat.mul_eq]
      calc _ ≤ 2 ^ 30 * (2 ^ 30 + 280000000) * (4 * 10050) + 1 := by gcongr
        _ ≤ _ := by norm_num
  · have hr' := cornerSides_ok hout r hr
    refine ⟨_, le_sqrtUp_sq (n := (W.cross ((vertexAt (vertexList M) r.stop).center.sub (vertexAt (vertexList M) r.start).center)).sq) ?_, ?_⟩
    · rw [toIntVec_sq, toIntVec_cross, centerVertex_sub hr'.2.1 hr'.2.2]
    · dsimp only
      have hx' : x = oo * 803 := hx
      rw [← hκ', ← hoo', ← hx']; rfl

end NearSept.Within
