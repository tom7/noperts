module

public import MathlibSubset
public import SeptopertFamilyWithin.Pack
public import SeptopertFamilyWithin.Sides

/-!
# The numbers of a rule

A rule has a view `w`, a number `N`, and a map: for each of the six coordinates `q` of the displacement an angular velocity `om m q`, in units of `1 / N`, and a
velocity `ta m q`, in units of `2 ^ 27 / N`.  `rowP` is `N` times the velocity of a corner to the inside of a side, for each coordinate.  This file says which
polynomials the numbers of the checker stand for.
-/

@[expose] public section

namespace NearSept.Within
open NearSept.Cube MvPolynomial

/-! ## Integers as polynomials -/

theorem num_C (n : ℤ) : num (C n) = n := by simp [num]

theorem val_C (t : Fin 3 → ℝ) (n : ℤ) : val t (C n) = n := by simp [val]

theorem bd_one : Bd 1 8 one := by simpa [aff] using bd_aff (c := 1) (x := 0) (y := 0) (z := 0) (B := 1) (by simp)

theorem Bd.crs {n n' : ℕ} {b b' : ℤ} {u v : Fin 3 → Pol} (hu : ∀ i, Bd n b (u i)) (hv : ∀ i, Bd n' b' (v i)) (i : Fin 3) :
    Bd (n + n') (2 * (b * b')) (crs u v i) := by
  have h : ∀ j k, Bd (n + n') (2 * (b * b')) (u j * v k - u k * v j) := fun j k => (((hu j).mul (hv k)).sub ((hu k).mul (hv j))).mono (by linarith)
  fin_cases i
  exacts [h 1 2, h 2 0, h 0 1]

theorem Bd.dt {n n' : ℕ} {b b' : ℤ} {u v : Fin 3 → Pol} (hu : ∀ i, Bd n b (u i)) (hv : ∀ i, Bd n' b' (v i)) :
    Bd (n + n') (3 * (b * b')) (dt u v) :=
  ((((hu 0).mul (hv 0)).add ((hu 1).mul (hv 1))).add ((hu 2).mul (hv 2))).mono (by linarith)

/-! ## Sides -/

/-- The number of a vertex of a side is less than 7. -/
def Tr.Ok (s : Tr) : Prop := s.c < 7 ∧ s.a < 7 ∧ s.b < 7

/-- The vertex with a number, or the last one if there is none. -/
def fin7 (i : ℕ) : Fin 7 := if h : i < 7 then ⟨i, h⟩ else 6

theorem fin7_val {i : ℕ} (h : i < 7) : (fin7 i : ℕ) = i := by simp [fin7, h]

section
variable (M : Mem) (w : Fin 3 → ℤ) (N : ℤ)

/-- The vector from the vertex `a` to `b`. -/
noncomputable def edg (a b : ℕ) (i : Fin 3) : Pol := ver M (fin7 b) i - ver M (fin7 a) i

/-- The normal vector of a side in the picture. -/
noncomputable def nrm (s : Tr) : Fin 3 → Pol := crs (fun i => C (w i)) (edg M s.a s.b)

/-- The orientation of a triangle. -/
noncomputable def ori (s : Tr) : Pol := dt (nrm M w s) (edg M s.a s.c)

variable {M w}

theorem bd_edg (hM : SmallM M) (a b : ℕ) (i : Fin 3) : Bd 1 (2 ^ 32) (edg M a b i) := ((bd_ver hM _ i).sub (bd_ver hM _ i)).mono (by norm_num)

theorem bd_nrm (hM : SmallM M) (hw : ∀ i, |w i| ≤ 2 ^ 14) (s : Tr) (i : Fin 3) : Bd 1 (2 ^ 47) (nrm M w s i) :=
  (Bd.crs (fun i => (Bd.const (w i)).mono (hw i)) (bd_edg hM s.a s.b) i).mono (by norm_num)

theorem bd_ori (hM : SmallM M) (hw : ∀ i, |w i| ≤ 2 ^ 14) (s : Tr) : Bd 2 (2 ^ 81) (ori M w s) :=
  ((Bd.dt (bd_nrm hM hw s) (bd_edg hM s.a s.c))).mono (by norm_num)

theorem z3_edg {a b : ℕ} (ha : a < 7) (hb : b < 7) : z3 ((vx (vertsL M) b).p.sub (vx (vertsL M) a).p) = fun i => num (edg M a b i) := by
  have h1 := (vx_verts M (fin7 a)).2
  have h2 := (vx_verts M (fin7 b)).2
  rw [fin7_val ha] at h1
  rw [fin7_val hb] at h2
  rw [z3_sub, h1, h2]
  funext i; simp [edg]

theorem z3_nrm {W : D3} (hW : z3 W = w) {s : Tr} (hs : s.Ok) :
    z3 (W.cross ((vx (vertsL M) s.b).p.sub (vx (vertsL M) s.a).p)) = fun i => num (nrm M w s i) := by
  rw [z3_cross, z3_edg hs.2.1 hs.2.2, hW, nrm, map_crs]
  simp only [num_C]

theorem leftsOK_spec {W : D3} (hW : z3 W = w) (hM : SmallM M) (hw : ∀ i, |w i| ≤ 2 ^ 14) {l o : ℕ} (hl : l ≤ 2 ^ 80) (ho : (o : ℤ) = num one) : ∀ {L : List Tr}, (∀ s ∈ L, s.Ok) →
    leftsOK W (vertsL M) (l.mul (o.mul o)) (marks 1) L = true → ∀ s ∈ L, ∀ t : Fin 3 → ℝ, (∀ i, |t i| ≤ 1) → (l : ℝ) ≤ val t (ori M w s)
  | [], _, _ => fun _ h => absurd h List.not_mem_nil
  | s :: L, hL, h => by
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp hL
    simp only [leftsOK, fD3_eq, fD_eq, Bool.and_eq_true] at h
    obtain ⟨⟨a1, a2⟩, a3⟩ := h
    refine List.forall_mem_cons.mpr ⟨fun t ht => ?_, leftsOK_spec hW hM hw hl ho h2 a3⟩
    have e2 : zz ((W.cross ((vx (vertsL M) s.b).p.sub (vx (vertsL M) s.a).p)).dot ((vx (vertsL M) s.c).p.sub (vx (vertsL M) s.a).p)) = num (ori M w s) := by
      rw [zz_dot, z3_nrm hW h1, z3_edg h1.2.1 h1.1, ori, map_dt]
    have b1 : Bd 2 (2 ^ 175 - 1) (ori M w s - C (l : ℤ) * (one * one)) := by
      refine ((bd_ori hM hw s).sub ((bd_one.mul bd_one).smul (l : ℤ))).mono ?_
      rw [abs_of_nonneg (Int.natCast_nonneg l)]
      have : (l : ℤ) ≤ 2 ^ 80 := by exact_mod_cast hl
      linarith [show (2 : ℤ) ^ 81 + 2 ^ 80 * (8 * 8) ≤ 2 ^ 175 - 1 by norm_num]
    have := num_nonneg (by norm_num) (by norm_num) b1 (V := _) ?_ (Nat.eq_of_beq_eq_true a2) ht
    · rw [map_sub, map_mul, map_mul, val_one, val_C] at this
      push_cast at this
      linarith
    · rw [map_sub, map_mul, map_mul, num_C, ← ho, ← e2, zz]
      have := Nat.le_of_ble_eq_true a1
      simp only [Nat.sub_eq, Nat.add_eq, Nat.mul_eq] at this ⊢
      push_cast [this]; ring

end

/-! ## The rows -/

/-- The displacement of the vertex `c`, for the unit vector `q`. -/
def mv (q : Fin 6) (c : ℕ) : Fin 3 → ℤ :=
  match c with
  | 1 => ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], 0, 0, 0] q
  | 2 => ![![-1, 0, 0], ![0, 0, -1], ![0, -1, 0], 0, 0, 0] q
  | 4 => ![0, 0, 0, ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] q
  | 5 => ![0, 0, 0, ![-1, 0, 0], ![0, 0, -1], ![0, -1, 0]] q
  | _ => 0

theorem mv_le (q : Fin 6) (i : Fin 3) : ∀ c, |mv q c i| ≤ 1
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => by revert q i; decide
  | _ + 7 => by simp [mv]

/-- The angular velocities of the map. -/
noncomputable def om (m : Fin 6 → Mo) (q : Fin 6) : Fin 3 → Pol := ![(m q).x.pol, (m q).y.pol, (m q).z.pol]
/-- The velocities of the map. -/
noncomputable def ta (m : Fin 6 → Mo) (q : Fin 6) : Fin 3 → Pol := ![(m q).u.pol, (m q).v.pol, (m q).w.pol]

/-- The part of a row that comes from the displacement. -/
noncomputable def disP (M : Mem) (w : Fin 3 → ℤ) (N : ℤ) (q : Fin 6) (s : Tr) : Pol := dt (fun i => C N * (one * one) * nrm M w s i) fun i => C (mv q s.c i)
/-- The factor of the angular velocity. -/
noncomputable def rotP (M : Mem) (w : Fin 3 → ℤ) (s : Tr) : Fin 3 → Pol := crs (ver M (fin7 s.c)) (nrm M w s)
/-- The factor of the velocity. -/
noncomputable def traP (M : Mem) (w : Fin 3 → ℤ) (s : Tr) (i : Fin 3) : Pol := C (2 ^ 27) * one * nrm M w s i

/-- `N` times the velocity of the corner of `s` to the inside of the side of `s`, times the length of the side. -/
noncomputable def rowP (M : Mem) (w : Fin 3 → ℤ) (N : ℤ) (m : Fin 6 → Mo) (q : Fin 6) (s : Tr) : Pol :=
  disP M w N q s + dt (om m q) (rotP M w s) + dt (ta m q) (traP M w s)

/-- The coefficients of an affine function are small. -/
def Af.Small (u : Af) : Prop := |zz u.c| + |zz u.x| + |zz u.y| + |zz u.z| ≤ 2 ^ 19

structure Mo.Small (m : Mo) : Prop where
  x : m.x.Small
  y : m.y.Small
  z : m.z.Small
  u : m.u.Small
  v : m.v.Small
  w : m.w.Small

theorem Af.Small.bd {u : Af} (h : u.Small) : Bd 1 (2 ^ 22) u.pol := (bd_aff h).mono (by norm_num)

section
variable {M : Mem} {w : Fin 3 → ℤ} {N : ℤ} {m : Fin 6 → Mo} (hM : SmallM M) (hw : ∀ i, |w i| ≤ 2 ^ 14) (hN : |N| ≤ 2 ^ 42) (hm : ∀ q, (m q).Small)
include hM hw hN hm

theorem bd_rowP (q : Fin 6) (s : Tr) : Bd 3 (2 ^ 106) (rowP M w N m q s) := by
  have hn := bd_nrm hM hw s
  have ho : ∀ i, Bd 1 (2 ^ 22) (om m q i) := fun i => by fin_cases i; exacts [(hm q).x.bd, (hm q).y.bd, (hm q).z.bd]
  have ht : ∀ i, Bd 1 (2 ^ 22) (ta m q i) := fun i => by fin_cases i; exacts [(hm q).u.bd, (hm q).v.bd, (hm q).w.bd]
  have hv : ∀ i, Bd 0 1 (C (mv q s.c i)) := fun i => (Bd.const _).mono (mv_le q i s.c)
  have h1 : Bd 3 (3 * (2 ^ 42 * (8 * 8) * 2 ^ 47 * 1)) (disP M w N q s) :=
    Bd.dt (n := 3) (n' := 0) (fun i => (((bd_one.mul bd_one).smul N).mul (hn i)).mono (by
      have := mul_le_mul_of_nonneg_right hN (show (0 : ℤ) ≤ 8 * 8 * 2 ^ 47 by norm_num)
      linarith)) hv
  have h2 := Bd.dt ho (Bd.crs (bd_ver hM (fin7 s.c)) hn)
  have h3 : Bd 3 (3 * (2 ^ 22 * (2 ^ 27 * 8 * 2 ^ 47))) (dt (ta m q) (traP M w s)) := Bd.dt (n := 1) (n' := 2) ht fun i =>
    ((bd_one.smul (2 ^ 27)).mul (hn i)).mono (by norm_num)
  exact ((h1.add h2).add h3).mono (by norm_num)
end

end NearSept.Within
