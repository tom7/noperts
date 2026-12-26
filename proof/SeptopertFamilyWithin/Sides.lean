module

public import MathlibSubset
public import MinimalityExtra.FamilyCubeMarginSound
public import SeptopertFamilyWithin.Values

/-!
# The solids of a box, and the sides of their shadows

`ver M c` are the coordinates of the vertex `c` as polynomials in the parameters, and `nrm w M a b` is the normal vector of the side from `a` to `b` in the picture
with the view `w`.  `pack f L` is the number with the polynomials `f t`, for the sides `t` in the list `L`, in the base `2 ^ 11264`.
-/

@[expose] public section

namespace NearSept.Within
open NearSept.Cube

/-! ## The vertices -/

/-- The three coordinates of a vertex. -/
def cor (M : Mem) (c : Fin 7) : Fin 3 → L4 := ![(M.x c).x, (M.x c).y, (M.x c).z]

noncomputable def ver (M : Mem) (c : Fin 7) (i : Fin 3) : Pol := aff (cor M c i).p (cor M c i).q (cor M c i).r (cor M c i).s

/-- The place of a vertex in the center of the box. -/
def cen (M : Mem) (c : Fin 7) (i : Fin 3) : ℤ := (cor M c i).p

theorem val_ver (M : Mem) (t : Fin 3 → ℝ) (c : Fin 7) (i : Fin 3) : val t (ver M c i) = M.pt t c i := by
  rw [ver, val_aff]; fin_cases i <;> rfl

/-- The list that `verts` computes. -/
def vertsL (M : Mem) : List Vx :=
  let c (u : L4) : Df := .ofInt u.p
  let p (u : L4) : Df := Af.pack bas ⟨.ofInt u.p, .ofInt u.q, .ofInt u.r, .ofInt u.s⟩
  (List.finRange 7).map fun v => ⟨⟨c (M.x v).x, c (M.x v).y, c (M.x v).z⟩, ⟨p (M.x v).x, p (M.x v).y, p (M.x v).z⟩⟩

/-- The solids of the box are not too large, and the box is small. -/
def SmallM (M : Mem) : Prop := small M.a M.b = true ∧ small M.c M.d = true ∧ small M.h M.h = true

theorem verts_spec {M : Mem} {k : List Vx → Bool} (h : verts bas M k = true) : SmallM M ∧ k (vertsL M) = true := by
  simp only [verts, fD_eq, Bool.and_eq_true] at h
  exact ⟨⟨h.1.1.1, h.1.1.2, h.1.2⟩, h.2⟩

theorem vx_verts (M : Mem) (c : Fin 7) : z3 (vx (vertsL M) c).c = cen M c ∧ z3 (vx (vertsL M) c).p = fun i => num (ver M c i) := by
  have e : vx (vertsL M) c = ⟨⟨.ofInt (M.x c).x.p, .ofInt (M.x c).y.p, .ofInt (M.x c).z.p⟩,
      ⟨Af.pack bas ⟨.ofInt (M.x c).x.p, .ofInt (M.x c).x.q, .ofInt (M.x c).x.r, .ofInt (M.x c).x.s⟩,
        Af.pack bas ⟨.ofInt (M.x c).y.p, .ofInt (M.x c).y.q, .ofInt (M.x c).y.r, .ofInt (M.x c).y.s⟩,
        Af.pack bas ⟨.ofInt (M.x c).z.p, .ofInt (M.x c).z.q, .ofInt (M.x c).z.r, .ofInt (M.x c).z.s⟩⟩⟩ := by
    fin_cases c <;> rfl
  rw [e]
  constructor
  · funext i; fin_cases i <;> simp [z3, zz_ofInt, cen, cor]
  · funext i; fin_cases i <;> simp [z3, zz_pack, Af.pol, zz_ofInt, ver, cor]

/-- The largest change of an affine function in the box. -/
def dev (u : L4) : ℤ := |u.q| + |u.r| + |u.s|

theorem small_spec {u v : L4} (h : small u v = true) : dev u ^ 2 + 2 * dev v ^ 2 ≤ 2300000 ^ 2 ∧
    (|u.p| + dev u) ^ 2 + 2 * (|v.p| + dev v) ^ 2 ≤ 140000000 ^ 2 := by
  simp only [small, fN_eq, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have h1 := Nat.le_of_ble_eq_true h1
  have h2 := Nat.le_of_ble_eq_true h2
  simp only [Nat.add_eq, Nat.mul_eq] at h1 h2
  have h1 : (_ : ℤ) ≤ _ := Int.ofNat_le.mpr h1
  have h2 : (_ : ℤ) ≤ _ := Int.ofNat_le.mpr h2
  push_cast at h1 h2
  simp only [dev]
  constructor <;> linarith

theorem small_cor {M : Mem} (h : SmallM M) (c : Fin 7) : ∑ i, dev (cor M c i) ^ 2 ≤ 2300000 ^ 2 ∧
    ∑ i, (|(cor M c i).p| + dev (cor M c i)) ^ 2 ≤ 140000000 ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := h
  have h1 := small_spec h1
  have h2 := small_spec h2
  have h3 := small_spec h3
  simp only [Fin.sum_univ_three]
  fin_cases c <;> simp [cor, Mem.x] <;> constructor <;> linarith

theorem ev_dev {t : Fin 3 → ℝ} (ht : ∀ i, |t i| ≤ 1) (u : L4) : |u.ev t - u.p| ≤ dev u := by
  have m : ∀ (n : ℤ) i, |(n : ℝ) * t i| ≤ |n| := fun n i => by
    rw [abs_mul, Int.cast_abs]; exact mul_le_of_le_one_right (abs_nonneg _) (ht i)
  rw [L4.ev, show (u.p + u.q * t 0 + u.r * t 1 + u.s * t 2 - u.p : ℝ) = u.q * t 0 + u.r * t 1 + u.s * t 2 by ring, dev]
  push_cast
  exact (abs_add_three _ _ _).trans (add_le_add (add_le_add (by exact_mod_cast m u.q 0) (by exact_mod_cast m u.r 1)) (by exact_mod_cast m u.s 2))

/-- A vector with the given coordinates. -/
noncomputable def vec (u : Fin 3 → ℝ) : ℝ³ := WithLp.toLp 2 u

/-- A vector of integers. -/
noncomputable def iv (u : Fin 3 → ℤ) : ℝ³ := vec fun i => u i

theorem norm_vec_le {u : Fin 3 → ℝ} {v : Fin 3 → ℤ} {B : ℕ} (h : ∀ i, |u i| ≤ v i) (hB : ∑ i, v i ^ 2 ≤ (B : ℤ) ^ 2) : ‖vec u‖ ≤ B := by
  refine le_of_sq_le_sq ?_ (Nat.cast_nonneg _)
  rw [EuclideanSpace.norm_sq_eq]
  have : ((∑ i, v i ^ 2 : ℤ) : ℝ) ≤ ((B : ℤ) ^ 2 : ℤ) := by exact_mod_cast hB
  push_cast at this
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) this
  exact pow_le_pow_left₀ (norm_nonneg _) (h i) 2

section
variable {M : Mem} (hM : SmallM M) {t : Fin 3 → ℝ} (ht : ∀ i, |t i| ≤ 1)
include hM

theorem bd_ver (c : Fin 7) (i : Fin 3) : Bd 1 (2 ^ 31) (ver M c i) := by
  have h := (small_cor hM c).2
  have h1 : (|(cor M c i).p| + dev (cor M c i)) ^ 2 ≤ 140000000 ^ 2 :=
    (Finset.single_le_sum (f := fun i => (|(cor M c i).p| + dev (cor M c i)) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans h
  have h2 := abs_le_of_sq_le_sq' h1 (by norm_num)
  refine (bd_aff (B := 140000000) ?_).mono (by norm_num)
  have := h2.2
  unfold dev at this
  linarith

include ht

theorem norm_pt (c : Fin 7) : ‖M.pt t c‖ ≤ 140000000 := by
  refine norm_vec_le (u := fun i => (cor M c i).ev t) (v := fun i => |(cor M c i).p| + dev (cor M c i)) (B := 140000000) (fun i => ?_) (small_cor hM c).2 |>.trans_eq' ?_
  · have h1 := ev_dev ht (cor M c i)
    have h2 := abs_sub_abs_le_abs_sub ((cor M c i).ev t) (cor M c i).p
    push_cast; linarith
  · congr 1; ext i; fin_cases i <;> rfl

theorem norm_pt_sub (c : Fin 7) : ‖M.pt t c - iv (cen M c)‖ ≤ 2300000 := by
  refine norm_vec_le (u := fun i => (cor M c i).ev t - (cor M c i).p) (v := fun i => dev (cor M c i)) (B := 2300000) (fun i => ev_dev ht _) (small_cor hM c).1 |>.trans_eq' ?_
  congr 1; ext i; fin_cases i <;> rfl
end

end NearSept.Within
