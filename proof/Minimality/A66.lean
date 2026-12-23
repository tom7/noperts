module

public import Minimality.A65

@[expose] public section

set_option autoImplicit false

/-!
# A66: the two `a = d = 1` strata of root v90 leaf b (SKELETON, drafter pass)

Frame as in `A65`: `A = x0 - x1`, `B = x2 - x1`, `C = x6 - x1`, `D = B - C = x2 - x6`, `M = x4 - x0`,
`N = x5 - x0`; coordinates `(p,q,r)`, `(a,b,c)`, `(d,e,f)` = `oblX0/oblX2/oblX6` of `x3, x4, x5`.
At `a = d = 1`: `M = b B + c C`, `N = e B + f C` (`A65.ad1_M/N`), `p = 1`, `n3 ⊥ B, C` (`A65.ad1_UV`).

* (1) `simTieAD1Res : A65.SimTieAD1Res` (Astra A65 2e, simultaneous tie): `b0 > 0` -> view `N - eps A`, rim
  `rim6 = 1-2-5-3-4-6`, base 12, corner 4 (`split_N` when `c > r`, `ep_N` when `c = r`); `f0 > 0` -> mirror view
  `M - eps A`, rim `rimM = 1-6-4-3-5-2`, base 16, corner 5 (`split_M` / `ep_M`); `b0 = f0 = 0` impossible (HoleRows).
* (2) `singleEq_closed` (Astra A66 sec. 1): `z4 = H < z5`: `b0 ≠ 0` -> tilt + six-rim (`close_six_tie4`);
  `b0 = 0` -> reflected edge `M` (`split_M` when `e > q`, `ep_M` when `e = q`).  Mirror `z5 = H < z4` likewise with `N`.
* `leafBRest''_of : LeafBRestP1 -> A65.LeafBRest''`.
-/

section EPEx

open scoped RealInnerProductSpace
open Finset

open Filter Minimality.H21
open scoped Topology

namespace Minimality.Split.EV

/-- `SplitRows` except on the edge `i0`. -/
def SplitRowsEx {k : ℕ} (X : ZMod k → ℝ³) (w : ℝ³) (a c : ZMod k) (σ : ℝ) (i0 : ZMod k) : Prop :=
  ∀ i j : ZMod k, i ≠ a → i ≠ i0 → (j = i ∨ j = i + 1) → j ≠ c →
    0 < σ * (⟪X j - X c, w⟫ * det3 (X (i + 1) - X i) (X (a + 1) - X a) w)

private theorem splitRowsEx_ev {k : ℕ} [NeZero k] {X : ZMod k → ℝ³} {u : ℝ³} {a c i0 : ZMod k} {σ : ℝ}
    (h : SplitRowsEx X u a c σ i0) (v : ℝ³) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), SplitRowsEx X (u + s • v) a c σ i0 := by
  refine eventually_all.2 fun i => eventually_all.2 fun j => ev_imp fun hi => ev_imp fun hi0 =>
    ev_imp fun hj => ev_imp fun hjc => ?_
  filter_upwards [ev_pos_quad (B := ⟪X j - X c, v⟫) (D := det3 (X (i + 1) - X i) (X (a + 1) - X a) v)
    (h i j hi hi0 hj hjc)] with s hs
  rw [inner_add_right, real_inner_smul_right, det3_add_smul]
  exact hs

private theorem splitRowsEx_rev {k : ℕ} {X : ZMod k → ℝ³} {w : ℝ³} {a c i0 : ZMod k} {σ : ℝ}
    (h : SplitRowsEx X w a c σ i0) :
    SplitRowsEx (fun i => X (-i)) w (-a - 1) (-c) σ (-i0 - 1) := by
  intro i j hi hi0 hj hjc
  have hi' : -i - 1 ≠ a := fun e => hi (by rw [← e]; ring)
  have hi0' : -i - 1 ≠ i0 := fun e => hi0 (by linear_combination -e)
  have hj' : -j = -i - 1 ∨ -j = -i - 1 + 1 := by
    rcases hj with rfl | rfl
    · right; ring
    · left; ring
  have hjc' : -j ≠ c := fun e => hjc (by rw [← e]; ring)
  have := h (-i - 1) (-j) hi' hi0' hj' hjc'
  simp only
  rw [show -(i + 1) = -i - 1 by ring, show -(-a - 1 + 1) = a by ring, show -(-a - 1) = a + 1 by ring,
    show -(-c) = c by ring]
  rw [show -i - 1 + 1 = -i by ring] at this
  rw [show X (-i - 1) - X (-i) = -(X (-i) - X (-i - 1)) by abel,
    show X a - X (a + 1) = -(X (a + 1) - X a) by abel, det3_neg_neg]
  exact this

/-- The spin is the same at both ends of an edge parallel to the base edge. -/
theorem spin_par {k : ℕ} (X : ZMod k → ℝ³) (w : ℝ³) (a i : ZMod k) (κ : ℝ)
    (hκ : X (i + 1) - X i = κ • (X (a + 1) - X a)) (hD : ⟪X (a + 1) - X a, w⟫ ≠ 0) :
    edgePlaneSpin X w a i (i + 1) = edgePlaneSpin X w a i i := by
  have hY : X (i + 1) - X a = (X i - X a) + κ • (X (a + 1) - X a) := by
    rw [← hκ]; abel
  unfold edgePlaneSpin
  rw [hκ, hY]
  generalize X (a + 1) - X a = d at hD ⊢
  generalize X i - X a = Y
  have h1 : ⟪Y + κ • d, w⟫ / ⟪d, w⟫ = ⟪Y, w⟫ / ⟪d, w⟫ + κ := by
    rw [inner_add_left, real_inner_smul_left]; field_simp
  rw [h1]
  simp only [det3, inner3, PiLp.add_apply, PiLp.smul_apply, cross_0, cross_1, cross_2,
    smul_eq_mul]
  ring

theorem epRows_of_splitRowsEx {k : ℕ} [NeZero k] (hk : 3 ≤ k) (X : ZMod k → ℝ³) (w : ℝ³)
    (a c : ZMod k) (σ : ℝ)
    (hca : c ≠ a) (hca1 : c ≠ a + 1) (i0 : ZMod k) (hadj : i0 + 1 = c ∨ i0 = c)
    (κ : ℝ) (hpar : X (i0 + 1) - X i0 = κ • (X (a + 1) - X a))
    (hS : SplitRowsEx X w a c σ i0)
    (hD : ⟪X (a + 1) - X a, w⟫ ≠ 0)
    (hnd : ⟪levelPoint X w a c - X c, X (a + 1) - X a⟫ ≠ 0)
    (hcv : det3 (X (c + 1) - X c) (X (c - 1) - X c) w ≠ 0) :
    ∃ s α μ : ℝ, EPRows X w a s α μ := by
  let _ := hca
  have hcm1_ne_c : c - 1 ≠ c := by
    intro h
    have h1 : (1 : ZMod k) = 0 := by
      have : c - (c - 1) = 0 := by rw [h, sub_self]
      simpa using this
    have hf : Fact (1 < k) := ⟨by omega⟩
    exact one_ne_zero h1
  have hcm1a : c - 1 ≠ a := fun h => hca1 (by linear_combination h)
  have hw0 : w ≠ 0 := by
    intro hw
    apply hcv
    simp [hw, det3]
  have hww : ⟪w, w⟫ ≠ 0 := ne_of_gt (real_inner_self_pos.2 hw0)
  set d := X (a + 1) - X a
  set D := ⟪d, w⟫
  set sc := ⟪X c - X a, w⟫ / D
  set q := levelPoint X w a c
  set h := q - X c
  set A := X (c + 1) - X c
  set B := X (c - 1) - X c
  have hD' : D ≠ 0 := hD
  have hhw : ⟪h, w⟫ = 0 := by
    dsimp [h, q, levelPoint]
    rw [inner_sub_left, inner_add_left, real_inner_smul_left]
    change ⟪X a, w⟫ + (⟪X c - X a, w⟫ / D) * D - ⟪X c, w⟫ = 0
    rw [div_mul_cancel₀ _ hD']
    simp only [inner3, PiLp.sub_apply]; ring
  have hspin_eq : ∀ E : ℝ³,
      det3 E (cross w (X c - X a)) w + (⟪X c - X a, w⟫ / D) * det3 E (cross d w) w =
        -⟪w, w⟫ * ⟪E, h⟫ := by
    intro E
    have e1 : det3 E (cross w (X c - X a)) w = ⟪w, w⟫ * ⟪X c - X a, E⟫ - ⟪X c - X a, w⟫ * ⟪E, w⟫ := by
      simp only [det3, inner3, cross_0, cross_1, cross_2]; ring
    have e2 : det3 E (cross d w) w = D * ⟪E, w⟫ - ⟪w, w⟫ * ⟪E, d⟫ := by
      dsimp [D]
      simp only [det3, inner3, cross_0, cross_1, cross_2]; ring
    rw [e1, e2]
    have hmul : (⟪X c - X a, w⟫ / D) * (D * ⟪E, w⟫ - ⟪w, w⟫ * ⟪E, d⟫) =
        ⟪X c - X a, w⟫ * ⟪E, w⟫ - ⟪w, w⟫ * ((⟪X c - X a, w⟫ / D) * ⟪E, d⟫) := by
      rw [mul_sub, ← mul_assoc, div_mul_cancel₀ _ hD']
      ring
    rw [hmul]
    have hEh : ⟪E, h⟫ = -⟪X c - X a, E⟫ + (⟪X c - X a, w⟫ / D) * ⟪E, d⟫ := by
      change ⟪E, X a + (⟪X c - X a, w⟫ / D) • d - X c⟫ = _
      simp only [inner_sub_left, inner_sub_right, inner_add_right, real_inner_smul_right]
      rw [real_inner_comm E (X a), real_inner_comm E (X c)]
      ring
    rw [hEh]
    ring
  set A_prev := det3 (X (c - 1 + 1) - X (c - 1)) d w
  set A_curr := det3 (X (c + 1) - X c) d w
  set S_prev := edgePlaneSpin X w a (c - 1) c
  set S_curr := edgePlaneSpin X w a c c
  have hc_prev : c - 1 + 1 = c := by ring
  have hA_prev_eq : A_prev = -det3 B d w := by
    dsimp [A_prev, B]
    rw [hc_prev]
    simp only [det3, PiLp.sub_apply]; ring
  have hA_curr_eq : A_curr = det3 A d w := rfl
  have hS_prev_eq : S_prev = ⟪w, w⟫ * ⟪B, h⟫ := by
    dsimp [S_prev, edgePlaneSpin]
    rw [hc_prev]
    have hE : det3 (X c - X (c - 1)) (cross w (X c - X a)) w +
        (⟪X c - X a, w⟫ / D) * det3 (X c - X (c - 1)) (cross d w) w =
        -⟪w, w⟫ * ⟪X c - X (c - 1), h⟫ := hspin_eq (X c - X (c - 1))
    dsimp [d, D] at hE
    rw [hE]
    simp only [B, inner3, PiLp.sub_apply]; ring
  have hS_curr_eq : S_curr = -⟪w, w⟫ * ⟪A, h⟫ := by
    dsimp [S_curr, edgePlaneSpin]
    have hE := hspin_eq A
    dsimp [A, d, D] at hE
    rw [hE]
  set Δ := A_prev * S_curr - A_curr * S_prev
  have hΔ_eq : Δ = -⟪w, w⟫ * det3 A B w * ⟪h, d⟫ := by
    have hid : det3 B d w * ⟪A, h⟫ - det3 A d w * ⟪B, h⟫ =
        det3 A B d * ⟪h, w⟫ - det3 A B w * ⟪h, d⟫ := by
      simp only [det3, inner3]; ring
    dsimp [Δ]
    rw [hA_prev_eq, hA_curr_eq, hS_prev_eq, hS_curr_eq]
    have : (-det3 B d w) * (-⟪w, w⟫ * ⟪A, h⟫) - det3 A d w * (⟪w, w⟫ * ⟪B, h⟫) =
        ⟪w, w⟫ * (det3 B d w * ⟪A, h⟫ - det3 A d w * ⟪B, h⟫) := by ring
    rw [this, hid, hhw, mul_zero, zero_sub]
    ring
  have hΔ_ne : Δ ≠ 0 := by
    rw [hΔ_eq]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hww) hcv) hnd
  set ρc := (S_curr - S_prev) / Δ
  set s := (A_prev - A_curr) / Δ
  have hrow_prev : A_prev * ρc + S_prev * s = 1 := by
    dsimp [ρc, s]
    field_simp [hΔ_ne]
    dsimp [Δ]; ring
  have hrow_curr : A_curr * ρc + S_curr * s = 1 := by
    dsimp [ρc, s]
    field_simp [hΔ_ne]
    dsimp [Δ]; ring
  have hD0 : det3 (X (i0 + 1) - X i0) d w = 0 := by
    rw [hpar]
    simp only [det3, PiLp.smul_apply, smul_eq_mul]
    ring
  have hsp : edgePlaneSpin X w a i0 (i0 + 1) = edgePlaneSpin X w a i0 i0 := spin_par X w a i0 κ hpar hD
  have hSc : ∀ j, (j = i0 ∨ j = i0 + 1) → edgePlaneSpin X w a i0 j = edgePlaneSpin X w a i0 c := by
    intro j hj
    rcases hj with rfl | rfl <;> rcases hadj with h | h
    · rw [← h]; exact hsp.symm
    · rw [← h]
    · rw [← h]
    · rw [← h]; exact hsp
  have hkey : s * edgePlaneSpin X w a i0 c = 1 := by
    rcases hadj with h | h
    · have hi : i0 = c - 1 := by linear_combination h
      have hA0 : A_prev = 0 := by
        have := hD0; rw [hi] at this; exact this
      have := hrow_prev
      rw [hA0, zero_mul, zero_add] at this
      rw [hi]; linarith
    · have hA0 : A_curr = 0 := by
        have := hD0; rw [h] at this; exact this
      have := hrow_curr
      rw [hA0, zero_mul, zero_add] at this
      rw [h]; linarith
  let J : ZMod k × Bool → ZMod k := fun t => if t.2 then t.1 + 1 else t.1
  let p : ZMod k × Bool → ℝ := fun t =>
    if t.1 = a then 1 else if J t = c then 0 else
      σ * (⟪X (J t) - X c, w⟫ * det3 (X (t.1 + 1) - X t.1) d w)
  let q_coeff : ZMod k × Bool → ℝ := fun t =>
    if t.1 = a then 1 else ρc * det3 (X (t.1 + 1) - X t.1) d w + s * edgePlaneSpin X w a t.1 (J t)
  obtain ⟨L, hL⟩ := exists_large p q_coeff (by
    rintro ⟨i, b⟩
    by_cases hi : i = a
    · left; simp [p, hi]
    · by_cases hJc : J (i, b) = c
      · right
        refine ⟨by simp [p, hi, hJc], ?_⟩
        dsimp [q_coeff]
        simp only [hi, hJc, ite_false]
        cases b
        · simp only [J, Bool.false_eq_true, ↓reduceIte] at hJc
          rw [hJc]
          rw [show ρc * det3 (X (c + 1) - X c) d w + s * edgePlaneSpin X w a c c =
              A_curr * ρc + S_curr * s by dsimp [A_curr, S_curr]; ring, hrow_curr]
          norm_num
        · simp only [J, ↓reduceIte] at hJc
          have hic : i = c - 1 := by linear_combination hJc
          rw [hic]
          rw [show ρc * det3 (X (c - 1 + 1) - X (c - 1)) d w + s * edgePlaneSpin X w a (c - 1) c =
              A_prev * ρc + S_prev * s by dsimp [A_prev, S_prev]; ring, hrow_prev]
          norm_num
      · have hj : J (i, b) = i ∨ J (i, b) = i + 1 := by cases b <;> simp [J]
        by_cases hii : i = i0
        · right
          subst hii
          refine ⟨?_, ?_⟩
          · simp only [p, hi, hJc, ite_false, hD0, mul_zero]
          · simp only [q_coeff, hi, ite_false, hD0, mul_zero, zero_add]
            rw [hSc _ hj, hkey]; norm_num
        · left
          dsimp [p]
          simp only [hi, hJc, ite_false]
          exact hS i (J (i, b)) hi hii hj hJc)
  refine ⟨s, ρc - L * σ * ⟪X c - X a, w⟫, L * σ, ?_⟩
  intro i j hia hj
  let b : Bool := decide (j = i + 1)
  have hJb : J (i, b) = j := by
    dsimp [J, b]
    rcases hj with rfl | rfl
    · by_cases h1 : j = j + 1
      · change (if decide (j = j + 1) then j + 1 else j) = j
        rw [decide_eq_true h1]; exact h1.symm
      · change (if decide (j = j + 1) then j + 1 else j) = j
        rw [decide_eq_false h1]; rfl
    · change (if decide (i + 1 = i + 1) then i + 1 else i) = i + 1
      rw [decide_eq_true rfl]; rfl
  have hrow := hL (i, b)
  dsimp [p, q_coeff] at hrow
  simp only [hia, hJb, ite_false] at hrow
  have hinner : ⟪X j - X a, w⟫ - ⟪X c - X a, w⟫ = ⟪X j - X c, w⟫ := by
    simp only [inner3, PiLp.sub_apply]; ring
  have hlin : (ρc - L * σ * ⟪X c - X a, w⟫ + L * σ * ⟪X j - X a, w⟫) *
      det3 (X (i + 1) - X i) d w + s * edgePlaneSpin X w a i j =
      L * (σ * (⟪X j - X c, w⟫ * det3 (X (i + 1) - X i) d w)) +
        (ρc * det3 (X (i + 1) - X i) d w + s * edgePlaneSpin X w a i j) := by
    linear_combination L * σ * det3 (X (i + 1) - X i) d w * hinner
  rw [hlin]
  by_cases hjc : j = c
  · simp only [hjc, ite_true, mul_zero, zero_add] at hrow
    rw [hjc, sub_self, inner_zero_left, zero_mul, mul_zero, mul_zero, zero_add]
    exact hrow
  · simp only [hjc, ite_false] at hrow
    exact hrow

open Filter Minimality.H21

/-- Core of `split_core`, exposing the Edge-Plane data of the perturbed view. -/
theorem split_core_ep_ex {n k : ℕ} [NeZero k] (hk : 3 ≤ k) (x : Fin n → ℝ³) (hx : Function.Injective x)
    (hseg : NoBetween x) (lab : ZMod k → Fin n) (hinj : Function.Injective lab) (w₀ : ℝ³)
    (hrim : StrictRimN x w₀ lab) (a c : ZMod k) (σ : ℝ) (hca : c ≠ a) (hca1 : c ≠ a + 1)
    (i0 : ZMod k) (hadj : i0 + 1 = c ∨ i0 = c) (κp : ℝ)
    (hpar : x (lab (i0 + 1)) - x (lab i0) = κp • (x (lab (a + 1)) - x (lab a)))
    (hrows : SplitRowsEx (fun i => x (lab i)) w₀ a c σ i0) :
    Gen.EdgePlaneAny x := by
  classical
  -- the candidate normals: `hD`, `hnd`, and the fan diagonals from `lab 0`
  let d : ℝ³ := x (lab (a + 1)) - x (lab a)
  let κ : ℝ := ⟪x (lab c) - x (lab a), d⟫ / ⟪d, d⟫
  let e : ℝ³ := x (lab c) - x (lab a) - κ • d
  let cands : Finset ℝ³ := insert d (insert e ((univ : Finset (Fin n × ZMod k)).image
    fun p => cross (x (lab p.2) - x (lab 0)) (x p.1 - x (lab 0))))
  let T := cands.filter (· ≠ 0)
  obtain ⟨v, -, hv⟩ := Minimality.exists_avoid_kernels (ι := T) (fun y => innerₗ ℝ³ (y : ℝ³))
    (fun y hy => by
      have h1 := LinearMap.congr_fun hy (y : ℝ³)
      simp only [innerₗ_apply_apply, LinearMap.zero_apply, inner_self_eq_zero] at h1
      exact (mem_filter.1 y.2).2 h1) isOpen_univ Set.univ_nonempty
  have hK : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ y : T, ⟪(y : ℝ³), w₀⟫ + s * ⟪(y : ℝ³), v⟫ ≠ 0 :=
    eventually_all.2 fun y => Minimality.eventually_affine_ne fun _ => by simpa using hv y
  obtain ⟨s, hR, hS, hN⟩ := ((strictRim_ev hrim v).and ((splitRowsEx_ev hrows v).and hK)).exists
  set w := w₀ + s • v with hw
  have hav : ∀ y ∈ cands, y ≠ 0 → ⟪y, w⟫ ≠ 0 := by
    intro y hy hy0
    have := hN ⟨y, mem_filter.2 ⟨hy, hy0⟩⟩
    rwa [hw, inner_add_right, real_inner_smul_right]
  have h10 : (1 : ZMod k) ≠ 0 := by
    intro h
    have h' : ((1 : ℕ) : ZMod k) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'; omega
  have hd0 : d ≠ 0 := sub_ne_zero.2 fun h => h10 (by
    have := hinj (hx h); linear_combination this)
  have hD : ⟪d, w⟫ ≠ 0 := hav d (mem_insert_self _ _) hd0
  -- `e ≠ 0`: the corner `c` is off the line of the edge `a`
  have hcrim := hR (lab c) a (fun h => hca (hinj h)) (fun h => hca1 (hinj h))
  have he0 : e ≠ 0 := by
    intro h0
    have : x (lab c) - x (lab a) = κ • d := by
      rw [← sub_eq_zero]; exact h0
    rw [this, det3_smul2, det3_self, mul_zero] at hcrim
    exact lt_irrefl _ hcrim
  have hew : ⟪e, w⟫ ≠ 0 := hav e (mem_insert_of_mem (mem_insert_self _ _)) he0
  have hnd : ⟪levelPoint (fun i => x (lab i)) w a c - x (lab c), x (lab (a + 1)) - x (lab a)⟫ ≠ 0 := by
    have hdd : 0 < ⟪d, d⟫ := real_inner_self_pos.2 hd0
    have e1 : levelPoint (fun i => x (lab i)) w a c - x (lab c) =
        (⟪x (lab c) - x (lab a), w⟫ / ⟪d, w⟫) • d - (x (lab c) - x (lab a)) := by
      simp only [levelPoint, d]; abel
    rw [e1]
    change ⟪_ - _, d⟫ ≠ 0
    rw [inner_sub_left, real_inner_smul_left]
    have hew' : ⟪x (lab c) - x (lab a), w⟫ - κ * ⟪d, w⟫ ≠ 0 := by
      have : ⟪e, w⟫ = ⟪x (lab c) - x (lab a), w⟫ - κ * ⟪d, w⟫ := by
        simp only [e]; rw [inner_sub_left, real_inner_smul_left]
      rwa [this] at hew
    have hC : ⟪x (lab c) - x (lab a), d⟫ = κ * ⟪d, d⟫ := by
      simp only [κ]; field_simp
    rw [hC]
    intro h
    apply hew'
    have h2 : (⟪x (lab c) - x (lab a), w⟫ / ⟪d, w⟫ - κ) * ⟪d, d⟫ = 0 := by rw [sub_mul]; exact h
    have h3 := (mul_eq_zero.1 h2).resolve_right hdd.ne'
    rw [sub_eq_zero, div_eq_iff hD] at h3
    linarith
  have hhid : HiddenInTriangles x w lab := by
    refine hidden_of_rim hk x hx hseg w lab hinj hR fun m hm j hj hcr => ?_
    rw [det3_eq_inner_cross]
    exact hav _ (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ (mem_univ (m, j))))) hcr
  have hw0 : w ≠ 0 := by
    intro h0
    rw [h0] at hcrim
    simp [det3] at hcrim
  have hcv : det3 (x (lab (c + 1)) - x (lab c)) (x (lab (c - 1)) - x (lab c)) w ≠ 0 := by
    have h1 : c - 1 ≠ c := by
      intro h
      have h1 : (1 : ZMod k) = 0 := by
        have : c - (c - 1) = 0 := by rw [h, sub_self]
        simpa using this
      exact h10 h1
    have h2 : c - 1 ≠ c + 1 := by
      intro h
      have h2 : (2 : ZMod k) = 0 := by linear_combination -h
      have h2' : ((2 : ℕ) : ZMod k) = 0 := by exact_mod_cast h2
      rw [ZMod.natCast_eq_zero_iff] at h2'
      have := Nat.le_of_dvd (by norm_num) h2'; omega
    exact (hR (lab (c - 1)) c (fun h => h1 (hinj h)) (fun h => h2 (hinj h))).ne'
  obtain ⟨s, α, μ, hrow⟩ := epRows_of_splitRowsEx hk (fun i => x (lab i)) w a c σ hca hca1 i0 hadj κp hpar hS hD hnd hcv
  exact ⟨k, inferInstance, lab, w, a, s, α, μ, hk, hinj, hR, hhid, hD, hrow⟩

variable {n m : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³}

open Minimality.FaceChord Minimality.LexCell

private theorem det3_add_smul_smul'' (u v b d1 d2 : ℝ³) (ε : ℝ) :
    Minimality.det3 u v (b + ε • d1 + ε ^ 2 • d2) =
      Minimality.det3 u v b + ε * Minimality.det3 u v d1 + ε ^ 2 * Minimality.det3 u v d2 := by
  simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Lex-view Edge-Plane leaf: like `Gen.splitAny_of_lex3`, but one rim edge `i0`, parallel to the base edge
and adjacent to the corner `cc`, is exempt from the split rows. -/
theorem epAny_of_lex3Ex {m n : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³}
    (F : S0xFac m S x) (hx : Function.Injective x)
    (hsep : ∀ i j : Fin n, j ≠ i → ∃ t : Fin m, i ∈ S t ∧ j ∉ S t)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (c : ZMod k → Fin n) (hc : Function.Injective c)
    (pat : Fin m → Bool) (hcyc : S0xCycOK S c pat)
    (b d1 d2 : ℝ³)
    (hfac : ∀ t : Fin m,
      LexPos3 (if pat t then ⟪F.N t, b⟫ else -⟪F.N t, b⟫)
              (if pat t then ⟪F.N t, d1⟫ else -⟪F.N t, d1⟫)
              (if pat t then ⟪F.N t, d2⟫ else -⟪F.N t, d2⟫))
    (a cc : ZMod k) (hca : cc ≠ a) (hca1 : cc ≠ a + 1) (σ : ℝ)
    (i0 : ZMod k) (hadj : i0 + 1 = cc ∨ i0 = cc) (κp : ℝ)
    (hpar : x (c (i0 + 1)) - x (c i0) = κp • (x (c (a + 1)) - x (c a)))
    (hrows : ∀ i : ZMod k, i ≠ a → i ≠ i0 → ∀ j : ZMod k, (j = i ∨ j = i + 1) → j ≠ cc →
      ∃ s : ℝ,
        LexPos3 (s * ⟪x (c j) - x (c cc), b⟫) (s * ⟪x (c j) - x (c cc), d1⟫)
                (s * ⟪x (c j) - x (c cc), d2⟫) ∧
        LexPos3 (σ * s * Minimality.det3 (x (c (i + 1)) - x (c i)) (x (c (a + 1)) - x (c a)) b)
                (σ * s * Minimality.det3 (x (c (i + 1)) - x (c i)) (x (c (a + 1)) - x (c a)) d1)
                (σ * s * Minimality.det3 (x (c (i + 1)) - x (c i)) (x (c (a + 1)) - x (c a)) d2)) :
    Gen.EdgePlaneAny x := by
  have hev_fac : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ t : Fin m, 0 < (if pat t then ⟪F.N t, b + ε • d1 + ε ^ 2 • d2⟫ else
        -⟪F.N t, b + ε • d1 + ε ^ 2 • d2⟫) := by
    rw [eventually_all]
    intro t
    filter_upwards [ev_lexPos3 (hfac t)] with ε hε
    by_cases ht : pat t <;> simp only [ht, ↓reduceIte, Bool.false_eq_true] at hε ⊢ <;>
      simp only [inner_add_right, inner_smul_right] <;> linarith
  have hev_rows : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ i j : ZMod k, i ≠ a → i ≠ i0 → (j = i ∨ j = i + 1) → j ≠ cc →
        0 < σ * (⟪x (c j) - x (c cc), b + ε • d1 + ε ^ 2 • d2⟫ *
          Minimality.det3 (x (c (i + 1)) - x (c i)) (x (c (a + 1)) - x (c a))
            (b + ε • d1 + ε ^ 2 • d2)) := by
    rw [eventually_all]; intro i
    rw [eventually_all]; intro j
    by_cases hia : i ≠ a
    · by_cases hii : i ≠ i0
      · by_cases hj : j = i ∨ j = i + 1
        · by_cases hjc : j ≠ cc
          · obtain ⟨s, hlex, hdet⟩ := hrows i hia hii j hj hjc
            have hs_ne : s ≠ 0 := by
              rintro rfl
              simp only [zero_mul] at hlex
              rcases hlex with h | ⟨_, h | ⟨_, h⟩⟩ <;> linarith
            have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
                0 < s * ⟪x (c j) - x (c cc), b + ε • d1 + ε ^ 2 • d2⟫ := by
              filter_upwards [ev_lexPos3 hlex] with ε hε
              simp only [inner_add_right, inner_smul_right]
              linarith
            have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
                0 < σ * s * Minimality.det3 (x (c (i + 1)) - x (c i)) (x (c (a + 1)) - x (c a))
                  (b + ε • d1 + ε ^ 2 • d2) := by
              have hdet' : ∀ ε : ℝ,
                  σ * s * Minimality.det3 (x (c (i + 1)) - x (c i)) (x (c (a + 1)) - x (c a))
                    (b + ε • d1 + ε ^ 2 • d2) =
                  (σ * s * Minimality.det3 (x (c (i + 1)) - x (c i)) (x (c (a + 1)) - x (c a)) b) +
                  ε * (σ * s * Minimality.det3 (x (c (i + 1)) - x (c i)) (x (c (a + 1)) - x (c a)) d1) +
                  ε ^ 2 * (σ * s * Minimality.det3 (x (c (i + 1)) - x (c i)) (x (c (a + 1)) - x (c a)) d2) := by
                intro ε; rw [det3_add_smul_smul'']; ring
              filter_upwards [ev_lexPos3 hdet] with ε hε
              rw [hdet']; exact hε
            filter_upwards [h1, h2] with ε hε1 hε2 _ _ _ _
            have hprod : 0 < (s * ⟪x (c j) - x (c cc), b + ε • d1 + ε ^ 2 • d2⟫) *
                (σ * s * Minimality.det3 (x (c (i + 1)) - x (c i)) (x (c (a + 1)) - x (c a))
                  (b + ε • d1 + ε ^ 2 • d2)) := mul_pos hε1 hε2
            have hs2 : 0 < s * s := mul_self_pos.mpr hs_ne
            nlinarith
          · exact Eventually.of_forall fun _ _ _ _ h => absurd h hjc
        · exact Eventually.of_forall fun _ _ _ h => absurd h hj
      · exact Eventually.of_forall fun _ _ h => absurd h hii
    · exact Eventually.of_forall fun _ h => absurd h hia
  obtain ⟨ε, hfac_ε, hrows_ε⟩ := (hev_fac.and hev_rows).exists
  have hdet_eq : ∀ u v w : ℝ³, Minimality.Split.det3 u v w = Minimality.det3 u v w := by
    intro u v w
    simp [Minimality.Split.det3, Minimality.det3_expand]
  have hF : StrictFac F pat (b + ε • d1 + ε ^ 2 • d2) := by
    intro t
    have ht := hfac_ε t
    constructor
    · intro hpt; simp only [hpt, ↓reduceIte] at ht; exact ht
    · intro hpt; simp only [hpt, Bool.false_eq_true, ↓reduceIte] at ht; linarith
  have hS : SplitRowsEx (fun i => x (c i)) (b + ε • d1 + ε ^ 2 • d2) a cc σ i0 := by
    intro i j hia hii hj hjc
    simpa only [hdet_eq] using hrows_ε i j hia hii hj hjc
  have hseg := noBetween_of_fac F hsep
  rcases rim_of_fac F hx hc hk hcyc hF with h | h
  · exact split_core_ep_ex hk x hx hseg c hc _ h a cc σ hca hca1 i0 hadj κp hpar hS
  · have hc' : Function.Injective fun i : ZMod k => c (-i) := fun i j h => neg_injective (hc h)
    have g1 : -cc ≠ -a - 1 := fun e => hca1 (by linear_combination -e)
    have g2 : -cc ≠ -a - 1 + 1 := fun e => hca (by linear_combination -e)
    have g3 : -i0 - 1 + 1 = -cc ∨ -i0 - 1 = -cc := by
      rcases hadj with h' | h'
      · right; rw [← h']; ring
      · left; rw [← h']; ring
    have g4 : (fun i : ZMod k => x (c (-i))) (-i0 - 1 + 1) - (fun i : ZMod k => x (c (-i))) (-i0 - 1) =
        κp • ((fun i : ZMod k => x (c (-i))) (-a - 1 + 1) - (fun i : ZMod k => x (c (-i))) (-a - 1)) := by
      have e1 : -(-i0 - 1 + 1) = i0 := by ring
      have e2 : -(-i0 - 1) = i0 + 1 := by ring
      have e3 : -(-a - 1 + 1) = a := by ring
      have e4 : -(-a - 1) = a + 1 := by ring
      simp only [e1, e2, e3, e4]
      have : x (c i0) - x (c (i0 + 1)) = -(x (c (i0 + 1)) - x (c i0)) := by abel
      rw [this, hpar]
      module
    have hS' : SplitRowsEx (fun i : ZMod k => x (c (-i))) (b + ε • d1 + ε ^ 2 • d2) (-a - 1) (-cc) σ
        (-i0 - 1) := by
      have := splitRowsEx_rev hS
      simpa only using this
    refine split_core_ep_ex hk x hx hseg (fun i : ZMod k => c (-i)) hc' _ h (-a - 1) (-cc) σ ?_ ?_
      (-i0 - 1) ?_ κp ?_ ?_
    · exact g1
    · exact g2
    · exact g3
    · exact g4
    · exact hS'

end Minimality.Split.EV

end EPEx

namespace Minimality.A66

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen
open Minimality.A65

variable {x : Fin 7 → ℝ³}

/-! ## Rims and row tables (decidable) -/

/-- The mirror six-rim `1-6-4-3-5-2` (base 16, corner 5). -/
def rimM : ZMod 6 → Fin 7 := ![1, 6, 4, 3, 5, 2]
/-- Up facets `5, 6, 7, 8` (at `N - eps A` and at `M - eps A`). -/
def patU : Fin 9 → Bool := fun t => decide (t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8)

private theorem rimM_inj : Function.Injective rimM := by decide
theorem rim6_patU : S0xCycOK s0x_S24 rim6 patU := by unfold S0xCycOK; decide
private theorem rimM_patU : S0xCycOK s0x_S24 rimM patU := by unfold S0xCycOK; decide

/-- Split rows for base `a = 0`, corner `cc = 4` on a six-rim. -/
theorem rows6 : ∀ i j : ZMod 6, i ≠ 0 → (j = i ∨ j = i + 1) → j ≠ 4 →
    (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 3) ∨
      (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 5) ∨ (i = 5 ∧ j = 0) := by decide

/-- Split rows for base `a = 0`, corner `cc = 4` on a six-rim, without the edge `3`. -/
theorem rows6' : ∀ i j : ZMod 6, i ≠ 0 → i ≠ 3 → (j = i ∨ j = i + 1) → j ≠ 4 →
    (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨
      (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 5) ∨ (i = 5 ∧ j = 0) := by decide

/-! ## Shared helpers -/

/-- Coordinates in the frame `A, B, C` at `x1`. -/
theorem coord_eq (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    x v - x 1 = oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) + oblX6 x v • (x 6 - x 1) := by
  have h := hrep' F v
  unfold capView at h
  exact h

/-- `det3` of three vectors given in coordinates. -/
theorem det3_cc {A B C E U W : ℝ³} {a1 b1 c1 a2 b2 c2 a3 b3 c3 : ℝ}
    (hE : E = a1 • A + b1 • B + c1 • C) (hU : U = a2 • A + b2 • B + c2 • C)
    (hW : W = a3 • A + b3 • B + c3 • C) :
    det3 E U W = (a1 * (b2 * c3 - b3 * c2) - b1 * (a2 * c3 - a3 * c2) + c1 * (a2 * b3 - a3 * b2)) *
      det3 A B C := by
  subst hE hU hW
  simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- `a = d = 1`: `p = 1`. -/
private theorem ad1_p (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (ha : oblX0 x 4 = 1) (hd : oblX0 x 5 = 1) : oblX0 x 3 = 1 := by
  obtain ⟨Q0, -, -⟩ := A61.quad_obl F hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1
  rw [ha, hd] at Q0; linarith

/-- The quad relation in oblique coordinates. -/
private theorem ad1_quad (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t) :
    oblX2 x 3 = s * oblX2 x 4 + t * oblX2 x 5 ∧ oblX6 x 3 = s * oblX6 x 4 + t * oblX6 x 5 := by
  obtain ⟨-, Q1, Q2⟩ := A61.quad_obl F hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1
  exact ⟨Q1, Q2⟩

/-- `a = d = 1`: `A = A' + u B + v C` with `A' ⊥ B, C` (copy of the construction in `A65.simTie_ad1`;
Astra's `u0 = -u`, `v0 = -v`). -/
private theorem ad1_decomp (F : S0xFac 9 s0x_S24 x) (ha : oblX0 x 4 = 1) (hd : oblX0 x 5 = 1) :
    ∃ (Ap : ℝ³) (u v : ℝ), ⟪Ap, x 2 - x 1⟫ = 0 ∧ ⟪Ap, x 6 - x 1⟫ = 0 ∧
      x 0 - x 1 = Ap + u • (x 2 - x 1) + v • (x 6 - x 1) := by
  have hκ := n3A_pos F
  obtain ⟨hU, hV⟩ := ad1_UV F ha hd
  have hN3 : 0 < ⟪F.N 3, F.N 3⟫ :=
    real_inner_self_pos.2 (fun h => by rw [h, inner_zero_left] at hκ; exact lt_irrefl _ hκ)
  obtain ⟨Ap, hApdef⟩ : ∃ Ap : ℝ³, Ap = (⟪F.N 3, x 0 - x 1⟫ / ⟪F.N 3, F.N 3⟫) • F.N 3 := ⟨_, rfl⟩
  have hApB : ⟪Ap, x 2 - x 1⟫ = 0 := by rw [hApdef, real_inner_smul_left, real_inner_comm, hU]; ring
  have hApC : ⟪Ap, x 6 - x 1⟫ = 0 := by rw [hApdef, real_inner_smul_left, real_inner_comm, hV]; ring
  have h1 : ⟪F.N 3, x 0 - x 1 - Ap⟫ = 0 := by
    rw [inner_sub_right, hApdef, real_inner_smul_right, div_mul_cancel₀ _ hN3.ne']; ring
  obtain ⟨α, u, v, hcap⟩ := Res236K.exists_cap F (x 0 - x 1 - Ap)
  have hα : α = 0 := by
    have h := congrArg (fun y => ⟪F.N 3, y⟫) hcap
    simp only [capView, inner_add_right, real_inner_smul_right] at h
    rw [h1, hU, hV] at h
    have : α * ⟪F.N 3, x 0 - x 1⟫ = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hκ.ne'
  refine ⟨Ap, u, v, hApB, hApC, ?_⟩
  rw [hα] at hcap; unfold capView at hcap
  rw [zero_smul, zero_add] at hcap
  rw [add_assoc, ← hcap]; abel

/-- `a = d = 1`: for `w` with `a_w = 1` and `z_w = H` at `T`, `u + v + b_w + c_w = 1`. -/
private theorem ad1_huv (F : S0xFac 9 s0x_S24 x) {Ap : ℝ³} {u v : ℝ} (ha : oblX0 x 4 = 1) (hd : oblX0 x 5 = 1)
    (hApB : ⟪Ap, x 2 - x 1⟫ = 0) (hApC : ⟪Ap, x 6 - x 1⟫ = 0)
    (hA : x 0 - x 1 = Ap + u • (x 2 - x 1) + v • (x 6 - x 1))
    (hH : ⟪x 1, Tv x⟫ < ⟪x 2, Tv x⟫) (w : Fin 7) (hw : oblX0 x w = 1)
    (hh : ⟪x w, Tv x⟫ = ⟪x 2, Tv x⟫) : u + v + oblX2 x w + oblX6 x w = 1 := by
  have z26 := T_z26 (x := x)
  have z6H : ⟪x 6 - x 1, Tv x⟫ = ⟪x 2 - x 1, Tv x⟫ := by rw [inner_sub_left, inner_sub_left, z26]
  have hApT : ⟪Ap, Tv x⟫ = 0 := by
    rw [ad1_T F ha hd, inner_add_right, real_inner_smul_right, real_inner_smul_right, hApB, hApC]; ring
  have hZ0 : ⟪x 0 - x 1, Tv x⟫ = (u + v) * ⟪x 2 - x 1, Tv x⟫ := by
    rw [hA, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, z6H, hApT]; ring
  have d := dep_obl F w (Tv x)
  have e : ⟪x w - x 1, Tv x⟫ = ⟪x 2 - x 1, Tv x⟫ := by rw [inner_sub_left, inner_sub_left, hh]
  rw [z6H, hw, hZ0] at d
  have hH' : 0 < ⟪x 2 - x 1, Tv x⟫ := by rw [inner_sub_left]; linarith
  have : (u + v + oblX2 x w + oblX6 x w - 1) * ⟪x 2 - x 1, Tv x⟫ = 0 := by linarith
  have := (mul_eq_zero.1 this).resolve_right hH'.ne'
  linarith

/-- `x4 - x6 = A' + (u + b) D` once `u + v + b + c = 1`. -/
private theorem ad1_e46 (F : S0xFac 9 s0x_S24 x) {Ap : ℝ³} {u v : ℝ} (ha : oblX0 x 4 = 1)
    (hA : x 0 - x 1 = Ap + u • (x 2 - x 1) + v • (x 6 - x 1))
    (huv4 : u + v + oblX2 x 4 + oblX6 x 4 = 1) :
    x 4 - x 6 = Ap + (u + oblX2 x 4) • (x 2 - x 6) := by
  have h4' := hrep' F 4; unfold capView at h4'; rw [ha] at h4'
  have hc : oblX6 x 4 = 1 - v - (u + oblX2 x 4) := by linarith
  rw [show x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) by abel, h4',
    show x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) by abel, hA, hc]
  module

/-- `x5 - x2 = A' + (u + e - 1) D` once `u + v + e + f = 1`. -/
private theorem ad1_e52 (F : S0xFac 9 s0x_S24 x) {Ap : ℝ³} {u v : ℝ} (hd : oblX0 x 5 = 1)
    (hA : x 0 - x 1 = Ap + u • (x 2 - x 1) + v • (x 6 - x 1))
    (huv5 : u + v + oblX2 x 5 + oblX6 x 5 = 1) :
    x 5 - x 2 = Ap + (u + oblX2 x 5 - 1) • (x 2 - x 6) := by
  have h5' := hrep' F 5; unfold capView at h5'; rw [hd] at h5'
  have hf : oblX6 x 5 = 1 - v - (u + oblX2 x 5) := by linarith
  rw [show x 5 - x 2 = (x 5 - x 1) - (x 2 - x 1) by abel, h5',
    show x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) by abel, hA, hf]
  module

/-- `A' . R = e3 |A'|^2` for tilts `R = e3 A + mu M`. -/
private theorem ad1_hApR {Ap : ℝ³} {u v : ℝ} (F : S0xFac 9 s0x_S24 x) (ha : oblX0 x 4 = 1)
    (hApB : ⟪Ap, x 2 - x 1⟫ = 0) (hApC : ⟪Ap, x 6 - x 1⟫ = 0)
    (hA : x 0 - x 1 = Ap + u • (x 2 - x 1) + v • (x 6 - x 1)) :
    ∀ (e3 : ℝ) (R : ℝ³), (∃ μ : ℝ, R = e3 • (x 0 - x 1) + μ • (x 4 - x 0)) →
      ⟪Ap, R⟫ = e3 * ⟪Ap, Ap⟫ := by
  have hApA : ⟪Ap, x 0 - x 1⟫ = ⟪Ap, Ap⟫ := by
    rw [hA, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, hApB, hApC]; ring
  have hApM : ⟪Ap, x 4 - x 0⟫ = 0 := by
    rw [ad1_M F ha, inner_add_right, real_inner_smul_right, real_inner_smul_right, hApB, hApC]; ring
  rintro e3 R ⟨μ, rfl⟩
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hApA, hApM]; ring

/-- HoleRows 2 and 4 (`Wire60.holeRows_of_qr`) in inner form at `p = 1`: `M.(A + w B) >= 0`, `N.(A + w C) >= 0`,
`w = omega3 x = q + r - 1`. -/
private theorem holeRows_MN (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (ha : oblX0 x 4 = 1) (hd : oblX0 x 5 = 1) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 ∧ 0 ≤ ⟪x 4 - x 0, (x 0 - x 1) + w • (x 2 - x 1)⟫ ∧
      0 ≤ ⟪x 5 - x 0, (x 0 - x 1) + w • (x 6 - x 1)⟫ := by
  obtain ⟨-, r2, -, r5⟩ := Wire60.holeRows_of_qr hCR hq hr
  have g00 : Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := by simp [Gm, frameGram]
  have g11 : Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ := by simp [Gm, frameGram]
  have g22 : Gm x 2 2 = ⟪x 6 - x 1, x 6 - x 1⟫ := by simp [Gm, frameGram]
  have g01 : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := by simp [Gm, frameGram]
  have g02 : Gm x 0 2 = ⟪x 0 - x 1, x 6 - x 1⟫ := by simp [Gm, frameGram]
  have g12 : Gm x 1 2 = ⟪x 2 - x 1, x 6 - x 1⟫ := by simp [Gm, frameGram]
  have hp := ad1_p F hCR ha hd
  have hw : 0 < omega3 x := (ChainTails3.cbarIn_of_coreRestDomain hCR).1
  have hq' : oblX2 x 3 ≤ 1 := by rw [← (A583.a583_yf_obl F 3).2.1]; exact hq
  have hr' : oblX6 x 3 ≤ 1 := by rw [← (A583.a583_yf_obl F 3).2.2]; exact hr
  have hω : omega3 x = oblX2 x 3 + oblX6 x 3 - 1 := by unfold omega3; rw [hp]; ring
  refine ⟨omega3 x, hw, by rw [hω]; linarith, ?_, ?_⟩
  · obtain ⟨a0, a1, a2⟩ := A583.a583_yf_obl F 4
    rw [a0, a1, a2, ha] at r2
    simp only [g00, g11, g01, g02, g12] at r2
    rw [ad1_M F ha]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    simp only [real_inner_comm (x 0 - x 1) (x 2 - x 1), real_inner_comm (x 0 - x 1) (x 6 - x 1),
      real_inner_comm (x 2 - x 1) (x 6 - x 1)] at r2 ⊢
    linarith only [r2]
  · obtain ⟨a0, a1, a2⟩ := A583.a583_yf_obl F 5
    rw [a0, a1, a2, hd] at r5
    simp only [g00, g22, g01, g02, g12] at r5
    rw [ad1_N F hd]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    simp only [real_inner_comm (x 0 - x 1) (x 2 - x 1), real_inner_comm (x 0 - x 1) (x 6 - x 1)] at r5 ⊢
    linarith only [r5]

/-! ## Six-rim closers with one lex tie (A65 2e, `b0 ≠ 0`) -/

/-- `close_six` with `z4 = H` broken by the tilt `R` (`(x4 - x6).R > 0`). -/
private theorem close_six_tie4 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hs1 : s < 1) (ht1 : t < 1)
    (R : ℝ³) (h3 : ⟪F.N 3, R⟫ < 0)
    (h5 : 0 < ⟪F.N 5, Tv x⟫ ∨ (⟪F.N 5, Tv x⟫ = 0 ∧ 0 < ⟪F.N 5, R⟫))
    (hH : ⟪x 1, Tv x⟫ < ⟪x 2, Tv x⟫)
    (h4 : ⟪x 4, Tv x⟫ = ⟪x 2, Tv x⟫) (h46 : 0 < ⟪x 4 - x 6, R⟫) (h5' : ⟪x 2, Tv x⟫ < ⟪x 5, Tv x⟫) :
    Gen.LexAny F := by
  obtain ⟨s0, s1, s2, s3, s4, s6, s7, s8⟩ := T_signs F hCR hq hr hR hs1 ht1
  have hU : ∀ k ∈ ({5, 6, 7, 8} : Finset (Fin 9)),
      LexPos3 ⟪F.N k, Tv x⟫ ⟪F.N k, R⟫ ⟪F.N k, x 4 - x 6⟫ := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · rcases h5 with h | ⟨h, h'⟩
      · exact Or.inl h
      · exact lex_up_tie h h'
    · exact Or.inl s6
    · exact Or.inl s7
    · exact Or.inl s8
  have hD : ∀ k ∈ ({0, 1, 2, 3, 4} : Finset (Fin 9)),
      LexPos3 (-⟪F.N k, Tv x⟫) (-⟪F.N k, R⟫) (-⟪F.N k, x 4 - x 6⟫) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact lp_neg s0
    · exact lp_neg s1
    · exact lp_neg s2
    · exact lex_dn_tie s3 h3
    · exact lp_neg s4
  have z26 : ⟪x 6, Tv x⟫ = ⟪x 2, Tv x⟫ := T_z26.symm
  have h12 : ⟪x 1, Tv x⟫ < ⟪x 6, Tv x⟫ := by rw [z26]; exact hH
  -- `6 < 4` lexicographically: equal at `T` (`z6 = H = z4`), strict at `R`
  have h64 : LL x (Tv x) R (x 4 - x 6) 6 4 :=
    ll_of_eq_lt (z26.trans h4.symm) (by rw [inner_sub_left] at h46; linarith)
  rcases z3_gt_min F hCR hq hr hR hs1 ht1 with h | h
  · refine gen_closer F rim6 (by norm_num) rim6_inj {5, 6, 7, 8} {0, 1, 2, 3, 4} rim6_cyc (Tv x) R
      (x 4 - x 6) hU hD prsSixA ?_ prs_ok.2.2.2.2.2.2.2.2.1
    intro p hp
    simp only [prsSixA, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ll_of_lt hH
    · exact ll_of_lt h5'
    · exact ll_of_lt h12
    · exact h64
    · exact ll_of_lt h
  · refine gen_closer F rim6 (by norm_num) rim6_inj {5, 6, 7, 8} {0, 1, 2, 3, 4} rim6_cyc (Tv x) R
      (x 4 - x 6) hU hD prsSixB ?_ prs_ok.2.2.2.2.2.2.2.2.2
    intro p hp
    simp only [prsSixB, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ll_of_lt hH
    · exact ll_of_lt h5'
    · exact ll_of_lt h12
    · exact h64
    · exact ll_of_lt h

/-- `close_six` with `z5 = H` broken by the tilt `R` (`(x5 - x2).R > 0`). -/
private theorem close_six_tie5 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hs1 : s < 1) (ht1 : t < 1)
    (R : ℝ³) (h3 : ⟪F.N 3, R⟫ < 0)
    (h5 : 0 < ⟪F.N 5, Tv x⟫ ∨ (⟪F.N 5, Tv x⟫ = 0 ∧ 0 < ⟪F.N 5, R⟫))
    (hH : ⟪x 1, Tv x⟫ < ⟪x 2, Tv x⟫)
    (h4 : ⟪x 2, Tv x⟫ < ⟪x 4, Tv x⟫) (h5' : ⟪x 5, Tv x⟫ = ⟪x 2, Tv x⟫) (h52 : 0 < ⟪x 5 - x 2, R⟫) :
    Gen.LexAny F := by
  obtain ⟨s0, s1, s2, s3, s4, s6, s7, s8⟩ := T_signs F hCR hq hr hR hs1 ht1
  have hU : ∀ k ∈ ({5, 6, 7, 8} : Finset (Fin 9)),
      LexPos3 ⟪F.N k, Tv x⟫ ⟪F.N k, R⟫ ⟪F.N k, x 4 - x 6⟫ := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · rcases h5 with h | ⟨h, h'⟩
      · exact Or.inl h
      · exact lex_up_tie h h'
    · exact Or.inl s6
    · exact Or.inl s7
    · exact Or.inl s8
  have hD : ∀ k ∈ ({0, 1, 2, 3, 4} : Finset (Fin 9)),
      LexPos3 (-⟪F.N k, Tv x⟫) (-⟪F.N k, R⟫) (-⟪F.N k, x 4 - x 6⟫) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact lp_neg s0
    · exact lp_neg s1
    · exact lp_neg s2
    · exact lex_dn_tie s3 h3
    · exact lp_neg s4
  have z26 : ⟪x 6, Tv x⟫ = ⟪x 2, Tv x⟫ := T_z26.symm
  have h12 : ⟪x 1, Tv x⟫ < ⟪x 6, Tv x⟫ := by rw [z26]; exact hH
  have h64 : ⟪x 6, Tv x⟫ < ⟪x 4, Tv x⟫ := by rw [z26]; exact h4
  -- `2 < 5` lexicographically: equal at `T`, strict at `R`
  have h25 : LL x (Tv x) R (x 4 - x 6) 2 5 :=
    ll_of_eq_lt h5'.symm (by rw [inner_sub_left] at h52; linarith)
  rcases z3_gt_min F hCR hq hr hR hs1 ht1 with h | h
  · refine gen_closer F rim6 (by norm_num) rim6_inj {5, 6, 7, 8} {0, 1, 2, 3, 4} rim6_cyc (Tv x) R
      (x 4 - x 6) hU hD prsSixA ?_ prs_ok.2.2.2.2.2.2.2.2.1
    intro p hp
    simp only [prsSixA, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ll_of_lt hH
    · exact h25
    · exact ll_of_lt h12
    · exact ll_of_lt h64
    · exact ll_of_lt h
  · -- SIGN WORRY: `prsSixB` ends with `(2, 3)` = `5 < 3`; here `z3 > z5` at `T` (`h`), strict: fine.
    refine gen_closer F rim6 (by norm_num) rim6_inj {5, 6, 7, 8} {0, 1, 2, 3, 4} rim6_cyc (Tv x) R
      (x 4 - x 6) hU hD prsSixB ?_ prs_ok.2.2.2.2.2.2.2.2.2
    intro p hp
    simp only [prsSixB, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ll_of_lt hH
    · exact h25
    · exact ll_of_lt h12
    · exact ll_of_lt h64
    · exact ll_of_lt h

/-! ## The split at `N - eps A` (rim `1-2-5-3-4-6`, base 12, corner 4) and its parallel-edge boundary -/

/-- Lex view `(N, -A, 0)`.  Depth order at `N`: `2, 5, 3` above `4`; `6, 1` below.  Rises
`[xj - x1, B, N - eps A]` in rim order `0, 0, f + eps f, f + eps r, f + eps c, eps` (times `[A,B,C]`):
signs `+,+,+,-,-` when `f < r < c`. -/
theorem split_N (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hJ : 0 ≤ A59.J8 F)
    (ha : oblX0 x 4 = 1) (hd : oblX0 x 5 = 1)
    (z2 : ⟪x 4, x 5 - x 0⟫ < ⟪x 2, x 5 - x 0⟫) (z5 : ⟪x 4, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫)
    (z3 : ⟪x 4, x 5 - x 0⟫ < ⟪x 3, x 5 - x 0⟫) (z6 : ⟪x 6, x 5 - x 0⟫ < ⟪x 4, x 5 - x 0⟫)
    (z1 : ⟪x 1, x 5 - x 0⟫ < ⟪x 4, x 5 - x 0⟫)
    (hfr : oblX6 x 5 < oblX6 x 3) (hrc : oblX6 x 3 < oblX6 x 4) : Gen.SplitAny F := by
  have Tt := M4.type24OfFac F
  have hb : 0 < oblX2 x 4 := Tt.X2_pos (v := 4) (by decide)
  have he : 0 < oblX2 x 5 := Tt.X2_pos (v := 5) (by decide)
  have hc : 0 < oblX6 x 4 := Tt.X6_pos (v := 4) (by decide)
  have hf : 0 < oblX6 x 5 := Tt.X6_pos (v := 5) (by decide)
  have hp := ad1_p F hCR ha hd
  have hN := ad1_N F hd
  have hf5 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  have k7 : 0 < -F.f 7 (x 1) := neg_pos.2 (F.neg 7 1 (by decide))
  have k8 : 0 < -F.f 8 (x 1) := neg_pos.2 (F.neg 8 1 (by decide))
  have n8B : 0 ≤ ⟪F.N 8, x 2 - x 1⟫ := not_lt.1 (fun h => absurd ((A59.j8_neg_iff F).2 h) (not_lt.2 hJ))
  have n7N : 0 < ⟪F.N 7, x 5 - x 0⟫ := by
    rw [hN, inner_add_right, real_inner_smul_right, real_inner_smul_right, F.inner_sub 7 2 1,
      F.inner_sub 7 6 1, F.zero 7 2 (by decide), F.zero 7 6 (by decide)]
    linarith only [mul_pos he k7, mul_pos hf k7, he, k7, hf]
  have n8N : 0 < ⟪F.N 8, x 5 - x 0⟫ := by
    rw [hN, inner_add_right, real_inner_smul_right, real_inner_smul_right, F.inner_sub 8 6 1,
      F.zero 8 6 (by decide)]
    linarith only [mul_nonneg he.le n8B, mul_pos hf k8, he, n8B, hf, k8]
  have hU : ∀ k ∈ ({5, 6, 7, 8} : Finset (Fin 9)),
      LexPos3 ⟪F.N k, x 5 - x 0⟫ ⟪F.N k, x 1 - x 0⟫ ⟪F.N k, (0 : ℝ³)⟫ := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · refine Or.inr ⟨?_, Or.inl ?_⟩
      · rw [F.inner_sub, f5_obl F 5, hd]; ring
      · rw [F.inner_sub, F.zero 5 1 (by decide)]; linarith
    · exact Or.inl (by rw [F.inner_sub, F.zero 6 5 (by decide)]; linarith [F.neg 6 0 (by decide)])
    · exact Or.inl n7N
    · exact Or.inl n8N
  have hD : ∀ k ∈ ({0, 1, 2, 3, 4} : Finset (Fin 9)),
      LexPos3 (-⟪F.N k, x 5 - x 0⟫) (-⟪F.N k, x 1 - x 0⟫) (-⟪F.N k, (0 : ℝ³)⟫) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (by rw [F.inner_sub, F.zero 0 0 (by decide)]; linarith [F.neg 0 5 (by decide)])
    · exact Or.inl (by rw [F.inner_sub, F.zero 1 0 (by decide)]; linarith [F.neg 1 5 (by decide)])
    · refine Or.inr ⟨?_, Or.inl ?_⟩
      · rw [F.inner_sub, F.zero 2 5 (by decide), F.zero 2 0 (by decide)]; ring
      · rw [F.inner_sub, F.zero 2 0 (by decide)]; linarith [F.neg 2 1 (by decide)]
    · refine Or.inr ⟨?_, Or.inl ?_⟩
      · rw [F.inner_sub, F.zero 3 5 (by decide), F.zero 3 0 (by decide)]; ring
      · rw [F.inner_sub, F.zero 3 0 (by decide)]; linarith [F.neg 3 1 (by decide)]
    · exact Or.inl (by rw [F.inner_sub, F.zero 4 0 (by decide)]; linarith [F.neg 4 5 (by decide)])
  have hfac : ∀ t : Fin 9,
      LexPos3 (if patU t then ⟪F.N t, x 5 - x 0⟫ else -⟪F.N t, x 5 - x 0⟫)
        (if patU t then ⟪F.N t, x 1 - x 0⟫ else -⟪F.N t, x 1 - x 0⟫)
        (if patU t then ⟪F.N t, (0 : ℝ³)⟫ else -⟪F.N t, (0 : ℝ³)⟫) := by
    intro t
    fin_cases t
    · simpa [patU] using hD 0 (by decide)
    · simpa [patU] using hD 1 (by decide)
    · simpa [patU] using hD 2 (by decide)
    · simpa [patU] using hD 3 (by decide)
    · simpa [patU] using hD 4 (by decide)
    · simpa [patU] using hU 5 (by decide)
    · simpa [patU] using hU 6 (by decide)
    · simpa [patU] using hU 7 (by decide)
    · simpa [patU] using hU 8 (by decide)
  -- depth rows relative to the corner 4 (level 1 strict by `z*`)
  have dep2 : LexPos3 (1 * ⟪x 2 - x 4, x 5 - x 0⟫) (1 * ⟪x 2 - x 4, x 1 - x 0⟫)
      (1 * ⟪x 2 - x 4, (0 : ℝ³)⟫) := Or.inl (by rw [inner_sub_left]; linarith)
  have dep5 : LexPos3 (1 * ⟪x 5 - x 4, x 5 - x 0⟫) (1 * ⟪x 5 - x 4, x 1 - x 0⟫)
      (1 * ⟪x 5 - x 4, (0 : ℝ³)⟫) := Or.inl (by rw [inner_sub_left]; linarith)
  have dep3 : LexPos3 (1 * ⟪x 3 - x 4, x 5 - x 0⟫) (1 * ⟪x 3 - x 4, x 1 - x 0⟫)
      (1 * ⟪x 3 - x 4, (0 : ℝ³)⟫) := Or.inl (by rw [inner_sub_left]; linarith)
  have dep6 : LexPos3 (-1 * ⟪x 6 - x 4, x 5 - x 0⟫) (-1 * ⟪x 6 - x 4, x 1 - x 0⟫)
      (-1 * ⟪x 6 - x 4, (0 : ℝ³)⟫) := Or.inl (by rw [inner_sub_left]; linarith)
  have dep1 : LexPos3 (-1 * ⟪x 1 - x 4, x 5 - x 0⟫) (-1 * ⟪x 1 - x 4, x 1 - x 0⟫)
      (-1 * ⟪x 1 - x 4, (0 : ℝ³)⟫) := Or.inl (by rw [inner_sub_left]; linarith)
  -- determinant rises against the base `B = x2 - x1`; `σ = [A,B,C]`
  have hdd0 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) :=
    mul_self_pos.2 (det3_e026_ne F)
  generalize hD0 : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = dd at hdd0
  -- coordinates
  have hB : x 2 - x 1 = (0 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by module
  have hNc : x 5 - x 0 = (0 : ℝ) • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := by
    rw [hN]; module
  have hm : x 1 - x 0 = (-1 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by module
  have h0 : (0 : ℝ³) = (0 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by simp
  have c5 := coord_eq F 5
  have c4 := coord_eq F 4
  have c3 := coord_eq F 3
  rw [hd] at c5; rw [ha] at c4; rw [hp] at c3
  have E25 : x 5 - x 2 = (1 : ℝ) • (x 0 - x 1) + (oblX2 x 5 - 1) • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := by
    rw [show x 5 - x 2 = (x 5 - x 1) - (x 2 - x 1) by abel, c5]; module
  have E53 : x 3 - x 5 = (0 : ℝ) • (x 0 - x 1) + (oblX2 x 3 - oblX2 x 5) • (x 2 - x 1) +
      (oblX6 x 3 - oblX6 x 5) • (x 6 - x 1) := by
    rw [show x 3 - x 5 = (x 3 - x 1) - (x 5 - x 1) by abel, c3, c5]; module
  have E34 : x 4 - x 3 = (0 : ℝ) • (x 0 - x 1) + (oblX2 x 4 - oblX2 x 3) • (x 2 - x 1) +
      (oblX6 x 4 - oblX6 x 3) • (x 6 - x 1) := by
    rw [show x 4 - x 3 = (x 4 - x 1) - (x 3 - x 1) by abel, c3, c4]; module
  have E46 : x 6 - x 4 = (-1 : ℝ) • (x 0 - x 1) + (-oblX2 x 4) • (x 2 - x 1) + (1 - oblX6 x 4) • (x 6 - x 1) := by
    rw [show x 6 - x 4 = (x 6 - x 1) - (x 4 - x 1) by abel, c4]; module
  have E61 : x 1 - x 6 = (0 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (-1 : ℝ) • (x 6 - x 1) := by module
  have det25 : LexPos3 (dd * 1 * det3 (x 5 - x 2) (x 2 - x 1) (x 5 - x 0))
      (dd * 1 * det3 (x 5 - x 2) (x 2 - x 1) (x 1 - x 0))
      (dd * 1 * det3 (x 5 - x 2) (x 2 - x 1) (0 : ℝ³)) := by
    refine Or.inl ?_
    rw [det3_cc E25 hB hNc, hD0]
    linarith only [mul_pos hf hdd0, hf, hdd0]
  have det53 : LexPos3 (dd * 1 * det3 (x 3 - x 5) (x 2 - x 1) (x 5 - x 0))
      (dd * 1 * det3 (x 3 - x 5) (x 2 - x 1) (x 1 - x 0))
      (dd * 1 * det3 (x 3 - x 5) (x 2 - x 1) (0 : ℝ³)) := by
    refine Or.inr ⟨?_, Or.inl ?_⟩
    · rw [det3_cc E53 hB hNc, hD0]; ring
    · rw [det3_cc E53 hB hm, hD0]
      linarith only [mul_pos (sub_pos.2 hfr) hdd0, hfr, hdd0]
  have det34 : LexPos3 (dd * 1 * det3 (x 4 - x 3) (x 2 - x 1) (x 5 - x 0))
      (dd * 1 * det3 (x 4 - x 3) (x 2 - x 1) (x 1 - x 0))
      (dd * 1 * det3 (x 4 - x 3) (x 2 - x 1) (0 : ℝ³)) := by
    refine Or.inr ⟨?_, Or.inl ?_⟩
    · rw [det3_cc E34 hB hNc, hD0]
      have hqc : oblX6 x 3 = oblX6 x 3 := rfl
      ring
    · rw [det3_cc E34 hB hm, hD0]
      linarith only [mul_pos (sub_pos.2 hrc) hdd0, hrc, hdd0]
  have det46 : LexPos3 (dd * -1 * det3 (x 6 - x 4) (x 2 - x 1) (x 5 - x 0))
      (dd * -1 * det3 (x 6 - x 4) (x 2 - x 1) (x 1 - x 0))
      (dd * -1 * det3 (x 6 - x 4) (x 2 - x 1) (0 : ℝ³)) := by
    refine Or.inl ?_
    rw [det3_cc E46 hB hNc, hD0]
    linarith only [mul_pos hf hdd0, hf, hdd0]
  have det61 : LexPos3 (dd * -1 * det3 (x 1 - x 6) (x 2 - x 1) (x 5 - x 0))
      (dd * -1 * det3 (x 1 - x 6) (x 2 - x 1) (x 1 - x 0))
      (dd * -1 * det3 (x 1 - x 6) (x 2 - x 1) (0 : ℝ³)) := by
    refine Or.inr ⟨?_, Or.inl ?_⟩
    · rw [det3_cc E61 hB hNc, hD0]; ring
    · rw [det3_cc E61 hB hm, hD0]
      linarith only [hdd0]
  refine Gen.splitAny_of_lex3 F (by norm_num) rim6 rim6_inj patU rim6_patU (x 5 - x 0) (x 1 - x 0) 0 hfac
    0 4 (by decide) (by decide) dd ?_
  intro i hi j hj hjc
  rcases rows6 i j hi hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Minimality.A50.row_mk3 _ _ _ _ dd 1 dep2 det25
  · exact Minimality.A50.row_mk3 _ _ _ _ dd 1 dep5 det25
  · exact Minimality.A50.row_mk3 _ _ _ _ dd 1 dep5 det53
  · exact Minimality.A50.row_mk3 _ _ _ _ dd 1 dep3 det53
  · exact Minimality.A50.row_mk3 _ _ _ _ dd 1 dep3 det34
  · exact Minimality.A50.row_mk3 _ _ _ _ dd (-1) dep6 det46
  · exact Minimality.A50.row_mk3 _ _ _ _ dd (-1) dep6 det61
  · exact Minimality.A50.row_mk3 _ _ _ _ dd (-1) dep1 det61

/-- `c = r`: edge 34 is parallel to `B` (`x4 - x3 = (b - q) B`), its split row vanishes for every view.
EdgePlane spin at base 12 (A65 2e last paragraph): threshold between `max(z6, z4, 0)` and `min(z5, z2, z3)`, spin
contribution `E.(xj - x1 - (zj / z2) B)`, equal at both ends of 34 and nonzero after a generic perturbation. -/
private theorem ep_N (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hJ : 0 ≤ A59.J8 F)
    (ha : oblX0 x 4 = 1) (hd : oblX0 x 5 = 1)
    (z2 : ⟪x 4, x 5 - x 0⟫ < ⟪x 2, x 5 - x 0⟫) (z5 : ⟪x 4, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫)
    (z3 : ⟪x 4, x 5 - x 0⟫ < ⟪x 3, x 5 - x 0⟫) (z6 : ⟪x 6, x 5 - x 0⟫ < ⟪x 4, x 5 - x 0⟫)
    (z1 : ⟪x 1, x 5 - x 0⟫ < ⟪x 4, x 5 - x 0⟫)
    (hfr : oblX6 x 5 < oblX6 x 3) (hrc : oblX6 x 3 = oblX6 x 4) : Gen.EdgePlaneAny x := by
  have Tt := M4.type24OfFac F
  have hb : 0 < oblX2 x 4 := Tt.X2_pos (v := 4) (by decide)
  have he : 0 < oblX2 x 5 := Tt.X2_pos (v := 5) (by decide)
  have hc : 0 < oblX6 x 4 := Tt.X6_pos (v := 4) (by decide)
  have hf : 0 < oblX6 x 5 := Tt.X6_pos (v := 5) (by decide)
  have hp := ad1_p F hCR ha hd
  have hN := ad1_N F hd
  have hf5 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  have k7 : 0 < -F.f 7 (x 1) := neg_pos.2 (F.neg 7 1 (by decide))
  have k8 : 0 < -F.f 8 (x 1) := neg_pos.2 (F.neg 8 1 (by decide))
  have n8B : 0 ≤ ⟪F.N 8, x 2 - x 1⟫ := not_lt.1 (fun h => absurd ((A59.j8_neg_iff F).2 h) (not_lt.2 hJ))
  have n7N : 0 < ⟪F.N 7, x 5 - x 0⟫ := by
    rw [hN, inner_add_right, real_inner_smul_right, real_inner_smul_right, F.inner_sub 7 2 1,
      F.inner_sub 7 6 1, F.zero 7 2 (by decide), F.zero 7 6 (by decide)]
    linarith only [mul_pos he k7, mul_pos hf k7, he, k7, hf]
  have n8N : 0 < ⟪F.N 8, x 5 - x 0⟫ := by
    rw [hN, inner_add_right, real_inner_smul_right, real_inner_smul_right, F.inner_sub 8 6 1,
      F.zero 8 6 (by decide)]
    linarith only [mul_nonneg he.le n8B, mul_pos hf k8, he, n8B, hf, k8]
  have hU : ∀ k ∈ ({5, 6, 7, 8} : Finset (Fin 9)),
      LexPos3 ⟪F.N k, x 5 - x 0⟫ ⟪F.N k, x 1 - x 0⟫ ⟪F.N k, (0 : ℝ³)⟫ := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · refine Or.inr ⟨?_, Or.inl ?_⟩
      · rw [F.inner_sub, f5_obl F 5, hd]; ring
      · rw [F.inner_sub, F.zero 5 1 (by decide)]; linarith
    · exact Or.inl (by rw [F.inner_sub, F.zero 6 5 (by decide)]; linarith [F.neg 6 0 (by decide)])
    · exact Or.inl n7N
    · exact Or.inl n8N
  have hD : ∀ k ∈ ({0, 1, 2, 3, 4} : Finset (Fin 9)),
      LexPos3 (-⟪F.N k, x 5 - x 0⟫) (-⟪F.N k, x 1 - x 0⟫) (-⟪F.N k, (0 : ℝ³)⟫) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (by rw [F.inner_sub, F.zero 0 0 (by decide)]; linarith [F.neg 0 5 (by decide)])
    · exact Or.inl (by rw [F.inner_sub, F.zero 1 0 (by decide)]; linarith [F.neg 1 5 (by decide)])
    · refine Or.inr ⟨?_, Or.inl ?_⟩
      · rw [F.inner_sub, F.zero 2 5 (by decide), F.zero 2 0 (by decide)]; ring
      · rw [F.inner_sub, F.zero 2 0 (by decide)]; linarith [F.neg 2 1 (by decide)]
    · refine Or.inr ⟨?_, Or.inl ?_⟩
      · rw [F.inner_sub, F.zero 3 5 (by decide), F.zero 3 0 (by decide)]; ring
      · rw [F.inner_sub, F.zero 3 0 (by decide)]; linarith [F.neg 3 1 (by decide)]
    · exact Or.inl (by rw [F.inner_sub, F.zero 4 0 (by decide)]; linarith [F.neg 4 5 (by decide)])
  have hfac : ∀ t : Fin 9,
      LexPos3 (if patU t then ⟪F.N t, x 5 - x 0⟫ else -⟪F.N t, x 5 - x 0⟫)
        (if patU t then ⟪F.N t, x 1 - x 0⟫ else -⟪F.N t, x 1 - x 0⟫)
        (if patU t then ⟪F.N t, (0 : ℝ³)⟫ else -⟪F.N t, (0 : ℝ³)⟫) := by
    intro t
    fin_cases t
    · simpa [patU] using hD 0 (by decide)
    · simpa [patU] using hD 1 (by decide)
    · simpa [patU] using hD 2 (by decide)
    · simpa [patU] using hD 3 (by decide)
    · simpa [patU] using hD 4 (by decide)
    · simpa [patU] using hU 5 (by decide)
    · simpa [patU] using hU 6 (by decide)
    · simpa [patU] using hU 7 (by decide)
    · simpa [patU] using hU 8 (by decide)
  -- depth rows relative to the corner 4 (level 1 strict by `z*`)
  have dep2 : LexPos3 (1 * ⟪x 2 - x 4, x 5 - x 0⟫) (1 * ⟪x 2 - x 4, x 1 - x 0⟫)
      (1 * ⟪x 2 - x 4, (0 : ℝ³)⟫) := Or.inl (by rw [inner_sub_left]; linarith)
  have dep5 : LexPos3 (1 * ⟪x 5 - x 4, x 5 - x 0⟫) (1 * ⟪x 5 - x 4, x 1 - x 0⟫)
      (1 * ⟪x 5 - x 4, (0 : ℝ³)⟫) := Or.inl (by rw [inner_sub_left]; linarith)
  have dep3 : LexPos3 (1 * ⟪x 3 - x 4, x 5 - x 0⟫) (1 * ⟪x 3 - x 4, x 1 - x 0⟫)
      (1 * ⟪x 3 - x 4, (0 : ℝ³)⟫) := Or.inl (by rw [inner_sub_left]; linarith)
  have dep6 : LexPos3 (-1 * ⟪x 6 - x 4, x 5 - x 0⟫) (-1 * ⟪x 6 - x 4, x 1 - x 0⟫)
      (-1 * ⟪x 6 - x 4, (0 : ℝ³)⟫) := Or.inl (by rw [inner_sub_left]; linarith)
  have dep1 : LexPos3 (-1 * ⟪x 1 - x 4, x 5 - x 0⟫) (-1 * ⟪x 1 - x 4, x 1 - x 0⟫)
      (-1 * ⟪x 1 - x 4, (0 : ℝ³)⟫) := Or.inl (by rw [inner_sub_left]; linarith)
  -- determinant rises against the base `B = x2 - x1`; `σ = [A,B,C]`
  have hdd0 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) :=
    mul_self_pos.2 (det3_e026_ne F)
  generalize hD0 : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = dd at hdd0
  -- coordinates
  have hB : x 2 - x 1 = (0 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by module
  have hNc : x 5 - x 0 = (0 : ℝ) • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := by
    rw [hN]; module
  have hm : x 1 - x 0 = (-1 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by module
  have h0 : (0 : ℝ³) = (0 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by simp
  have c5 := coord_eq F 5
  have c4 := coord_eq F 4
  have c3 := coord_eq F 3
  rw [hd] at c5; rw [ha] at c4; rw [hp] at c3
  have E25 : x 5 - x 2 = (1 : ℝ) • (x 0 - x 1) + (oblX2 x 5 - 1) • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := by
    rw [show x 5 - x 2 = (x 5 - x 1) - (x 2 - x 1) by abel, c5]; module
  have E53 : x 3 - x 5 = (0 : ℝ) • (x 0 - x 1) + (oblX2 x 3 - oblX2 x 5) • (x 2 - x 1) +
      (oblX6 x 3 - oblX6 x 5) • (x 6 - x 1) := by
    rw [show x 3 - x 5 = (x 3 - x 1) - (x 5 - x 1) by abel, c3, c5]; module
  have E34 : x 4 - x 3 = (0 : ℝ) • (x 0 - x 1) + (oblX2 x 4 - oblX2 x 3) • (x 2 - x 1) +
      (oblX6 x 4 - oblX6 x 3) • (x 6 - x 1) := by
    rw [show x 4 - x 3 = (x 4 - x 1) - (x 3 - x 1) by abel, c3, c4]; module
  have E46 : x 6 - x 4 = (-1 : ℝ) • (x 0 - x 1) + (-oblX2 x 4) • (x 2 - x 1) + (1 - oblX6 x 4) • (x 6 - x 1) := by
    rw [show x 6 - x 4 = (x 6 - x 1) - (x 4 - x 1) by abel, c4]; module
  have E61 : x 1 - x 6 = (0 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (-1 : ℝ) • (x 6 - x 1) := by module
  have det25 : LexPos3 (dd * 1 * det3 (x 5 - x 2) (x 2 - x 1) (x 5 - x 0))
      (dd * 1 * det3 (x 5 - x 2) (x 2 - x 1) (x 1 - x 0))
      (dd * 1 * det3 (x 5 - x 2) (x 2 - x 1) (0 : ℝ³)) := by
    refine Or.inl ?_
    rw [det3_cc E25 hB hNc, hD0]
    linarith only [mul_pos hf hdd0, hf, hdd0]
  have det53 : LexPos3 (dd * 1 * det3 (x 3 - x 5) (x 2 - x 1) (x 5 - x 0))
      (dd * 1 * det3 (x 3 - x 5) (x 2 - x 1) (x 1 - x 0))
      (dd * 1 * det3 (x 3 - x 5) (x 2 - x 1) (0 : ℝ³)) := by
    refine Or.inr ⟨?_, Or.inl ?_⟩
    · rw [det3_cc E53 hB hNc, hD0]; ring
    · rw [det3_cc E53 hB hm, hD0]
      linarith only [mul_pos (sub_pos.2 hfr) hdd0, hfr, hdd0]
  have det46 : LexPos3 (dd * -1 * det3 (x 6 - x 4) (x 2 - x 1) (x 5 - x 0))
      (dd * -1 * det3 (x 6 - x 4) (x 2 - x 1) (x 1 - x 0))
      (dd * -1 * det3 (x 6 - x 4) (x 2 - x 1) (0 : ℝ³)) := by
    refine Or.inl ?_
    rw [det3_cc E46 hB hNc, hD0]
    linarith only [mul_pos hf hdd0, hf, hdd0]
  have det61 : LexPos3 (dd * -1 * det3 (x 1 - x 6) (x 2 - x 1) (x 5 - x 0))
      (dd * -1 * det3 (x 1 - x 6) (x 2 - x 1) (x 1 - x 0))
      (dd * -1 * det3 (x 1 - x 6) (x 2 - x 1) (0 : ℝ³)) := by
    refine Or.inr ⟨?_, Or.inl ?_⟩
    · rw [det3_cc E61 hB hNc, hD0]; ring
    · rw [det3_cc E61 hB hm, hD0]
      linarith only [hdd0]
  have hpar : x 4 - x 3 = (oblX2 x 4 - oblX2 x 3) • (x 2 - x 1) := by rw [E34, hrc]; module
  refine Minimality.Split.EV.epAny_of_lex3Ex F (Minimality.H24.SAT.inj_of_fac F) (by decide) (by norm_num)
    rim6 rim6_inj patU rim6_patU (x 5 - x 0) (x 1 - x 0) 0 hfac
    0 4 (by decide) (by decide) dd 3 (Or.inl (by decide)) (oblX2 x 4 - oblX2 x 3) hpar ?_
  intro i hi hii j hj hjc
  rcases rows6' i j hi hii hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Minimality.A50.row_mk3 _ _ _ _ dd 1 dep2 det25
  · exact Minimality.A50.row_mk3 _ _ _ _ dd 1 dep5 det25
  · exact Minimality.A50.row_mk3 _ _ _ _ dd 1 dep5 det53
  · exact Minimality.A50.row_mk3 _ _ _ _ dd 1 dep3 det53
  · exact Minimality.A50.row_mk3 _ _ _ _ dd (-1) dep6 det46
  · exact Minimality.A50.row_mk3 _ _ _ _ dd (-1) dep6 det61
  · exact Minimality.A50.row_mk3 _ _ _ _ dd (-1) dep1 det61

/-! ## The split at `M - eps A` (rim `1-6-4-3-5-2`, base 16, corner 5) and its boundary -/

/-- Lex view `(M, -A, 0)`.  Depth order at `M`: `6, 4, 3` above `5`; `2, 1` below.  Rises
`-[xj - x1, C, M - eps A]` in rim order `0, 0, b + eps b, b + eps q, b + eps e, eps`: `+,+,+,-,-` when `b < q < e`. -/
theorem split_M (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (ht1 : t < 1)
    (ha : oblX0 x 4 = 1) (hd : oblX0 x 5 = 1)
    (z6 : ⟪x 5, x 4 - x 0⟫ < ⟪x 6, x 4 - x 0⟫) (z4 : ⟪x 5, x 4 - x 0⟫ < ⟪x 4, x 4 - x 0⟫)
    (z3 : ⟪x 5, x 4 - x 0⟫ < ⟪x 3, x 4 - x 0⟫) (z2 : ⟪x 2, x 4 - x 0⟫ < ⟪x 5, x 4 - x 0⟫)
    (z1 : ⟪x 1, x 4 - x 0⟫ < ⟪x 5, x 4 - x 0⟫)
    (hbq : oblX2 x 4 < oblX2 x 3) (hqe : oblX2 x 3 < oblX2 x 5) : Gen.SplitAny F := by
  have Tt := M4.type24OfFac F
  have hb : 0 < oblX2 x 4 := Tt.X2_pos (v := 4) (by decide)
  have hc : 0 < oblX6 x 4 := Tt.X6_pos (v := 4) (by decide)
  have hs : 0 < s := hCR.2.2.2.2.1
  have hp := ad1_p F hCR ha hd
  have hM := ad1_M F ha
  have hf5 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  have k7 : 0 < -F.f 7 (x 1) := neg_pos.2 (F.neg 7 1 (by decide))
  have n7M : 0 < ⟪F.N 7, x 4 - x 0⟫ := by
    rw [hM, inner_add_right, real_inner_smul_right, real_inner_smul_right, F.inner_sub 7 2 1,
      F.inner_sub 7 6 1, F.zero 7 2 (by decide), F.zero 7 6 (by decide)]
    linarith only [mul_pos hb k7, mul_pos hc k7, hb, k7, hc]
  have n6M : 0 < ⟪F.N 6, x 4 - x 0⟫ := by
    have f60 : F.f 6 (x 0) < 0 := F.neg 6 0 (by decide)
    have e3 : F.f 6 (x 3) = 0 := F.zero 6 3 (by decide)
    have e3' : ⟪F.N 6, x 3 - x 0⟫ = s * ⟪F.N 6, x 4 - x 0⟫ + t * ⟪F.N 6, x 5 - x 0⟫ := by
      rw [hCR.2.2.2.2.2.2.1, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rw [F.inner_sub, F.inner_sub 6 5 0, F.zero 6 5 (by decide), e3] at e3'
    by_contra h'; push Not at h'
    linarith only [mul_nonneg hs.le (neg_nonneg.2 h'), mul_pos (sub_pos.2 ht1) (neg_pos.2 f60),
      e3', hs, h', ht1, f60]
  have hU : ∀ k ∈ ({5, 6, 7, 8} : Finset (Fin 9)),
      LexPos3 ⟪F.N k, x 4 - x 0⟫ ⟪F.N k, x 1 - x 0⟫ ⟪F.N k, (0 : ℝ³)⟫ := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · refine Or.inr ⟨?_, Or.inl ?_⟩
      · rw [F.inner_sub, f5_obl F 4, ha]; ring
      · rw [F.inner_sub, F.zero 5 1 (by decide)]; linarith
    · exact Or.inl n6M
    · exact Or.inl n7M
    · exact Or.inl (by rw [F.inner_sub, F.zero 8 4 (by decide)]; linarith [F.neg 8 0 (by decide)])
  have hD : ∀ k ∈ ({0, 1, 2, 3, 4} : Finset (Fin 9)),
      LexPos3 (-⟪F.N k, x 4 - x 0⟫) (-⟪F.N k, x 1 - x 0⟫) (-⟪F.N k, (0 : ℝ³)⟫) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (by rw [F.inner_sub, F.zero 0 0 (by decide)]; linarith [F.neg 0 4 (by decide)])
    · exact Or.inl (by rw [F.inner_sub, F.zero 1 0 (by decide)]; linarith [F.neg 1 4 (by decide)])
    · exact Or.inl (by rw [F.inner_sub, F.zero 2 0 (by decide)]; linarith [F.neg 2 4 (by decide)])
    · refine Or.inr ⟨?_, Or.inl ?_⟩
      · rw [F.inner_sub, F.zero 3 4 (by decide), F.zero 3 0 (by decide)]; ring
      · rw [F.inner_sub, F.zero 3 0 (by decide)]; linarith [F.neg 3 1 (by decide)]
    · refine Or.inr ⟨?_, Or.inl ?_⟩
      · rw [F.inner_sub, F.zero 4 4 (by decide), F.zero 4 0 (by decide)]; ring
      · rw [F.inner_sub, F.zero 4 0 (by decide)]; linarith [F.neg 4 1 (by decide)]
  have hfac : ∀ t : Fin 9,
      LexPos3 (if patU t then ⟪F.N t, x 4 - x 0⟫ else -⟪F.N t, x 4 - x 0⟫)
        (if patU t then ⟪F.N t, x 1 - x 0⟫ else -⟪F.N t, x 1 - x 0⟫)
        (if patU t then ⟪F.N t, (0 : ℝ³)⟫ else -⟪F.N t, (0 : ℝ³)⟫) := by
    intro t
    fin_cases t
    · simpa [patU] using hD 0 (by decide)
    · simpa [patU] using hD 1 (by decide)
    · simpa [patU] using hD 2 (by decide)
    · simpa [patU] using hD 3 (by decide)
    · simpa [patU] using hD 4 (by decide)
    · simpa [patU] using hU 5 (by decide)
    · simpa [patU] using hU 6 (by decide)
    · simpa [patU] using hU 7 (by decide)
    · simpa [patU] using hU 8 (by decide)
  have dep6 : LexPos3 (1 * ⟪x 6 - x 5, x 4 - x 0⟫) (1 * ⟪x 6 - x 5, x 1 - x 0⟫)
      (1 * ⟪x 6 - x 5, (0 : ℝ³)⟫) := Or.inl (by rw [inner_sub_left]; linarith)
  have dep4 : LexPos3 (1 * ⟪x 4 - x 5, x 4 - x 0⟫) (1 * ⟪x 4 - x 5, x 1 - x 0⟫)
      (1 * ⟪x 4 - x 5, (0 : ℝ³)⟫) := Or.inl (by rw [inner_sub_left]; linarith)
  have dep3 : LexPos3 (1 * ⟪x 3 - x 5, x 4 - x 0⟫) (1 * ⟪x 3 - x 5, x 1 - x 0⟫)
      (1 * ⟪x 3 - x 5, (0 : ℝ³)⟫) := Or.inl (by rw [inner_sub_left]; linarith)
  have dep2 : LexPos3 (-1 * ⟪x 2 - x 5, x 4 - x 0⟫) (-1 * ⟪x 2 - x 5, x 1 - x 0⟫)
      (-1 * ⟪x 2 - x 5, (0 : ℝ³)⟫) := Or.inl (by rw [inner_sub_left]; linarith)
  have dep1 : LexPos3 (-1 * ⟪x 1 - x 5, x 4 - x 0⟫) (-1 * ⟪x 1 - x 5, x 1 - x 0⟫)
      (-1 * ⟪x 1 - x 5, (0 : ℝ³)⟫) := Or.inl (by rw [inner_sub_left]; linarith)
  -- rises against the base `C = x6 - x1`; `σ = -[A,B,C]`
  have hdd0 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) :=
    mul_self_pos.2 (det3_e026_ne F)
  generalize hD0 : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = dd at hdd0
  have hC : x 6 - x 1 = (0 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (1 : ℝ) • (x 6 - x 1) := by module
  have hMc : x 4 - x 0 = (0 : ℝ) • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) + oblX6 x 4 • (x 6 - x 1) := by
    rw [hM]; module
  have hm : x 1 - x 0 = (-1 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by module
  have h0 : (0 : ℝ³) = (0 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by simp
  have c5 := coord_eq F 5
  have c4 := coord_eq F 4
  have c3 := coord_eq F 3
  rw [hd] at c5; rw [ha] at c4; rw [hp] at c3
  have E46 : x 4 - x 6 = (1 : ℝ) • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) + (oblX6 x 4 - 1) • (x 6 - x 1) := by
    rw [show x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) by abel, c4]; module
  have E43 : x 3 - x 4 = (0 : ℝ) • (x 0 - x 1) + (oblX2 x 3 - oblX2 x 4) • (x 2 - x 1) +
      (oblX6 x 3 - oblX6 x 4) • (x 6 - x 1) := by
    rw [show x 3 - x 4 = (x 3 - x 1) - (x 4 - x 1) by abel, c3, c4]; module
  have E35 : x 5 - x 3 = (0 : ℝ) • (x 0 - x 1) + (oblX2 x 5 - oblX2 x 3) • (x 2 - x 1) +
      (oblX6 x 5 - oblX6 x 3) • (x 6 - x 1) := by
    rw [show x 5 - x 3 = (x 5 - x 1) - (x 3 - x 1) by abel, c3, c5]; module
  have E52 : x 2 - x 5 = (-1 : ℝ) • (x 0 - x 1) + (1 - oblX2 x 5) • (x 2 - x 1) + (-oblX6 x 5) • (x 6 - x 1) := by
    rw [show x 2 - x 5 = (x 2 - x 1) - (x 5 - x 1) by abel, c5]; module
  have E21 : x 1 - x 2 = (0 : ℝ) • (x 0 - x 1) + (-1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by module
  have det64 : LexPos3 (-dd * 1 * det3 (x 4 - x 6) (x 6 - x 1) (x 4 - x 0))
      (-dd * 1 * det3 (x 4 - x 6) (x 6 - x 1) (x 1 - x 0))
      (-dd * 1 * det3 (x 4 - x 6) (x 6 - x 1) (0 : ℝ³)) := by
    refine Or.inl ?_
    rw [det3_cc E46 hC hMc, hD0]
    linarith only [mul_pos hb hdd0, hb, hdd0]
  have det43 : LexPos3 (-dd * 1 * det3 (x 3 - x 4) (x 6 - x 1) (x 4 - x 0))
      (-dd * 1 * det3 (x 3 - x 4) (x 6 - x 1) (x 1 - x 0))
      (-dd * 1 * det3 (x 3 - x 4) (x 6 - x 1) (0 : ℝ³)) := by
    refine Or.inr ⟨?_, Or.inl ?_⟩
    · rw [det3_cc E43 hC hMc, hD0]; ring
    · rw [det3_cc E43 hC hm, hD0]
      linarith only [mul_pos (sub_pos.2 hbq) hdd0, hbq, hdd0]
  have det35 : LexPos3 (-dd * 1 * det3 (x 5 - x 3) (x 6 - x 1) (x 4 - x 0))
      (-dd * 1 * det3 (x 5 - x 3) (x 6 - x 1) (x 1 - x 0))
      (-dd * 1 * det3 (x 5 - x 3) (x 6 - x 1) (0 : ℝ³)) := by
    refine Or.inr ⟨?_, Or.inl ?_⟩
    · rw [det3_cc E35 hC hMc, hD0]; ring
    · rw [det3_cc E35 hC hm, hD0]
      linarith only [mul_pos (sub_pos.2 hqe) hdd0, hqe, hdd0]
  have det52 : LexPos3 (-dd * -1 * det3 (x 2 - x 5) (x 6 - x 1) (x 4 - x 0))
      (-dd * -1 * det3 (x 2 - x 5) (x 6 - x 1) (x 1 - x 0))
      (-dd * -1 * det3 (x 2 - x 5) (x 6 - x 1) (0 : ℝ³)) := by
    refine Or.inl ?_
    rw [det3_cc E52 hC hMc, hD0]
    linarith only [mul_pos hb hdd0, hb, hdd0]
  have det21 : LexPos3 (-dd * -1 * det3 (x 1 - x 2) (x 6 - x 1) (x 4 - x 0))
      (-dd * -1 * det3 (x 1 - x 2) (x 6 - x 1) (x 1 - x 0))
      (-dd * -1 * det3 (x 1 - x 2) (x 6 - x 1) (0 : ℝ³)) := by
    refine Or.inr ⟨?_, Or.inl ?_⟩
    · rw [det3_cc E21 hC hMc, hD0]; ring
    · rw [det3_cc E21 hC hm, hD0]
      linarith only [hdd0]
  refine Gen.splitAny_of_lex3 F (by norm_num) rimM rimM_inj patU rimM_patU (x 4 - x 0) (x 1 - x 0) 0 hfac
    0 4 (by decide) (by decide) (-dd) ?_
  intro i hi j hj hjc
  rcases rows6 i j hi hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Minimality.A50.row_mk3 _ _ _ _ (-dd) 1 dep6 det64
  · exact Minimality.A50.row_mk3 _ _ _ _ (-dd) 1 dep4 det64
  · exact Minimality.A50.row_mk3 _ _ _ _ (-dd) 1 dep4 det43
  · exact Minimality.A50.row_mk3 _ _ _ _ (-dd) 1 dep3 det43
  · exact Minimality.A50.row_mk3 _ _ _ _ (-dd) 1 dep3 det35
  · exact Minimality.A50.row_mk3 _ _ _ _ (-dd) (-1) dep2 det52
  · exact Minimality.A50.row_mk3 _ _ _ _ (-dd) (-1) dep2 det21
  · exact Minimality.A50.row_mk3 _ _ _ _ (-dd) (-1) dep1 det21

/-- `e = q`: edge 35 parallel to `C` (`x5 - x3 = (f - r) C`).  EdgePlane spin at base 16 (A66 1c): threshold between
`max(z1, z2, z5)` and `min(z4, z6, z3)`, contribution `E.(xj - x1 - (zj / z6) C)` (8). -/
private theorem ep_M (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t) (ht1 : t < 1)
    (ha : oblX0 x 4 = 1) (hd : oblX0 x 5 = 1)
    (z6 : ⟪x 5, x 4 - x 0⟫ < ⟪x 6, x 4 - x 0⟫) (z4 : ⟪x 5, x 4 - x 0⟫ < ⟪x 4, x 4 - x 0⟫)
    (z3 : ⟪x 5, x 4 - x 0⟫ < ⟪x 3, x 4 - x 0⟫) (z2 : ⟪x 2, x 4 - x 0⟫ < ⟪x 5, x 4 - x 0⟫)
    (z1 : ⟪x 1, x 4 - x 0⟫ < ⟪x 5, x 4 - x 0⟫)
    (hbq : oblX2 x 4 < oblX2 x 3) (hqe : oblX2 x 3 = oblX2 x 5) : Gen.EdgePlaneAny x := by
  have Tt := M4.type24OfFac F
  have hb : 0 < oblX2 x 4 := Tt.X2_pos (v := 4) (by decide)
  have hc : 0 < oblX6 x 4 := Tt.X6_pos (v := 4) (by decide)
  have hs : 0 < s := hCR.2.2.2.2.1
  have hp := ad1_p F hCR ha hd
  have hM := ad1_M F ha
  have hf5 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  have k7 : 0 < -F.f 7 (x 1) := neg_pos.2 (F.neg 7 1 (by decide))
  have n7M : 0 < ⟪F.N 7, x 4 - x 0⟫ := by
    rw [hM, inner_add_right, real_inner_smul_right, real_inner_smul_right, F.inner_sub 7 2 1,
      F.inner_sub 7 6 1, F.zero 7 2 (by decide), F.zero 7 6 (by decide)]
    linarith only [mul_pos hb k7, mul_pos hc k7, hb, k7, hc]
  have n6M : 0 < ⟪F.N 6, x 4 - x 0⟫ := by
    have f60 : F.f 6 (x 0) < 0 := F.neg 6 0 (by decide)
    have e3 : F.f 6 (x 3) = 0 := F.zero 6 3 (by decide)
    have e3' : ⟪F.N 6, x 3 - x 0⟫ = s * ⟪F.N 6, x 4 - x 0⟫ + t * ⟪F.N 6, x 5 - x 0⟫ := by
      rw [hCR.2.2.2.2.2.2.1, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rw [F.inner_sub, F.inner_sub 6 5 0, F.zero 6 5 (by decide), e3] at e3'
    by_contra h'; push Not at h'
    linarith only [mul_nonneg hs.le (neg_nonneg.2 h'), mul_pos (sub_pos.2 ht1) (neg_pos.2 f60),
      e3', hs, h', ht1, f60]
  have hU : ∀ k ∈ ({5, 6, 7, 8} : Finset (Fin 9)),
      LexPos3 ⟪F.N k, x 4 - x 0⟫ ⟪F.N k, x 1 - x 0⟫ ⟪F.N k, (0 : ℝ³)⟫ := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · refine Or.inr ⟨?_, Or.inl ?_⟩
      · rw [F.inner_sub, f5_obl F 4, ha]; ring
      · rw [F.inner_sub, F.zero 5 1 (by decide)]; linarith
    · exact Or.inl n6M
    · exact Or.inl n7M
    · exact Or.inl (by rw [F.inner_sub, F.zero 8 4 (by decide)]; linarith [F.neg 8 0 (by decide)])
  have hD : ∀ k ∈ ({0, 1, 2, 3, 4} : Finset (Fin 9)),
      LexPos3 (-⟪F.N k, x 4 - x 0⟫) (-⟪F.N k, x 1 - x 0⟫) (-⟪F.N k, (0 : ℝ³)⟫) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (by rw [F.inner_sub, F.zero 0 0 (by decide)]; linarith [F.neg 0 4 (by decide)])
    · exact Or.inl (by rw [F.inner_sub, F.zero 1 0 (by decide)]; linarith [F.neg 1 4 (by decide)])
    · exact Or.inl (by rw [F.inner_sub, F.zero 2 0 (by decide)]; linarith [F.neg 2 4 (by decide)])
    · refine Or.inr ⟨?_, Or.inl ?_⟩
      · rw [F.inner_sub, F.zero 3 4 (by decide), F.zero 3 0 (by decide)]; ring
      · rw [F.inner_sub, F.zero 3 0 (by decide)]; linarith [F.neg 3 1 (by decide)]
    · refine Or.inr ⟨?_, Or.inl ?_⟩
      · rw [F.inner_sub, F.zero 4 4 (by decide), F.zero 4 0 (by decide)]; ring
      · rw [F.inner_sub, F.zero 4 0 (by decide)]; linarith [F.neg 4 1 (by decide)]
  have hfac : ∀ t : Fin 9,
      LexPos3 (if patU t then ⟪F.N t, x 4 - x 0⟫ else -⟪F.N t, x 4 - x 0⟫)
        (if patU t then ⟪F.N t, x 1 - x 0⟫ else -⟪F.N t, x 1 - x 0⟫)
        (if patU t then ⟪F.N t, (0 : ℝ³)⟫ else -⟪F.N t, (0 : ℝ³)⟫) := by
    intro t
    fin_cases t
    · simpa [patU] using hD 0 (by decide)
    · simpa [patU] using hD 1 (by decide)
    · simpa [patU] using hD 2 (by decide)
    · simpa [patU] using hD 3 (by decide)
    · simpa [patU] using hD 4 (by decide)
    · simpa [patU] using hU 5 (by decide)
    · simpa [patU] using hU 6 (by decide)
    · simpa [patU] using hU 7 (by decide)
    · simpa [patU] using hU 8 (by decide)
  have dep6 : LexPos3 (1 * ⟪x 6 - x 5, x 4 - x 0⟫) (1 * ⟪x 6 - x 5, x 1 - x 0⟫)
      (1 * ⟪x 6 - x 5, (0 : ℝ³)⟫) := Or.inl (by rw [inner_sub_left]; linarith)
  have dep4 : LexPos3 (1 * ⟪x 4 - x 5, x 4 - x 0⟫) (1 * ⟪x 4 - x 5, x 1 - x 0⟫)
      (1 * ⟪x 4 - x 5, (0 : ℝ³)⟫) := Or.inl (by rw [inner_sub_left]; linarith)
  have dep3 : LexPos3 (1 * ⟪x 3 - x 5, x 4 - x 0⟫) (1 * ⟪x 3 - x 5, x 1 - x 0⟫)
      (1 * ⟪x 3 - x 5, (0 : ℝ³)⟫) := Or.inl (by rw [inner_sub_left]; linarith)
  have dep2 : LexPos3 (-1 * ⟪x 2 - x 5, x 4 - x 0⟫) (-1 * ⟪x 2 - x 5, x 1 - x 0⟫)
      (-1 * ⟪x 2 - x 5, (0 : ℝ³)⟫) := Or.inl (by rw [inner_sub_left]; linarith)
  have dep1 : LexPos3 (-1 * ⟪x 1 - x 5, x 4 - x 0⟫) (-1 * ⟪x 1 - x 5, x 1 - x 0⟫)
      (-1 * ⟪x 1 - x 5, (0 : ℝ³)⟫) := Or.inl (by rw [inner_sub_left]; linarith)
  -- rises against the base `C = x6 - x1`; `σ = -[A,B,C]`
  have hdd0 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) :=
    mul_self_pos.2 (det3_e026_ne F)
  generalize hD0 : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = dd at hdd0
  have hC : x 6 - x 1 = (0 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (1 : ℝ) • (x 6 - x 1) := by module
  have hMc : x 4 - x 0 = (0 : ℝ) • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) + oblX6 x 4 • (x 6 - x 1) := by
    rw [hM]; module
  have hm : x 1 - x 0 = (-1 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by module
  have h0 : (0 : ℝ³) = (0 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by simp
  have c5 := coord_eq F 5
  have c4 := coord_eq F 4
  have c3 := coord_eq F 3
  rw [hd] at c5; rw [ha] at c4; rw [hp] at c3
  have E46 : x 4 - x 6 = (1 : ℝ) • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) + (oblX6 x 4 - 1) • (x 6 - x 1) := by
    rw [show x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) by abel, c4]; module
  have E43 : x 3 - x 4 = (0 : ℝ) • (x 0 - x 1) + (oblX2 x 3 - oblX2 x 4) • (x 2 - x 1) +
      (oblX6 x 3 - oblX6 x 4) • (x 6 - x 1) := by
    rw [show x 3 - x 4 = (x 3 - x 1) - (x 4 - x 1) by abel, c3, c4]; module
  have E35 : x 5 - x 3 = (0 : ℝ) • (x 0 - x 1) + (oblX2 x 5 - oblX2 x 3) • (x 2 - x 1) +
      (oblX6 x 5 - oblX6 x 3) • (x 6 - x 1) := by
    rw [show x 5 - x 3 = (x 5 - x 1) - (x 3 - x 1) by abel, c3, c5]; module
  have E52 : x 2 - x 5 = (-1 : ℝ) • (x 0 - x 1) + (1 - oblX2 x 5) • (x 2 - x 1) + (-oblX6 x 5) • (x 6 - x 1) := by
    rw [show x 2 - x 5 = (x 2 - x 1) - (x 5 - x 1) by abel, c5]; module
  have E21 : x 1 - x 2 = (0 : ℝ) • (x 0 - x 1) + (-1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by module
  have det64 : LexPos3 (-dd * 1 * det3 (x 4 - x 6) (x 6 - x 1) (x 4 - x 0))
      (-dd * 1 * det3 (x 4 - x 6) (x 6 - x 1) (x 1 - x 0))
      (-dd * 1 * det3 (x 4 - x 6) (x 6 - x 1) (0 : ℝ³)) := by
    refine Or.inl ?_
    rw [det3_cc E46 hC hMc, hD0]
    linarith only [mul_pos hb hdd0, hb, hdd0]
  have det43 : LexPos3 (-dd * 1 * det3 (x 3 - x 4) (x 6 - x 1) (x 4 - x 0))
      (-dd * 1 * det3 (x 3 - x 4) (x 6 - x 1) (x 1 - x 0))
      (-dd * 1 * det3 (x 3 - x 4) (x 6 - x 1) (0 : ℝ³)) := by
    refine Or.inr ⟨?_, Or.inl ?_⟩
    · rw [det3_cc E43 hC hMc, hD0]; ring
    · rw [det3_cc E43 hC hm, hD0]
      linarith only [mul_pos (sub_pos.2 hbq) hdd0, hbq, hdd0]
  have det52 : LexPos3 (-dd * -1 * det3 (x 2 - x 5) (x 6 - x 1) (x 4 - x 0))
      (-dd * -1 * det3 (x 2 - x 5) (x 6 - x 1) (x 1 - x 0))
      (-dd * -1 * det3 (x 2 - x 5) (x 6 - x 1) (0 : ℝ³)) := by
    refine Or.inl ?_
    rw [det3_cc E52 hC hMc, hD0]
    linarith only [mul_pos hb hdd0, hb, hdd0]
  have det21 : LexPos3 (-dd * -1 * det3 (x 1 - x 2) (x 6 - x 1) (x 4 - x 0))
      (-dd * -1 * det3 (x 1 - x 2) (x 6 - x 1) (x 1 - x 0))
      (-dd * -1 * det3 (x 1 - x 2) (x 6 - x 1) (0 : ℝ³)) := by
    refine Or.inr ⟨?_, Or.inl ?_⟩
    · rw [det3_cc E21 hC hMc, hD0]; ring
    · rw [det3_cc E21 hC hm, hD0]
      linarith only [hdd0]
  have hpar : x 5 - x 3 = (oblX6 x 5 - oblX6 x 3) • (x 6 - x 1) := by rw [E35, ← hqe]; module
  refine Minimality.Split.EV.epAny_of_lex3Ex F (Minimality.H24.SAT.inj_of_fac F) (by decide) (by norm_num)
    rimM rimM_inj patU rimM_patU (x 4 - x 0) (x 1 - x 0) 0 hfac
    0 4 (by decide) (by decide) (-dd) 3 (Or.inl (by decide)) (oblX6 x 5 - oblX6 x 3) hpar ?_
  intro i hi hii j hj hjc
  rcases rows6' i j hi hii hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Minimality.A50.row_mk3 _ _ _ _ (-dd) 1 dep6 det64
  · exact Minimality.A50.row_mk3 _ _ _ _ (-dd) 1 dep4 det64
  · exact Minimality.A50.row_mk3 _ _ _ _ (-dd) 1 dep4 det43
  · exact Minimality.A50.row_mk3 _ _ _ _ (-dd) 1 dep3 det43
  · exact Minimality.A50.row_mk3 _ _ _ _ (-dd) (-1) dep2 det52
  · exact Minimality.A50.row_mk3 _ _ _ _ (-dd) (-1) dep2 det21
  · exact Minimality.A50.row_mk3 _ _ _ _ (-dd) (-1) dep1 det21

/-! ## (1) The simultaneous tie `SimTieAD1Res` -/

/-- Gram signs: `M.A <= 0`, `N.A <= 0` (OB1, `M = b B + c C`, `N = e B + f C`). -/
private theorem ad1_MA (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (ha : oblX0 x 4 = 1) : ⟪x 4 - x 0, x 0 - x 1⟫ ≤ 0 := by
  obtain ⟨o1, o2, -⟩ := hCR.1
  have Tt := M4.type24OfFac F
  have hb : 0 < oblX2 x 4 := Tt.X2_pos (v := 4) (by decide)
  have hc : 0 < oblX6 x 4 := Tt.X6_pos (v := 4) (by decide)
  have h1 : ⟪x 2 - x 1, x 0 - x 1⟫ ≤ 0 := by rw [real_inner_comm]; exact o1
  have h2 : ⟪x 6 - x 1, x 0 - x 1⟫ ≤ 0 := by rw [real_inner_comm]; exact o2
  rw [ad1_M F ha, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  linarith only [mul_nonneg hb.le (neg_nonneg.2 h1), mul_nonneg hc.le (neg_nonneg.2 h2), hb, h1,
    hc, h2]

private theorem ad1_NA (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hd : oblX0 x 5 = 1) : ⟪x 5 - x 0, x 0 - x 1⟫ ≤ 0 := by
  obtain ⟨o1, o2, -⟩ := hCR.1
  have Tt := M4.type24OfFac F
  have hb : 0 < oblX2 x 5 := Tt.X2_pos (v := 5) (by decide)
  have hc : 0 < oblX6 x 5 := Tt.X6_pos (v := 5) (by decide)
  have h1 : ⟪x 2 - x 1, x 0 - x 1⟫ ≤ 0 := by rw [real_inner_comm]; exact o1
  have h2 : ⟪x 6 - x 1, x 0 - x 1⟫ ≤ 0 := by rw [real_inner_comm]; exact o2
  rw [ad1_N F hd, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  nlinarith [mul_nonneg hb.le (neg_nonneg.2 h1), mul_nonneg hc.le (neg_nonneg.2 h2)]

/-- `a = d = 1` with both ties: the frame data. -/
private theorem ad1_both (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hs1 : s < 1) (ht1 : t < 1)
    (ha : oblX0 x 4 = 1) (hd : oblX0 x 5 = 1)
    (h4 : ⟪x 4, Tv x⟫ = ⟪x 2, Tv x⟫) (h5 : ⟪x 5, Tv x⟫ = ⟪x 2, Tv x⟫) :
    ∃ (Ap : ℝ³) (u v : ℝ), ⟪Ap, x 2 - x 1⟫ = 0 ∧ ⟪Ap, x 6 - x 1⟫ = 0 ∧
      x 0 - x 1 = Ap + u • (x 2 - x 1) + v • (x 6 - x 1) ∧
      u + v + oblX2 x 4 + oblX6 x 4 = 1 ∧ u + v + oblX2 x 5 + oblX6 x 5 = 1 ∧
      x 4 - x 6 = Ap + (u + oblX2 x 4) • (x 2 - x 6) ∧
      x 5 - x 2 = Ap + (u + oblX2 x 5 - 1) • (x 2 - x 6) ∧
      ⟪Ap, x 5 - x 0⟫ = 0 ∧ ⟪Ap, x 4 - x 0⟫ = 0 ∧ ⟪Ap, x 2 - x 6⟫ = 0 := by
  obtain ⟨Ap, u, v, hApB, hApC, hA⟩ := ad1_decomp F ha hd
  have hH := ad1_H_pos F hCR hq hr hR hs1 ht1 ha hd
  have huv4 := ad1_huv F ha hd hApB hApC hA hH 4 ha h4
  have huv5 := ad1_huv F ha hd hApB hApC hA hH 5 hd h5
  refine ⟨Ap, u, v, hApB, hApC, hA, huv4, huv5, ad1_e46 F ha hA huv4, ad1_e52 F hd hA huv5, ?_, ?_, ?_⟩
  · rw [ad1_N F hd, inner_add_right, real_inner_smul_right, real_inner_smul_right, hApB, hApC]; ring
  · rw [ad1_M F ha, inner_add_right, real_inner_smul_right, real_inner_smul_right, hApB, hApC]; ring
  · rw [show x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) by abel, inner_sub_right, hApB, hApC]; ring

/-- The scalar core of `not_both_flat`. -/
private theorem flat_alg (b v w X Y ab ac bc : ℝ) (hb : 0 < b) (hv : 0 < -v) (hw : 0 < w) (hw1 : w ≤ 1)
    (hX : 0 < X) (hab : ab ≤ 0) (hac : ac ≤ 0) (hbc : bc ≤ 0)
    (gAB : ab = -b * X + v * bc) (gAC : ac = -b * bc + v * Y)
    (r2 : 0 ≤ b * ab + (1 - v) * ac + w * (b * X + (1 - v) * bc))
    (r5 : 0 ≤ (1 + b) * ab + (-v) * ac + w * ((1 + b) * bc + (-v) * Y)) : False := by
  have e1 : w * ab = w * (-b * X + v * bc) := by rw [gAB]
  have e2 : w * ac = w * (-b * bc + v * Y) := by rw [gAC]
  have R2 : 0 ≤ -b * (-ab) - (1 - v) * (-ac) + w * ((-ab) - (-bc)) := by linarith only [r2, e1]
  have R5 : 0 ≤ -(1 + b) * (-ab) - (-v) * (-ac) + w * ((-ac) - (-bc)) := by linarith only [r5, e2]
  have hi : 0 ≤ -ab := by linarith
  have hj : 0 ≤ -ac := by linarith
  have hk : 0 ≤ -bc := by linarith
  have hsum : b * (-ab) + (-v) * (-ac) + w * (-bc) ≤ 0 := by
    nlinarith only [R2, R5, mul_nonneg (sub_nonneg.2 hw1) (add_nonneg hi hj), r2, r5, e1, e2, hw1,
      hi, hj]
  have t1 := mul_nonneg hb.le hi
  have t2 := mul_nonneg hv.le hj
  have t3 := mul_nonneg hw.le hk
  have i0 : -ab = 0 := by
    have : b * (-ab) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hb.ne'
  have k0 : -bc = 0 := by
    have : w * (-bc) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hw.ne'
  have hvb : v * bc = 0 := by rw [show bc = 0 by linarith]; ring
  linarith only [mul_pos hb hX, gAB, i0, hvb, hb, hX]

/-- `b = f = 0` of the hole-row identities. -/
private theorem not_both_flat (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hs1 : s < 1) (ht1 : t < 1)
    (ha : oblX0 x 4 = 1) (hd : oblX0 x 5 = 1)
    (h4 : ⟪x 4, Tv x⟫ = ⟪x 2, Tv x⟫) (h5 : ⟪x 5, Tv x⟫ = ⟪x 2, Tv x⟫)
    (hb : ⟪x 4 - x 6, x 2 - x 6⟫ = 0) (hf : ⟪x 5 - x 2, x 2 - x 6⟫ = 0) : False := by
  obtain ⟨Ap, u, v, hApB, hApC, hA, huv4, huv5, e46, e52, -, -, hApD⟩ :=
    ad1_both F hCR hq hr hR hs1 ht1 ha hd h4 h5
  obtain ⟨w, hw, hw1, r2, r5⟩ := holeRows_MN F hCR hq hr ha hd
  obtain ⟨o1, o2, o3⟩ := hCR.1
  have Tt := M4.type24OfFac F
  have hb' : 0 < oblX2 x 4 := Tt.X2_pos (v := 4) (by decide)
  have hf' : 0 < oblX6 x 5 := Tt.X6_pos (v := 5) (by decide)
  have hDpos : 0 < ⟪x 2 - x 6, x 2 - x 6⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 ((H24.SAT.inj_of_fac F).ne (by decide)))
  have hBB : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 ((H24.SAT.inj_of_fac F).ne (by decide)))
  rw [e46, inner_add_left, real_inner_smul_left, hApD] at hb
  rw [e52, inner_add_left, real_inner_smul_left, hApD] at hf
  have hub : u + oblX2 x 4 = 0 := by
    have : (u + oblX2 x 4) * ⟪x 2 - x 6, x 2 - x 6⟫ = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hDpos.ne'
  have hue : u + oblX2 x 5 - 1 = 0 := by
    have : (u + oblX2 x 5 - 1) * ⟪x 2 - x 6, x 2 - x 6⟫ = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hDpos.ne'
  have gAB : ⟪x 0 - x 1, x 2 - x 1⟫ =
      -oblX2 x 4 * ⟪x 2 - x 1, x 2 - x 1⟫ + v * ⟪x 2 - x 1, x 6 - x 1⟫ := by
    have h : u = -oblX2 x 4 := by linarith
    conv_lhs => rw [hA]
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, hApB,
      real_inner_comm (x 2 - x 1) (x 6 - x 1), h]; ring
  have gAC : ⟪x 0 - x 1, x 6 - x 1⟫ =
      -oblX2 x 4 * ⟪x 2 - x 1, x 6 - x 1⟫ + v * ⟪x 6 - x 1, x 6 - x 1⟫ := by
    have h : u = -oblX2 x 4 := by linarith
    conv_lhs => rw [hA]
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, hApC, h]; ring
  have hee : oblX2 x 5 = 1 + oblX2 x 4 := by linarith
  have hcc : oblX6 x 4 = 1 - v := by linarith
  have hff : oblX6 x 5 = -v := by linarith
  rw [ad1_M F ha] at r2
  rw [ad1_N F hd] at r5
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at r2 r5
  have hab : ⟪x 2 - x 1, x 0 - x 1⟫ = ⟪x 0 - x 1, x 2 - x 1⟫ := real_inner_comm _ _
  have hac : ⟪x 6 - x 1, x 0 - x 1⟫ = ⟪x 0 - x 1, x 6 - x 1⟫ := real_inner_comm _ _
  have hbc : ⟪x 6 - x 1, x 2 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫ := real_inner_comm _ _
  simp only [hab, hac, hbc, hcc] at r2
  simp only [hab, hac, hee, hff] at r5
  exact flat_alg (oblX2 x 4) v w _ _ _ _ _ hb' (by rw [← hff]; exact hf') hw hw1 hBB o1 o2 o3 gAB gAC
    (by linarith only [r2, r5]) (by linarith only [r5, r2])

/-- Facet `235` at `p = d = 1`: `(e - q) k = (r - f) n6C`. -/
private theorem ad1_J6 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (ha : oblX0 x 4 = 1) (hd : oblX0 x 5 = 1) :
    (oblX2 x 5 - oblX2 x 3) * (-F.f 6 (x 1)) = (oblX6 x 3 - oblX6 x 5) * ⟪F.N 6, x 6 - x 1⟫ := by
  have hp := ad1_p F hCR ha hd
  have c3 := coord_eq F 3
  have c5 := coord_eq F 5
  rw [hp] at c3; rw [hd] at c5
  have e3 := congrArg (fun y => ⟪F.N 6, y⟫) c3
  have e5 := congrArg (fun y => ⟪F.N 6, y⟫) c5
  simp only [inner_add_right, real_inner_smul_right] at e3 e5
  rw [F.inner_sub 6 3 1, F.inner_sub 6 2 1, F.zero 6 3 (by decide), F.zero 6 2 (by decide)] at e3
  rw [F.inner_sub 6 5 1, F.inner_sub 6 2 1, F.zero 6 5 (by decide), F.zero 6 2 (by decide)] at e5
  linear_combination e3 - e5

/-- `r - f > 0` from `c - f = e - b > 0`. -/
private theorem ad1_rf (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hcb : oblX6 x 4 = oblX2 x 5 + oblX6 x 5 - oblX2 x 4) (heb : oblX2 x 4 < oblX2 x 5) :
    oblX6 x 5 < oblX6 x 3 := by
  have Tt := M4.type24OfFac F
  have hf : 0 < oblX6 x 5 := Tt.X6_pos (v := 5) (by decide)
  have hs : 0 < s := hCR.2.2.2.2.1
  have hst : 0 < s + t - 1 := TailHinge.s_add_t_gt_one F hCR.2.2.2.2.2.2.1
  have hq := (ad1_quad F hCR).2
  rw [hq, hcb]
  linarith only [mul_pos hs (sub_pos.2 heb), mul_pos hst hf, hs, heb, hst, hf]

/-- `e - b > 0` (`c e > b f` at `Qs = 0`). -/
private theorem ad1_eb (F : S0xFac 9 s0x_S24 x) (ha : oblX0 x 4 = 1) (hd : oblX0 x 5 = 1)
    (hcb : oblX6 x 4 = oblX2 x 5 + oblX6 x 5 - oblX2 x 4) : oblX2 x 4 < oblX2 x 5 := by
  have Tt := M4.type24OfFac F
  have he : 0 < oblX2 x 5 := Tt.X2_pos (v := 5) (by decide)
  have hf : 0 < oblX6 x 5 := Tt.X6_pos (v := 5) (by decide)
  have hQ : AxM.Qs x = 0 := by unfold AxM.Qs; rw [ha, hd]; ring
  have hΔ := ceBf_gt_Qs F
  rw [hQ, hcb] at hΔ
  by_contra h; push Not at h
  nlinarith [mul_nonneg (sub_nonneg.2 h) (add_pos he hf).le]

/-- `b0 > 0` (A65 2e): view `N`. -/
private theorem simTie_b0pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hJ : 0 ≤ A59.J8 F)
    (hs1 : s < 1) (ht1 : t < 1) (ha : oblX0 x 4 = 1) (hd : oblX0 x 5 = 1)
    (h4 : ⟪x 4, Tv x⟫ = ⟪x 2, Tv x⟫) (h5 : ⟪x 5, Tv x⟫ = ⟪x 2, Tv x⟫)
    (hb : 0 < ⟪x 4 - x 6, x 2 - x 6⟫) (hf : ⟪x 5 - x 2, x 2 - x 6⟫ ≤ 0) :
    Gen.SplitAny F ∨ Gen.LexAny F ∨ Gen.EdgePlaneAny x := by
  obtain ⟨Ap, u, v, hApB, hApC, hA, huv4, huv5, e46, e52, hApN, hApM, hApD⟩ :=
    ad1_both F hCR hq hr hR hs1 ht1 ha hd h4 h5
  have hν : 0 < nu x := A46b.nu_pos F hCR hq hr hR (HB.hB_of_core hCR hq hr).2
  obtain ⟨w, hw, hw1, r2, r5⟩ := holeRows_MN F hCR hq hr ha hd
  have Tt := M4.type24OfFac F
  have hb' : 0 < oblX2 x 4 := Tt.X2_pos (v := 4) (by decide)
  have he' : 0 < oblX2 x 5 := Tt.X2_pos (v := 5) (by decide)
  have hf' : 0 < oblX6 x 5 := Tt.X6_pos (v := 5) (by decide)
  have hDpos : 0 < ⟪x 2 - x 6, x 2 - x 6⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 ((H24.SAT.inj_of_fac F).ne (by decide)))
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have hst : 0 < s + t - 1 := TailHinge.s_add_t_gt_one F hCR.2.2.2.2.2.2.1
  have hx3 := hCR.2.2.2.2.2.2.1
  have hp := ad1_p F hCR ha hd
  rw [e46, inner_add_left, real_inner_smul_left, hApD] at hb
  rw [e52, inner_add_left, real_inner_smul_left, hApD] at hf
  have hb0 : 0 < u + oblX2 x 4 := by
    by_contra h; push Not at h; linarith [mul_nonneg (neg_nonneg.2 h) hDpos.le]
  have hf0 : u + oblX2 x 5 - 1 ≤ 0 := by
    by_contra h; push Not at h; linarith [mul_pos h hDpos]
  have hcb : oblX6 x 4 = oblX2 x 5 + oblX6 x 5 - oblX2 x 4 := by linarith
  have heb := ad1_eb F ha hd hcb
  have hDN : ⟪x 2 - x 6, x 5 - x 0⟫ = nu x := real_inner_comm (x 5 - x 0) (x 2 - x 6)
  have d46 : ⟪x 4 - x 6, x 5 - x 0⟫ = (u + oblX2 x 4) * nu x := by
    rw [e46, inner_add_left, real_inner_smul_left, hApN, hDN]; ring
  have d52 : ⟪x 5 - x 2, x 5 - x 0⟫ = (u + oblX2 x 5 - 1) * nu x := by
    rw [e52, inner_add_left, real_inner_smul_left, hApN, hDN]; ring
  have hNA := ad1_NA F hCR hd
  have hCN : 0 ≤ ⟪x 6 - x 1, x 5 - x 0⟫ := by
    have h := r5
    rw [inner_add_right, real_inner_smul_right] at h
    have c1 : ⟪x 5 - x 0, x 0 - x 1⟫ = ⟪x 0 - x 1, x 5 - x 0⟫ := real_inner_comm _ _
    have c2 : ⟪x 6 - x 1, x 5 - x 0⟫ = ⟪x 5 - x 0, x 6 - x 1⟫ := real_inner_comm _ _
    by_contra h'; push Not at h'
    rw [c2] at h'
    linarith [mul_pos hw (neg_pos.2 h')]
  have c1 : ⟪x 5 - x 0, x 0 - x 1⟫ = ⟪x 0 - x 1, x 5 - x 0⟫ := real_inner_comm _ _
  have h3 : ⟪x 3 - x 0, x 5 - x 0⟫ = s * ⟪x 4 - x 0, x 5 - x 0⟫ + t * ⟪x 5 - x 0, x 5 - x 0⟫ := by
    rw [hx3, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have d26 := hDN
  simp only [inner_sub_left] at d46 d52 d26 hCN c1 h3 hNA
  have hz6 : ⟪x 6, x 5 - x 0⟫ < ⟪x 4, x 5 - x 0⟫ := by linarith [mul_pos hb0 hν]
  have hz5 : ⟪x 4, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫ := by linarith [mul_pos (sub_pos.2 heb) hν]
  have hz2 : ⟪x 4, x 5 - x 0⟫ < ⟪x 2, x 5 - x 0⟫ := by
    have h1b : 0 < 1 - (u + oblX2 x 4) := by linarith
    linarith [mul_pos h1b hν]
  have hz1 : ⟪x 1, x 5 - x 0⟫ < ⟪x 4, x 5 - x 0⟫ := by linarith [mul_pos hb0 hν]
  have hm : 0 < ⟪x 4, x 5 - x 0⟫ - ⟪x 0, x 5 - x 0⟫ := by linarith [mul_pos hb0 hν]
  have hz3 : ⟪x 4, x 5 - x 0⟫ < ⟪x 3, x 5 - x 0⟫ := by
    linarith [mul_pos hst hm, mul_pos ht (sub_pos.2 hz5)]
  have hfr := ad1_rf F hCR hcb heb
  have hrc : oblX6 x 3 ≤ oblX6 x 4 := by
    have nk := A585.nk_id F
    have aq := A585.aqbp_pos F
    rw [ha, hp] at nk aq
    have k8 : 0 < -F.f 8 (x 1) := neg_pos.2 (F.neg 8 1 (by decide))
    have n8B : 0 ≤ ⟪F.N 8, x 2 - x 1⟫ :=
      not_lt.1 (fun h => absurd ((A59.j8_neg_iff F).2 h) (not_lt.2 hJ))
    by_contra h; push Not at h
    linarith only [mul_nonneg aq.le n8B, mul_pos (sub_pos.2 h) k8, nk, aq, n8B, h, k8]
  rcases hrc.lt_or_eq with h | h
  · exact Or.inl (split_N F hCR hJ ha hd hz2 hz5 hz3 hz6 hz1 hfr h)
  · exact Or.inr (Or.inr (ep_N F hCR hJ ha hd hz2 hz5 hz3 hz6 hz1 hfr h))

/-- `f0 > 0` (mirror of `simTie_b0pos`): view `M`. -/
private theorem simTie_f0pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hJ' : 0 ≤ A59.J8 (Sym.sym24 F))
    (hs1 : s < 1) (ht1 : t < 1) (ha : oblX0 x 4 = 1) (hd : oblX0 x 5 = 1)
    (h4 : ⟪x 4, Tv x⟫ = ⟪x 2, Tv x⟫) (h5 : ⟪x 5, Tv x⟫ = ⟪x 2, Tv x⟫)
    (hb : 0 ≤ ⟪x 4 - x 6, x 2 - x 6⟫) (hf : ⟪x 5 - x 2, x 2 - x 6⟫ < 0) :
    Gen.SplitAny F ∨ Gen.LexAny F ∨ Gen.EdgePlaneAny x := by
  obtain ⟨Ap, u, v, hApB, hApC, hA, huv4, huv5, e46, e52, hApN, hApM, hApD⟩ :=
    ad1_both F hCR hq hr hR hs1 ht1 ha hd h4 h5
  have hρ : 0 < rho x := A46b.rho_pos F hCR hq hr hR (HB.hB_of_core hCR hq hr).1
  obtain ⟨w, hw, hw1, r2, r5⟩ := holeRows_MN F hCR hq hr ha hd
  have Tt := M4.type24OfFac F
  have hb' : 0 < oblX2 x 4 := Tt.X2_pos (v := 4) (by decide)
  have he' : 0 < oblX2 x 5 := Tt.X2_pos (v := 5) (by decide)
  have hf' : 0 < oblX6 x 5 := Tt.X6_pos (v := 5) (by decide)
  have hDpos : 0 < ⟪x 2 - x 6, x 2 - x 6⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 ((H24.SAT.inj_of_fac F).ne (by decide)))
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have hst : 0 < s + t - 1 := TailHinge.s_add_t_gt_one F hCR.2.2.2.2.2.2.1
  have hx3 := hCR.2.2.2.2.2.2.1
  have hp := ad1_p F hCR ha hd
  rw [e46, inner_add_left, real_inner_smul_left, hApD] at hb
  rw [e52, inner_add_left, real_inner_smul_left, hApD] at hf
  have hb0 : 0 ≤ u + oblX2 x 4 := by
    by_contra h; push Not at h; linarith [mul_pos (neg_pos.2 h) hDpos]
  have hf0 : u + oblX2 x 5 - 1 < 0 := by
    by_contra h; push Not at h; linarith [mul_nonneg h hDpos.le]
  have hcb : oblX6 x 4 = oblX2 x 5 + oblX6 x 5 - oblX2 x 4 := by linarith
  have heb := ad1_eb F ha hd hcb
  have hDM : ⟪x 2 - x 6, x 4 - x 0⟫ = -rho x := by
    unfold rho; rw [neg_neg]; exact real_inner_comm (x 4 - x 0) (x 2 - x 6)
  have d46 : ⟪x 4 - x 6, x 4 - x 0⟫ = (u + oblX2 x 4) * (-rho x) := by
    rw [e46, inner_add_left, real_inner_smul_left, hApM, hDM]; ring
  have d52 : ⟪x 5 - x 2, x 4 - x 0⟫ = (u + oblX2 x 5 - 1) * (-rho x) := by
    rw [e52, inner_add_left, real_inner_smul_left, hApM, hDM]; ring
  have hMA := ad1_MA F hCR ha
  have hBM : 0 ≤ ⟪x 2 - x 1, x 4 - x 0⟫ := by
    have h := r2
    rw [inner_add_right, real_inner_smul_right] at h
    have c1 : ⟪x 4 - x 0, x 0 - x 1⟫ = ⟪x 0 - x 1, x 4 - x 0⟫ := real_inner_comm _ _
    have c2 : ⟪x 2 - x 1, x 4 - x 0⟫ = ⟪x 4 - x 0, x 2 - x 1⟫ := real_inner_comm _ _
    by_contra h'; push Not at h'
    rw [c2] at h'
    linarith [mul_pos hw (neg_pos.2 h')]
  have c1 : ⟪x 4 - x 0, x 0 - x 1⟫ = ⟪x 0 - x 1, x 4 - x 0⟫ := real_inner_comm _ _
  have h3 : ⟪x 3 - x 0, x 4 - x 0⟫ = s * ⟪x 4 - x 0, x 4 - x 0⟫ + t * ⟪x 5 - x 0, x 4 - x 0⟫ := by
    rw [hx3, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have d26 := hDM
  simp only [inner_sub_left] at d46 d52 d26 hBM c1 h3 hMA
  have hz2 : ⟪x 2, x 4 - x 0⟫ < ⟪x 5, x 4 - x 0⟫ := by linarith only [mul_pos (neg_pos.2 hf0) hρ, d52, hf0, hρ]
  have hz4 : ⟪x 5, x 4 - x 0⟫ < ⟪x 4, x 4 - x 0⟫ := by linarith [mul_pos (sub_pos.2 heb) hρ]
  have hz6 : ⟪x 5, x 4 - x 0⟫ < ⟪x 6, x 4 - x 0⟫ := by
    have : 0 < u + oblX2 x 5 := by linarith
    linarith [mul_pos this hρ]
  have hz1 : ⟪x 1, x 4 - x 0⟫ < ⟪x 5, x 4 - x 0⟫ := by linarith [mul_pos (neg_pos.2 hf0) hρ]
  have hm : 0 < ⟪x 5, x 4 - x 0⟫ - ⟪x 0, x 4 - x 0⟫ := by linarith [mul_pos (neg_pos.2 hf0) hρ]
  have hz3 : ⟪x 5, x 4 - x 0⟫ < ⟪x 3, x 4 - x 0⟫ := by
    linarith [mul_pos hst hm, mul_pos hs (sub_pos.2 hz4)]
  have hq' := (ad1_quad F hCR).1
  have hbq : oblX2 x 4 < oblX2 x 3 := by
    rw [hq']; linarith [mul_pos ht (sub_pos.2 heb), mul_pos hst hb']
  have hfr := ad1_rf F hCR hcb heb
  have hqe : oblX2 x 3 ≤ oblX2 x 5 := by
    have j6 := ad1_J6 F hCR ha hd
    have k6 : 0 < -F.f 6 (x 1) := neg_pos.2 (F.neg 6 1 (by decide))
    have n6C : 0 ≤ ⟪F.N 6, x 6 - x 1⟫ := by
      have h := (A59.j8_neg_iff (Sym.sym24 F)).not.1 (not_lt.2 hJ')
      exact not_lt.1 h
    by_contra h; push Not at h
    linarith only [mul_nonneg (sub_pos.2 hfr).le n6C, mul_pos (sub_pos.2 h) k6, j6, hfr, n6C, h,
      k6]
  rcases hqe.lt_or_eq with h | h
  · exact Or.inl (split_M F hCR ht1 ha hd hz6 hz4 hz3 hz2 hz1 hbq h)
  · exact Or.inr (Or.inr (ep_M F hCR ht1 ha hd hz6 hz4 hz3 hz2 hz1 hbq h))

/-- **(1)** `A65.SimTieAD1Res`. -/
theorem simTieAD1Res : SimTieAD1Res := by
  intro x F s t hCR hq hr hR hJ hJ' hs1 ht1 ha hd h4 h5 hb hf
  rcases hb.lt_or_eq with hb' | hb'
  · exact simTie_b0pos F hCR hq hr hR hJ hs1 ht1 ha hd h4 h5 hb' hf
  rcases hf.lt_or_eq with hf' | hf'
  · exact simTie_f0pos F hCR hq hr hR hJ' hs1 ht1 ha hd h4 h5 hb hf'
  · exact (not_both_flat F hCR hq hr hR hs1 ht1 ha hd h4 h5 hb'.symm hf').elim

/-! ## (2) The single equality `SingleEq` -/

/-- `1 < u + v + b_w + c_w` from `z_w > H` at `T`. -/
private theorem ad1_delta (F : S0xFac 9 s0x_S24 x) {Ap : ℝ³} {u v : ℝ} (ha : oblX0 x 4 = 1) (hd : oblX0 x 5 = 1)
    (hApB : ⟪Ap, x 2 - x 1⟫ = 0) (hApC : ⟪Ap, x 6 - x 1⟫ = 0)
    (hA : x 0 - x 1 = Ap + u • (x 2 - x 1) + v • (x 6 - x 1))
    (hH : ⟪x 1, Tv x⟫ < ⟪x 2, Tv x⟫) (w : Fin 7) (hw : oblX0 x w = 1)
    (hh : ⟪x 2, Tv x⟫ < ⟪x w, Tv x⟫) : 1 < u + v + oblX2 x w + oblX6 x w := by
  have z26 := T_z26 (x := x)
  have z6H : ⟪x 6 - x 1, Tv x⟫ = ⟪x 2 - x 1, Tv x⟫ := by rw [inner_sub_left, inner_sub_left, z26]
  have hApT : ⟪Ap, Tv x⟫ = 0 := by
    rw [ad1_T F ha hd, inner_add_right, real_inner_smul_right, real_inner_smul_right, hApB, hApC]; ring
  have hZ0 : ⟪x 0 - x 1, Tv x⟫ = (u + v) * ⟪x 2 - x 1, Tv x⟫ := by
    rw [hA, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, z6H, hApT]; ring
  have d := dep_obl F w (Tv x)
  rw [z6H, hw, hZ0] at d
  have hH' : 0 < ⟪x 2 - x 1, Tv x⟫ := by rw [inner_sub_left]; linarith
  have e : ⟪x 2 - x 1, Tv x⟫ < ⟪x w - x 1, Tv x⟫ := by rw [inner_sub_left, inner_sub_left]; linarith
  by_contra h; push Not at h
  linarith only [mul_nonneg (sub_nonneg.2 h) hH'.le, d, e, h, hH']

/-- Scalar core of `f0 > 0` (reflected edge `M`). -/
private theorem f0_alg (b v e f w X Y ab ac bc : ℝ) (hb : 0 < b) (hf : 0 < f) (hX : 0 < X) (hY : 0 < Y)
    (hw : 0 < w) (hw1 : w ≤ 1) (hab : ab ≤ 0) (hac : ac ≤ 0) (hbc : bc ≤ 0)
    (gAB : ab = -b * X + v * bc) (gAC : ac = -b * bc + v * Y) (hδ : 1 + b - v - f < e)
    (r2 : 0 ≤ b * ab + (1 - v) * ac + w * (b * X + (1 - v) * bc))
    (r5 : 0 ≤ e * ab + f * ac + w * (e * bc + f * Y)) : 0 < f + v := by
  obtain ⟨i, rfl⟩ : ∃ i, ab = -i := ⟨-ab, by ring⟩
  obtain ⟨j, rfl⟩ : ∃ j, ac = -j := ⟨-ac, by ring⟩
  obtain ⟨k, rfl⟩ : ∃ k, bc = -k := ⟨-bc, by ring⟩
  have hi : 0 ≤ i := by linarith
  have hj : 0 ≤ j := by linarith
  have hk : 0 ≤ k := by linarith
  by_contra h; push Not at h
  have eM : w * (b * X) = w * (i - v * k) := by congr 1; linarith
  have rowM : 0 ≤ -b * i - (1 - v) * j + w * (i - k) := by linarith only [r2, eM]
  have s1 : f * Y ≤ j + b * k := by linarith only [mul_nonneg (by linarith : 0 ≤ -f - v) hY.le, h, gAC, hY]
  have he1 : 1 + b < e := by linarith
  have s2 : e * i + f * j ≤ w * j := by
    linarith only [r5, mul_le_mul_of_nonneg_left s1 hw.le,
      mul_nonneg (mul_nonneg hw.le (by linarith : 0 ≤ e - b)) hk, s1, hw, hδ, h, hk]
  have s3 : i ≤ j := by
    linarith only [mul_nonneg (by linarith : 0 ≤ e - 1) hi, mul_nonneg hf.le hj,
      mul_nonneg (sub_nonneg.2 hw1) hj, hb, hδ, h, s2, hi, hf, hj, hw1]
  rcases hj.eq_or_lt with hj0 | hjp
  · have hi0 : i = 0 := by linarith
    have hk0 : k = 0 := by nlinarith only [mul_nonneg hw.le hk, hbc, hac, r2, eM, hb, hab, hf, hw, s3, hj0, h]
    subst hi0 hk0
    linarith only [mul_pos hb hX, gAB, hb, hX]
  · linarith only [mul_pos (by linarith : 0 < -v) hjp, mul_nonneg hw.le hk, mul_nonneg (sub_nonneg.2 hw1) hi, mul_nonneg hb.le hi, hf, h, r2, eM, s3, hjp, hw, hk, hw1, hi, hb]

/-- Scalar core of `b0 > 0` (reflected edge `N`). -/
private theorem b0_alg (u v b c e f w X Y ab ac bc : ℝ) (hb : 0 < b) (hf : 0 < f) (hX : 0 < X)
    (he : 0 < e) (hw : 0 < w) (hw1 : w ≤ 1) (hab : ab ≤ 0) (hac : ac ≤ 0) (hbc : bc ≤ 0)
    (hu : u + e = 1) (hfv : f = -v) (hδ : 1 < u + v + b + c)
    (gAB : ab = u * X + v * bc) (gAC : ac = u * bc + v * Y)
    (r2 : 0 ≤ b * ab + c * ac + w * (b * X + c * bc))
    (r5 : 0 ≤ e * ab + f * ac + w * (e * bc + f * Y)) : 0 < u + b := by
  obtain ⟨i, rfl⟩ : ∃ i, ab = -i := ⟨-ab, by ring⟩
  obtain ⟨j, rfl⟩ : ∃ j, ac = -j := ⟨-ac, by ring⟩
  obtain ⟨k, rfl⟩ : ∃ k, bc = -k := ⟨-bc, by ring⟩
  have hi : 0 ≤ i := by linarith
  have hj : 0 ≤ j := by linarith
  have hk : 0 ≤ k := by linarith
  by_contra h; push Not at h
  have hc1 : 1 + f < c := by linarith
  have he1 : 1 + b ≤ e := by linarith
  have hbX : b * X ≤ i + f * k := by
    nlinarith only [mul_nonneg (by linarith : 0 ≤ -u - b) hX.le, h, gAB, hX, hfv, hbc]
  have rowM : b * i + c * j ≤ w * i := by
    linarith only [r2, mul_le_mul_of_nonneg_left hbX hw.le,
      mul_nonneg (mul_nonneg hw.le (by linarith : 0 ≤ c - f)) hk, hbX, hw, hfv, hδ, h, hk]
  have sj : j ≤ i := by
    linarith only [mul_nonneg (by linarith : 0 ≤ c - 1) hj, mul_nonneg hb.le hi,
      mul_nonneg (sub_nonneg.2 hw1) hi, hf, hfv, hδ, h, rowM, hj, hb, hi, hw1]
  have eN : w * (f * Y) = w * (j - u * k) := by congr 1; rw [hfv]; linarith
  have hwk : w * (e * k) + w * (u * k) = w * k := by
    have : e = 1 - u := by linarith
    rw [this]; ring
  have rowN : 0 ≤ -e * i - f * j + w * (j - k) := by linarith only [r5, eN, hwk]
  have hj0 : j = 0 := by
    nlinarith only [mul_nonneg (by linarith : 0 ≤ e - 1) hi, mul_nonneg hf.le hj,
      mul_nonneg (sub_nonneg.2 hw1) hj, mul_nonneg hw.le hk, hb, hu, h, hac, r5, sj, eN, hwk, hi,
      hw1, hj, hw, hk, hf]
  subst hj0
  have hi0 : i = 0 := by nlinarith only [mul_nonneg hw.le hk, hab, hwk, r5, eN, hw, hk, he]
  have hk0 : k = 0 := by nlinarith only [mul_nonneg he.le hi, hbc, hwk, r5, eN, he, hi, hw]
  subst hi0 hk0
  linarith only [mul_pos (by linarith : 0 < -u) hX, hb, h, gAB, hX]

/-- `z4 = H < z5` (A65 2e + A66 sec. 1). -/
private theorem singleEq4 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hP4 : P4 x ≤ 0)
    (hJ' : 0 ≤ A59.J8 (Sym.sym24 F)) (hs1 : s < 1) (ht1 : t < 1)
    (ha : oblX0 x 4 = 1) (hd : oblX0 x 5 = 1)
    (h4 : ⟪x 4, Tv x⟫ = ⟪x 2, Tv x⟫) (h5 : ⟪x 2, Tv x⟫ < ⟪x 5, Tv x⟫) :
    Gen.SplitAny F ∨ Gen.LexAny F ∨ Gen.EdgePlaneAny x := by
  have hρ : 0 < rho x := A46b.rho_pos F hCR hq hr hR (HB.hB_of_core hCR hq hr).1
  have hn5T : ⟪F.N 5, Tv x⟫ = 0 := by rw [n5_T F, ad1_tau ha hd, zero_mul]
  have hA := n3A_pos F
  have hf5 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  have n5R_pos : ∀ R : ℝ³, ⟪F.N 3, R⟫ < 0 → 0 < ⟪F.N 5, R⟫ := by
    intro R hR3
    have h := ad1_n35 F ha hd R
    by_contra h'; push Not at h'
    linarith only [mul_nonneg (neg_nonneg.2 h') hA.le, mul_pos_of_neg_of_neg hR3 hf5, h, h', hA,
      hR3, hf5]
  obtain ⟨Ap, u, v, hApB, hApC, hAdec⟩ := ad1_decomp F ha hd
  have hH := ad1_H_pos F hCR hq hr hR hs1 ht1 ha hd
  have huv4 := ad1_huv F ha hd hApB hApC hAdec hH 4 ha h4
  have e46 := ad1_e46 F ha hAdec huv4
  have hApR := ad1_hApR F ha hApB hApC hAdec
  by_cases hb0 : u + oblX2 x 4 = 0
  · -- reflected edge `M` (A66 sec. 1): `x4 - x6 = A'`, so `z4(M) = z6(M)`
    have hδ := ad1_delta F ha hd hApB hApC hAdec hH 5 hd h5
    obtain ⟨w, hw, hw1, r2, r5⟩ := holeRows_MN F hCR hq hr ha hd
    have r2o := r2
    obtain ⟨o1, o2, o3⟩ := hCR.1
    have Tt := M4.type24OfFac F
    have hb' : 0 < oblX2 x 4 := Tt.X2_pos (v := 4) (by decide)
    have he' : 0 < oblX2 x 5 := Tt.X2_pos (v := 5) (by decide)
    have hf' : 0 < oblX6 x 5 := Tt.X6_pos (v := 5) (by decide)
    have hX : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ :=
      real_inner_self_pos.2 (sub_ne_zero.2 ((H24.SAT.inj_of_fac F).ne (by decide)))
    have hY : 0 < ⟪x 6 - x 1, x 6 - x 1⟫ :=
      real_inner_self_pos.2 (sub_ne_zero.2 ((H24.SAT.inj_of_fac F).ne (by decide)))
    have hMM : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ :=
      real_inner_self_pos.2 (sub_ne_zero.2 ((H24.SAT.inj_of_fac F).ne (by decide)))
    have hs : 0 < s := hCR.2.2.2.2.1
    have ht : 0 < t := hCR.2.2.2.2.2.1
    have hst : 0 < s + t - 1 := TailHinge.s_add_t_gt_one F hCR.2.2.2.2.2.2.1
    have hx3 := hCR.2.2.2.2.2.2.1
    have hp := ad1_p F hCR ha hd
    have hu : u = -oblX2 x 4 := by linarith
    have hcc : oblX6 x 4 = 1 - v := by linarith
    have gAB : ⟪x 0 - x 1, x 2 - x 1⟫ =
        -oblX2 x 4 * ⟪x 2 - x 1, x 2 - x 1⟫ + v * ⟪x 2 - x 1, x 6 - x 1⟫ := by
      conv_lhs => rw [hAdec]
      rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, hApB,
        real_inner_comm (x 2 - x 1) (x 6 - x 1), hu]; ring
    have gAC : ⟪x 0 - x 1, x 6 - x 1⟫ =
        -oblX2 x 4 * ⟪x 2 - x 1, x 6 - x 1⟫ + v * ⟪x 6 - x 1, x 6 - x 1⟫ := by
      conv_lhs => rw [hAdec]
      rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, hApC, hu]; ring
    rw [ad1_M F ha] at r2
    rw [ad1_N F hd] at r5
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at r2 r5
    have hab : ⟪x 2 - x 1, x 0 - x 1⟫ = ⟪x 0 - x 1, x 2 - x 1⟫ := real_inner_comm _ _
    have hac : ⟪x 6 - x 1, x 0 - x 1⟫ = ⟪x 0 - x 1, x 6 - x 1⟫ := real_inner_comm _ _
    have hbc : ⟪x 6 - x 1, x 2 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫ := real_inner_comm _ _
    simp only [hab, hac, hbc, hcc] at r2
    simp only [hab, hac] at r5
    have hf0 : 0 < oblX6 x 5 + v :=
      f0_alg (oblX2 x 4) v (oblX2 x 5) (oblX6 x 5) w _ _ _ _ _ hb' hf' hX hY hw hw1 o1 o2 o3 gAB gAC
        (by linarith only [hb0, hδ, r2, r5]) (by linarith only [r2, hb0, hδ, r5]) (by linarith only [r5, hb0, hδ, r2])
    -- the depth facts at `M`
    have hMA := ad1_MA F hCR ha
    have hBM : 0 ≤ ⟪x 2 - x 1, x 4 - x 0⟫ := by
      have h := r2o
      rw [inner_add_right, real_inner_smul_right] at h
      have c1 : ⟪x 4 - x 0, x 0 - x 1⟫ = ⟪x 0 - x 1, x 4 - x 0⟫ := real_inner_comm _ _
      have c2 : ⟪x 2 - x 1, x 4 - x 0⟫ = ⟪x 4 - x 0, x 2 - x 1⟫ := real_inner_comm _ _
      by_contra h'; push Not at h'
      rw [c2] at h'
      linarith [mul_pos hw (neg_pos.2 h')]
    have hDM : ⟪x 2 - x 6, x 4 - x 0⟫ = -rho x := by
      unfold rho; rw [neg_neg]; exact real_inner_comm (x 4 - x 0) (x 2 - x 6)
    have hApM : ⟪Ap, x 4 - x 0⟫ = 0 := by
      rw [ad1_M F ha, inner_add_right, real_inner_smul_right, real_inner_smul_right, hApB, hApC]; ring
    have d52 : x 5 - x 2 = Ap + (u + v + oblX2 x 5 + oblX6 x 5 - 1) • (x 2 - x 1) -
        (oblX6 x 5 + v) • (x 2 - x 6) := by
      have c5 := coord_eq F 5
      rw [hd] at c5
      rw [show x 5 - x 2 = (x 5 - x 1) - (x 2 - x 1) by abel, c5, hAdec,
        show x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) by abel]
      module
    have d52M : ⟪x 5 - x 2, x 4 - x 0⟫ = (u + v + oblX2 x 5 + oblX6 x 5 - 1) * ⟪x 2 - x 1, x 4 - x 0⟫ +
        (oblX6 x 5 + v) * rho x := by
      rw [d52, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, hApM, hDM]; ring
    have d46M : ⟪x 4 - x 6, x 4 - x 0⟫ = 0 := by
      rw [e46, hb0, zero_smul, add_zero, hApM]
    have hM46 : ⟪x 4 - x 0, x 4 - x 6⟫ = 0 := (real_inner_comm (x 4 - x 6) (x 4 - x 0)).trans d46M
    have x36 : x 3 - x 6 = (s - 1) • (x 4 - x 0) + t • (x 5 - x 0) + (x 4 - x 6) := by
      rw [show x 3 - x 6 = (x 3 - x 0) - (x 4 - x 0) + (x 4 - x 6) by abel, hx3]; module
    have hP : (s - 1) * ⟪x 4 - x 0, x 4 - x 0⟫ + t * ⟪x 4 - x 0, x 5 - x 0⟫ ≤ 0 := by
      have h : ⟪x 4 - x 0, x 3 - x 6⟫ ≤ 0 := hP4
      rw [x36, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, hM46] at h
      linarith
    have cMN : ⟪x 4 - x 0, x 5 - x 0⟫ = ⟪x 5 - x 0, x 4 - x 0⟫ := real_inner_comm _ _
    have c1 : ⟪x 4 - x 0, x 0 - x 1⟫ = ⟪x 0 - x 1, x 4 - x 0⟫ := real_inner_comm _ _
    have h3 : ⟪x 3 - x 0, x 4 - x 0⟫ = s * ⟪x 4 - x 0, x 4 - x 0⟫ + t * ⟪x 5 - x 0, x 4 - x 0⟫ := by
      rw [hx3, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hδ' : 0 < u + v + oblX2 x 5 + oblX6 x 5 - 1 := by linarith only [hδ]
    rw [cMN] at hP
    simp only [inner_sub_left] at d52M d46M hBM c1 h3 hMA hMM hP
    have hz2 : ⟪x 2, x 4 - x 0⟫ < ⟪x 5, x 4 - x 0⟫ := by
      linarith only [mul_nonneg hδ'.le hBM, mul_pos hf0 hρ, d52M, hδ', hBM, hf0, hρ]
    have hz6e : ⟪x 6, x 4 - x 0⟫ = ⟪x 4, x 4 - x 0⟫ := by linarith only [d46M]
    have hz4 : ⟪x 5, x 4 - x 0⟫ < ⟪x 4, x 4 - x 0⟫ := by
      have h1 : 0 < t * (⟪x 4, x 4 - x 0⟫ - ⟪x 5, x 4 - x 0⟫) := by
        linarith only [mul_pos hst hMM, hP, hst, hMM]
      exact sub_pos.1 ((mul_pos_iff_of_pos_left ht).1 h1)
    have hz6 : ⟪x 5, x 4 - x 0⟫ < ⟪x 6, x 4 - x 0⟫ := by rw [hz6e]; exact hz4
    have hz1 : ⟪x 1, x 4 - x 0⟫ < ⟪x 5, x 4 - x 0⟫ := by
      linarith only [mul_nonneg hδ'.le hBM, mul_pos hf0 hρ, hBM, hz2]
    have hm : 0 < ⟪x 5, x 4 - x 0⟫ - ⟪x 0, x 4 - x 0⟫ := by
      linarith only [mul_nonneg hδ'.le hBM, mul_pos hf0 hρ, hBM, c1, hMA, hz2]
    have hz3 : ⟪x 5, x 4 - x 0⟫ < ⟪x 3, x 4 - x 0⟫ := by
      linarith only [mul_pos hst hm, mul_pos hs (sub_pos.2 hz4), h3, hst, hm, hs, hz4]
    have aq := A585.aqbp_pos F
    rw [ha, hp] at aq
    have hbq : oblX2 x 4 < oblX2 x 3 := by linarith only [aq]
    have hfr : oblX6 x 5 < oblX6 x 3 := by
      have aq' := A585.aqbp_pos (Sym.sym24 F)
      simp only [Sym.oblX0_comp_pi24, Sym.oblX2_comp_pi24, Sym.pi24_3,
        Sym.pi24_4] at aq'
      rw [hd, hp] at aq'
      linarith only [aq']
    have hqe : oblX2 x 3 ≤ oblX2 x 5 := by
      have j6 := ad1_J6 F hCR ha hd
      have k6 : 0 < -F.f 6 (x 1) := neg_pos.2 (F.neg 6 1 (by decide))
      have n6C : 0 ≤ ⟪F.N 6, x 6 - x 1⟫ := not_lt.1 ((A59.j8_neg_iff (Sym.sym24 F)).not.1 (not_lt.2 hJ'))
      by_contra h; push Not at h
      linarith only [mul_nonneg (sub_pos.2 hfr).le n6C, mul_pos (sub_pos.2 h) k6, j6, hfr, n6C, h,
        k6]
    rcases hqe.lt_or_eq with h | h
    · exact Or.inl (split_M F hCR ht1 ha hd hz6 hz4 hz3 hz2 hz1 hbq h)
    · exact Or.inr (Or.inr (ep_M F hCR ht1 ha hd hz6 hz4 hz3 hz2 hz1 hbq h))
  · -- tilt (A65 2e): `n3(R) < 0`, `D.R = (|A'|^2 + 1) / b0`, so `(x4 - x6).R = -|A'|^2 + b0 D.R = 1`
    obtain ⟨R, r1, r2, hRf⟩ := A65.tilt F hρ (-1) ((⟪Ap, Ap⟫ + 1) / (u + oblX2 x 4))
    have h3 : ⟪F.N 3, R⟫ < 0 := by rw [r1]; linarith
    have key : 0 < ⟪x 4 - x 6, R⟫ := by
      have hAR := hApR (-1) R hRf
      have hne : u + oblX2 x 4 ≠ 0 := hb0
      have : ⟪x 4 - x 6, R⟫ = 1 := by
        rw [e46, inner_add_left, real_inner_smul_left, hAR, r2]; field_simp; ring
      rw [this]; norm_num
    right; left
    exact close_six_tie4 F hCR hq hr hR hs1 ht1 R h3 (Or.inr ⟨hn5T, n5R_pos R h3⟩) hH h4 key h5

/-- `z5 = H < z4` (mirror of `singleEq4`). -/
private theorem singleEq5 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hP5 : P5 x ≤ 0)
    (hJ : 0 ≤ A59.J8 F) (hs1 : s < 1) (ht1 : t < 1)
    (ha : oblX0 x 4 = 1) (hd : oblX0 x 5 = 1)
    (h5 : ⟪x 5, Tv x⟫ = ⟪x 2, Tv x⟫) (h4 : ⟪x 2, Tv x⟫ < ⟪x 4, Tv x⟫) :
    Gen.SplitAny F ∨ Gen.LexAny F ∨ Gen.EdgePlaneAny x := by
  have hρ : 0 < rho x := A46b.rho_pos F hCR hq hr hR (HB.hB_of_core hCR hq hr).1
  have hν : 0 < nu x := A46b.nu_pos F hCR hq hr hR (HB.hB_of_core hCR hq hr).2
  have hn5T : ⟪F.N 5, Tv x⟫ = 0 := by rw [n5_T F, ad1_tau ha hd, zero_mul]
  have hA := n3A_pos F
  have hf5 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  have n5R_pos : ∀ R : ℝ³, ⟪F.N 3, R⟫ < 0 → 0 < ⟪F.N 5, R⟫ := by
    intro R hR3
    have h := ad1_n35 F ha hd R
    by_contra h'; push Not at h'
    linarith only [mul_nonneg (neg_nonneg.2 h') hA.le, mul_pos_of_neg_of_neg hR3 hf5, h, h', hA,
      hR3, hf5]
  obtain ⟨Ap, u, v, hApB, hApC, hAdec⟩ := ad1_decomp F ha hd
  have hH := ad1_H_pos F hCR hq hr hR hs1 ht1 ha hd
  have huv5 := ad1_huv F ha hd hApB hApC hAdec hH 5 hd h5
  have e52 := ad1_e52 F hd hAdec huv5
  have hApR := ad1_hApR F ha hApB hApC hAdec
  by_cases hf0 : u + oblX2 x 5 - 1 = 0
  · -- reflected edge `N` (mirror of A66 sec. 1): `x5 - x2 = A'`, so `z5(N) = z2(N)`
    have hδ := ad1_delta F ha hd hApB hApC hAdec hH 4 ha h4
    obtain ⟨w, hw, hw1, r2, r5⟩ := holeRows_MN F hCR hq hr ha hd
    have r5o := r5
    obtain ⟨o1, o2, o3⟩ := hCR.1
    have Tt := M4.type24OfFac F
    have hb' : 0 < oblX2 x 4 := Tt.X2_pos (v := 4) (by decide)
    have he' : 0 < oblX2 x 5 := Tt.X2_pos (v := 5) (by decide)
    have hf' : 0 < oblX6 x 5 := Tt.X6_pos (v := 5) (by decide)
    have hX : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ :=
      real_inner_self_pos.2 (sub_ne_zero.2 ((H24.SAT.inj_of_fac F).ne (by decide)))
    have hNN : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ :=
      real_inner_self_pos.2 (sub_ne_zero.2 ((H24.SAT.inj_of_fac F).ne (by decide)))
    have hs : 0 < s := hCR.2.2.2.2.1
    have ht : 0 < t := hCR.2.2.2.2.2.1
    have hst : 0 < s + t - 1 := TailHinge.s_add_t_gt_one F hCR.2.2.2.2.2.2.1
    have hx3 := hCR.2.2.2.2.2.2.1
    have hp := ad1_p F hCR ha hd
    have hfv : oblX6 x 5 = -v := by linarith only [huv5, hf0]
    have gAB : ⟪x 0 - x 1, x 2 - x 1⟫ =
        u * ⟪x 2 - x 1, x 2 - x 1⟫ + v * ⟪x 2 - x 1, x 6 - x 1⟫ := by
      conv_lhs => rw [hAdec]
      rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, hApB,
        real_inner_comm (x 2 - x 1) (x 6 - x 1)]; ring
    have gAC : ⟪x 0 - x 1, x 6 - x 1⟫ =
        u * ⟪x 2 - x 1, x 6 - x 1⟫ + v * ⟪x 6 - x 1, x 6 - x 1⟫ := by
      conv_lhs => rw [hAdec]
      rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, hApC]; ring
    rw [ad1_M F ha] at r2
    rw [ad1_N F hd] at r5
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at r2 r5
    have hab : ⟪x 2 - x 1, x 0 - x 1⟫ = ⟪x 0 - x 1, x 2 - x 1⟫ := real_inner_comm _ _
    have hac : ⟪x 6 - x 1, x 0 - x 1⟫ = ⟪x 0 - x 1, x 6 - x 1⟫ := real_inner_comm _ _
    have hbc : ⟪x 6 - x 1, x 2 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫ := real_inner_comm _ _
    simp only [hab, hac, hbc] at r2 r5
    have hb0 : 0 < u + oblX2 x 4 :=
      b0_alg u v (oblX2 x 4) (oblX6 x 4) (oblX2 x 5) (oblX6 x 5) w _ _ _ _ _ hb' hf' hX he' hw hw1
        o1 o2 o3 (by linarith only [hf0, hδ, r2, r5]) hfv (by linarith only [hf0, hδ, r2, r5]) gAB gAC (by linarith only [r2, hf0, hδ, r5]) (by linarith only [r5, hf0, hδ, r2])
    -- the depth facts at `N`
    have hNA := ad1_NA F hCR hd
    have hApN : ⟪Ap, x 5 - x 0⟫ = 0 := by
      rw [ad1_N F hd, inner_add_right, real_inner_smul_right, real_inner_smul_right, hApB, hApC]; ring
    have hDN : ⟪x 2 - x 6, x 5 - x 0⟫ = nu x := real_inner_comm (x 5 - x 0) (x 2 - x 6)
    have hCN : 0 ≤ ⟪x 6 - x 1, x 5 - x 0⟫ := by
      have h := r5o
      rw [inner_add_right, real_inner_smul_right] at h
      have c2 : ⟪x 6 - x 1, x 5 - x 0⟫ = ⟪x 5 - x 0, x 6 - x 1⟫ := real_inner_comm _ _
      by_contra h'; push Not at h'
      rw [c2] at h'
      linarith [mul_pos hw (neg_pos.2 h')]
    have d46 : x 4 - x 6 = Ap + (u + oblX2 x 4) • (x 2 - x 6) +
        (u + v + oblX2 x 4 + oblX6 x 4 - 1) • (x 6 - x 1) := by
      have c4 := coord_eq F 4
      rw [ha] at c4
      rw [show x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) by abel, c4, hAdec,
        show x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) by abel]
      module
    have d46N : ⟪x 4 - x 6, x 5 - x 0⟫ = (u + oblX2 x 4) * nu x +
        (u + v + oblX2 x 4 + oblX6 x 4 - 1) * ⟪x 6 - x 1, x 5 - x 0⟫ := by
      rw [d46, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, hApN, hDN]; ring
    have d52N : ⟪x 5 - x 2, x 5 - x 0⟫ = 0 := by
      rw [e52, hf0, zero_smul, add_zero, hApN]
    have hN52 : ⟪x 5 - x 0, x 5 - x 2⟫ = 0 := (real_inner_comm (x 5 - x 2) (x 5 - x 0)).trans d52N
    have x32 : x 3 - x 2 = s • (x 4 - x 0) + (t - 1) • (x 5 - x 0) + (x 5 - x 2) := by
      rw [show x 3 - x 2 = (x 3 - x 0) - (x 5 - x 0) + (x 5 - x 2) by abel, hx3]; module
    have hP : s * ⟪x 5 - x 0, x 4 - x 0⟫ + (t - 1) * ⟪x 5 - x 0, x 5 - x 0⟫ ≤ 0 := by
      have h : ⟪x 5 - x 0, x 3 - x 2⟫ ≤ 0 := hP5
      rw [x32, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, hN52] at h
      linarith only [h]
    have cMN : ⟪x 5 - x 0, x 4 - x 0⟫ = ⟪x 4 - x 0, x 5 - x 0⟫ := real_inner_comm _ _
    have c1 : ⟪x 5 - x 0, x 0 - x 1⟫ = ⟪x 0 - x 1, x 5 - x 0⟫ := real_inner_comm _ _
    have h3 : ⟪x 3 - x 0, x 5 - x 0⟫ = s * ⟪x 4 - x 0, x 5 - x 0⟫ + t * ⟪x 5 - x 0, x 5 - x 0⟫ := by
      rw [hx3, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hδ' : 0 < u + v + oblX2 x 4 + oblX6 x 4 - 1 := by linarith only [hδ]
    rw [cMN] at hP
    simp only [inner_sub_left] at d46N d52N hCN c1 h3 hNA hNN hP
    have hz6 : ⟪x 6, x 5 - x 0⟫ < ⟪x 4, x 5 - x 0⟫ := by
      linarith only [mul_pos hb0 hν, mul_nonneg hδ'.le hCN, d46N, hb0, hν, hδ', hCN]
    have hz5 : ⟪x 4, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫ := by
      have h1 : 0 < s * (⟪x 5, x 5 - x 0⟫ - ⟪x 4, x 5 - x 0⟫) := by
        linarith only [mul_pos hst hNN, hP, hst, hNN]
      exact sub_pos.1 ((mul_pos_iff_of_pos_left hs).1 h1)
    have hz2 : ⟪x 4, x 5 - x 0⟫ < ⟪x 2, x 5 - x 0⟫ := by linarith only [d52N, hz5]
    have hz1 : ⟪x 1, x 5 - x 0⟫ < ⟪x 4, x 5 - x 0⟫ := by
      linarith only [mul_pos hb0 hν, mul_nonneg hδ'.le hCN, hCN, hz6]
    have hm : 0 < ⟪x 4, x 5 - x 0⟫ - ⟪x 0, x 5 - x 0⟫ := by
      linarith only [mul_pos hb0 hν, mul_nonneg hδ'.le hCN, hCN, c1, hNA, hz6]
    have hz3 : ⟪x 4, x 5 - x 0⟫ < ⟪x 3, x 5 - x 0⟫ := by
      linarith only [mul_pos hst hm, mul_pos ht (sub_pos.2 hz5), h3, hst, hm, ht, hz5]
    have hfr : oblX6 x 5 < oblX6 x 3 := by
      have aq' := A585.aqbp_pos (Sym.sym24 F)
      simp only [Sym.oblX0_comp_pi24, Sym.oblX2_comp_pi24, Sym.pi24_3,
        Sym.pi24_4] at aq'
      rw [hd, hp] at aq'
      linarith only [aq']
    have hrc : oblX6 x 3 ≤ oblX6 x 4 := by
      have nk := A585.nk_id F
      have aq := A585.aqbp_pos F
      rw [ha, hp] at nk aq
      have k8 : 0 < -F.f 8 (x 1) := neg_pos.2 (F.neg 8 1 (by decide))
      have n8B : 0 ≤ ⟪F.N 8, x 2 - x 1⟫ :=
        not_lt.1 (fun h => absurd ((A59.j8_neg_iff F).2 h) (not_lt.2 hJ))
      by_contra h; push Not at h
      linarith only [mul_nonneg aq.le n8B, mul_pos (sub_pos.2 h) k8, nk, aq, n8B, h, k8]
    rcases hrc.lt_or_eq with h | h
    · exact Or.inl (split_N F hCR hJ ha hd hz2 hz5 hz3 hz6 hz1 hfr h)
    · exact Or.inr (Or.inr (ep_N F hCR hJ ha hd hz2 hz5 hz3 hz6 hz1 hfr h))
  · -- tilt: `n3(R) < 0`, `D.R = (|A'|^2 + 1) / (u + e - 1)`, so `(x5 - x2).R = 1`
    obtain ⟨R, r1, r2, hRf⟩ := A65.tilt F hρ (-1) ((⟪Ap, Ap⟫ + 1) / (u + oblX2 x 5 - 1))
    have h3 : ⟪F.N 3, R⟫ < 0 := by rw [r1]; linarith
    have key : 0 < ⟪x 5 - x 2, R⟫ := by
      have hAR := hApR (-1) R hRf
      have hne : u + oblX2 x 5 - 1 ≠ 0 := hf0
      have : ⟪x 5 - x 2, R⟫ = 1 := by
        rw [e52, inner_add_left, real_inner_smul_left, hAR, r2]; field_simp; ring
      rw [this]; norm_num
    right; left
    exact close_six_tie5 F hCR hq hr hR hs1 ht1 R h3 (Or.inr ⟨hn5T, n5R_pos R h3⟩) hH h4 h5 key

/-- **(2)** The `SingleEq` part of `A65.LeafBRest''` is empty (both orientations). -/
theorem singleEq_closed (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hP4 : P4 x ≤ 0) (hP5 : P5 x ≤ 0)
    (hJ : 0 ≤ A59.J8 F) (hJ' : 0 ≤ A59.J8 (Sym.sym24 F)) (hs1 : s < 1) (ht1 : t < 1)
    (hSE : SingleEq x) : False := by
  have hLx : ¬ Gen.LexAny F := hCR.2.1.1.2.2.2.1
  have hSp : ¬ Gen.SplitAny F := A48b.noSplit_of_dom F hCR
  have hFr : ¬ Gen.FreeAny x := hCR.2.2.2.1
  obtain ⟨ha, hd, ⟨h4, h5⟩ | ⟨h5, h4⟩⟩ := hSE
  · rcases singleEq4 F hCR hq hr hR hP4 hJ' hs1 ht1 ha hd h4 h5 with h1 | h1 | h1
    · exact hSp h1
    · exact hLx h1
    · exact hFr (Gen.freeAny_of_edgePlaneAny h1)
  · rcases singleEq5 F hCR hq hr hR hP5 hJ hs1 ht1 ha hd h5 h4 with h1 | h1 | h1
    · exact hSp h1
    · exact hLx h1
    · exact hFr (Gen.freeAny_of_edgePlaneAny h1)

/-! ## The leaf -/

/-- `A65.LeafBRest''` with `SingleEq` dropped: only `p < 1` left. -/
def LeafBRestP1 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
    Yf x 3 1 ≤ 1 → Yf x 3 2 ≤ 1 → U36g.Residue236 F → P4 x ≤ 0 → P5 x ≤ 0 →
    0 ≤ A59.J8 F → 0 ≤ A59.J8 (Sym.sym24 F) → s < 1 → t < 1 →
    ¬ EdgeOrbitMirror.OrientA x s → ¬ EdgeOrbitMirror.OrientB x t →
    oblX0 x 3 ≤ max (oblX0 x 4) (oblX0 x 5) → oblX0 x 3 < 1 → False

theorem leafBRest''_of (h : LeafBRestP1) : LeafBRest'' := by
  intro x F s t hCR hq hr hR hP4 hP5 hJ hJ' hs1 ht1 hA hB hm hrest
  rcases hrest with hp | hse
  · exact h x F s t hCR hq hr hR hP4 hP5 hJ hJ' hs1 ht1 hA hB hm hp
  · exact singleEq_closed x F s t hCR hq hr hR hP4 hP5 hJ hJ' hs1 ht1 hse

end Minimality.A66
