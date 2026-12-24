module

public import MinimalityExtra
public import MinimalityExtra.SlidingSides
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# A motion that opens the shadow weakly

Proofs of `MotionWithoutCounterforcesIsFree` and `MotionWithoutCounterforcesNextToAViewIsLocallyRupert`.

- `gordan`: If no nonzero forces are in balance, then some motion does positive work against all of them.
- `exists_opening`: Add a small multiple of this motion to the motion that opens the shadow weakly.
- `hasNoCounterforces_of_linearIndependent`: It is enough that the conditions with equality are linearly independent.
- `no_turn`: A motion that keeps a corner `c` at rest and lets the side `ab` slide along itself has its axis on the screen and
  perpendicular to `ab`, unless `c` is on the plane at `ab` (`heightAboveSide`). So this motion is the one of `ScreenAxisIsLocallyRupert`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.Counterforces

local macro "coords" : tactic => `(tactic| (
  simp only [heightAboveSide, det3, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring))

/-- The velocity of `v` across `w`, as the work of a force. -/
theorem row_eq (u w ω τ v : ℝ³) :
    det3 w (cross ω v + τ) u = ⟪ω, cross v (cross u w)⟫ + ⟪τ, cross u w⟫ := by coords

/-- Gordan's theorem for the forces `B t` with the torques `A t`, where `Z` says which of them are used. -/
theorem gordan {ι : Type*} [Fintype ι] (A B : ι → ℝ³) (Z : ι → Prop)
    (h : ∀ c : ι → ℝ, (∀ t, 0 ≤ c t) → (∀ t, c t ≠ 0 → Z t) → ∑ t, c t • A t = 0 → ∑ t, c t • B t = 0 → ∀ t, c t = 0) :
    ∃ ω τ : ℝ³, ∀ t, Z t → 0 < ⟪ω, A t⟫ + ⟪τ, B t⟫ := by
  classical
  let F : (ι → ℝ) →ₗ[ℝ] ℝ³ × ℝ³ := ∑ t, (LinearMap.proj t : (ι → ℝ) →ₗ[ℝ] ℝ).smulRight (A t, B t)
  have hF : ∀ c, F c = (∑ t, c t • A t, ∑ t, c t • B t) := fun c => by
    simp [F, LinearMap.sum_apply, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
  let S : Set (ι → ℝ) := {c | (∀ t, 0 ≤ c t) ∧ ∑ t, c t = 1 ∧ ∀ t, ¬ Z t → c t = 0}
  have cS : Convex ℝ S := by
    rintro x ⟨x1, x2, x3⟩ y ⟨y1, y2, y3⟩ a b ha hb hab
    refine ⟨fun t => add_nonneg (mul_nonneg ha (x1 t)) (mul_nonneg hb (y1 t)), ?_, fun t ht => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, x2, y2, mul_one, mul_one, hab]
    · simp [x3 t ht, y3 t ht]
  have kS : IsCompact S := by
    refine (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).of_isClosed_subset ?_ fun c ⟨c1, c2, _⟩ =>
      ⟨c1, fun t => (single_le_sum (fun l _ => c1 l) (mem_univ t)).trans_eq c2⟩
    have sum : Continuous fun c : ι → ℝ => ∑ t, c t := by fun_prop
    have e : S = {c | 0 ≤ c} ∩ ({c | ∑ t, c t = 1} ∩ ⋂ t, ⋂ (_ : ¬ Z t), {c | c t = 0}) := by
      ext c; simp [S, Pi.le_def]
    have z1 : IsClosed {c : ι → ℝ | 0 ≤ c} := isClosed_le continuous_const continuous_id
    have z2 : IsClosed {c : ι → ℝ | ∑ t, c t = 1} := isClosed_eq sum continuous_const
    have z3 : ∀ t, IsClosed {c : ι → ℝ | c t = 0} := fun t => isClosed_eq (continuous_apply t) continuous_const
    rw [e]
    exact z1.inter (z2.inter (isClosed_iInter fun t => isClosed_iInter fun _ => z3 t))
  have h0 : (0 : ℝ³ × ℝ³) ∉ F '' S := by
    rintro ⟨c, ⟨c1, c2, c3⟩, c4⟩
    rw [hF, Prod.mk_eq_zero] at c4
    have := h c c1 (fun t ht => by by_contra hz; exact ht (c3 t hz)) c4.1 c4.2
    simp [this] at c2
  obtain ⟨f, s, f1, f2⟩ := geometric_hahn_banach_point_closed (cS.linear_image F)
    (kS.image F.continuous_of_finiteDimensional).isClosed h0
  refine ⟨(InnerProductSpace.toDual ℝ ℝ³).symm (f.comp (ContinuousLinearMap.inl ℝ ℝ³ ℝ³)),
    (InnerProductSpace.toDual ℝ ℝ³).symm (f.comp (ContinuousLinearMap.inr ℝ ℝ³ ℝ³)), fun t ht => ?_⟩
  have hm : (A t, B t) ∈ F '' S := by
    refine ⟨Pi.single t 1, ⟨fun l => ?_, by simp, fun l hl => ?_⟩, ?_⟩
    · rw [Pi.single_apply]; split_ifs <;> norm_num
    · exact Pi.single_eq_of_ne (fun e => hl (by rwa [e])) 1
    · rw [hF]; simp [Pi.single_apply]
  have := f2 _ hm
  rw [map_zero] at f1
  rw [InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ← map_add]
  simpa using f1.trans this

/-- The end of a side: the first one for `false`, and the second one for `true`. -/
def sideEnd {k : ℕ} (r : ZMod k → ℝ³) (t : ZMod k × Bool) : ℝ³ := r (if t.2 then t.1 + 1 else t.1)

/-- The velocity of an end of a side across this side. -/
noncomputable def row {k : ℕ} (r : ZMod k → ℝ³) (u ω τ : ℝ³) (t : ZMod k × Bool) : ℝ :=
  det3 (r (t.1 + 1) - r t.1) (cross ω (sideEnd r t) + τ) u

/-- The force on an end of a side with the unit coefficient: perpendicular to the side, to the inside. -/
noncomputable def force {k : ℕ} (r : ZMod k → ℝ³) (u : ℝ³) (t : ZMod k × Bool) : ℝ³ := cross u (r (t.1 + 1) - r t.1)

theorem sum_force {k : ℕ} [NeZero k] (r : ZMod k → ℝ³) (u : ℝ³) (g : ZMod k × Bool → ℝ) :
    ∑ t, g t • force r u t = ∑ m, (g (m, false) + g (m, true)) • cross u (r (m + 1) - r m) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun m _ => ?_
  rw [Fintype.sum_bool, add_smul, add_comm]; rfl

theorem sum_torque {k : ℕ} [NeZero k] (r : ZMod k → ℝ³) (u : ℝ³) (g : ZMod k × Bool → ℝ) :
    ∑ t, g t • cross (sideEnd r t) (force r u t) =
      ∑ m, cross (g (m, false) • r m + g (m, true) • r (m + 1)) (cross u (r (m + 1) - r m)) := by
  have lin : ∀ (a b : ℝ) (x y z : ℝ³), cross (a • x + b • y) z = b • cross y z + a • cross x z := fun a b x y z => by
    ext i; fin_cases i <;> simp [cross] <;> ring
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun m _ => ?_
  rw [Fintype.sum_bool, lin]; rfl

/-- Without counterforces, some motion moves both ends of every side to the inner side. -/
theorem exists_opening {k : ℕ} [NeZero k] {r : ZMod k → ℝ³} {u ω τ : ℝ³} (h : OpensWeakly r u ω τ)
    (hc : HasNoCounterforces r u ω τ) :
    ∃ ω' τ' : ℝ³, ∀ m, 0 < det3 (r (m + 1) - r m) (cross ω' (r m) + τ') u ∧
      0 < det3 (r (m + 1) - r m) (cross ω' (r (m + 1)) + τ') u := by
  obtain ⟨ω₁, τ₁, h1⟩ := gordan (fun t => cross (sideEnd r t) (force r u t)) (force r u) (fun t => row r u ω τ t = 0)
    (fun c c1 c2 c3 c4 => by
      rw [sum_torque] at c3
      rw [sum_force] at c4
      have := hc (fun m => c (m, false)) (fun m => c (m, true)) (fun m => ⟨c1 _, c1 _⟩) (fun m hm => c2 (m, false) hm)
        (fun m hm => c2 (m, true) hm) c4 c3
      rintro ⟨m, _ | _⟩
      · exact (this m).1
      · exact (this m).2)
  obtain ⟨L, hL⟩ := Minimality.Split.exists_large (row r u ω τ) (row r u ω₁ τ₁) (fun t => by
    have : 0 ≤ row r u ω τ t := by
      obtain ⟨m, _ | _⟩ := t
      · exact (h m).1
      · exact (h m).2
    rcases this.lt_or_eq with h2 | h2
    · exact Or.inl h2
    · exact Or.inr ⟨h2.symm, by rw [row, row_eq]; exact h1 t h2.symm⟩)
  have lin : ∀ w v : ℝ³, det3 w (cross (L • ω + ω₁) v + (L • τ + τ₁)) u =
      L * det3 w (cross ω v + τ) u + det3 w (cross ω₁ v + τ₁) u := fun w v => by coords
  exact ⟨L • ω + ω₁, L • τ + τ₁, fun m => ⟨by rw [lin]; exact hL (m, false), by rw [lin]; exact hL (m, true)⟩⟩

/-- If a motion moves both ends of every side to the inner side, then not all sides are parallel. -/
theorem exists_not_parallel {k : ℕ} [NeZero k] {r : ZMod k → ℝ³} {u ω τ : ℝ³}
    (h : ∀ m, 0 < det3 (r (m + 1) - r m) (cross ω (r m) + τ) u ∧
      0 < det3 (r (m + 1) - r m) (cross ω (r (m + 1)) + τ) u) :
    ∃ i j, det3 (r (i + 1) - r i) (r (j + 1) - r j) u ≠ 0 := by
  by_contra hp
  push Not at hp
  -- `z` is a point on the screen that is not on the direction of the sides; all sides turn to the same side of it.
  set z := cross ω (r 0) + τ
  have hz : 0 < det3 (r (0 + 1) - r 0) z u := (h 0).1
  have pl : ∀ a b y : ℝ³, det3 a b u * det3 z y u = det3 a z u * det3 b y u - det3 b z u * det3 a y u :=
    fun a b y => by coords
  have pos : ∀ n : ℕ, 0 < det3 (r ((n : ZMod k) + 1) - r n) z u := fun n => by
    induction n with
    | zero => simpa using hz
    | succ n ih =>
      have e := pl (r ((n : ZMod k) + 1) - r n) (r ((n : ZMod k) + 1 + 1) - r (n + 1)) (cross ω (r ((n : ZMod k) + 1)) + τ)
      rw [hp, zero_mul] at e
      rw [Nat.cast_succ]
      exact pos_of_mul_pos_left (by linarith [mul_pos ih (h (n + 1)).1]) (h n).2.le
  have total : ∑ m, det3 (r (m + 1) - r m) z u = 0 := by
    have e : ∀ m, det3 (r (m + 1) - r m) z u = det3 (r (m + 1)) z u - det3 (r m) z u := fun m => by coords
    simp only [e]
    rw [sum_sub_distrib, SlidingSides.sum_shift fun m => det3 (r m) z u, sub_self]
  refine total.not_gt (sum_pos (fun m _ => ?_) univ_nonempty)
  simpa using pos m.val

theorem _root_.MinimalityExtra.motionWithoutCounterforcesIsFree : MotionWithoutCounterforcesIsFree := by
  intro V k _ r u ω τ hr hs h hc
  obtain ⟨ω', τ', hM⟩ := exists_opening h hc
  obtain ⟨i, j, hK⟩ := exists_not_parallel hM
  have hf := SlidingSides.freeAt_of_outline hr hs hK hM
  exact ⟨hf, SidePlanes.isLocallyRupert_of_freeAt (by rintro rfl; exact hK (by simp [det3])) hf⟩

theorem _root_.MinimalityExtra.motionWithoutCounterforcesNextToAViewIsLocallyRupert :
    MotionWithoutCounterforcesNextToAViewIsLocallyRupert := by
  intro V k _ r u w ω τ hr hs h hc
  obtain ⟨ω', τ', hM⟩ := exists_opening h hc
  have near : ∀ x y : ℝ³, 0 < det3 x y u → ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < det3 x y (u + t • w) := fun x y h0 => by
    have c : Continuous fun t : ℝ => det3 x y (u + t • w) := by unfold det3; fun_prop
    exact nhdsWithin_le_nhds ((c.continuousAt (x := 0)).eventually_const_lt (by simpa using h0))
  obtain ⟨t, t1, t2⟩ := ((eventually_all.2 fun m => SlidingSides.eventually_isStrictSide (hs m)).and
    (eventually_all.2 fun m => (near _ _ (hM m).1).and (near _ _ (hM m).2))).exists
  obtain ⟨i, j, hK⟩ := exists_not_parallel t2
  exact SidePlanes.isLocallyRupert_of_freeAt (by intro h0; rw [h0] at hK; exact hK (by simp [det3]))
    (SlidingSides.freeAt_of_outline hr t1 hK t2)

/-- If the conditions that hold with equality are linearly independent, then there are no counterforces. By `row_eq`, the vectors
here are the coefficients of the conditions, as linear functions of the motion `(ω, τ)`. -/
theorem hasNoCounterforces_of_linearIndependent {k : ℕ} [NeZero k] {r : ZMod k → ℝ³} {u ω τ : ℝ³}
    (h : LinearIndependent ℝ fun t : {t : ZMod k × Bool // row r u ω τ t = 0} =>
      ((cross (sideEnd r t) (force r u t), force r u t) : ℝ³ × ℝ³)) :
    HasNoCounterforces r u ω τ := by
  classical
  intro c d _ hc hd h1 h2
  let g : ZMod k × Bool → ℝ := fun t => if t.2 then d t.1 else c t.1
  let v : ZMod k × Bool → ℝ³ × ℝ³ := fun t => (cross (sideEnd r t) (force r u t), force r u t)
  have hg : ∀ t, g t ≠ 0 → row r u ω τ t = 0 := by
    rintro ⟨m, _ | _⟩ ht
    · exact hc m ht
    · exact hd m ht
  have total : ∑ t, g t • v t = 0 := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum, Prod.fst_zero]; exact (sum_torque r u g).trans h2
    · rw [Prod.snd_sum, Prod.snd_zero]; exact (sum_force r u g).trans h1
  have sub : ∑ t : {t // row r u ω τ t = 0}, g t • v t = 0 := by
    rw [← total, ← sum_filter_of_ne (p := fun t => row r u ω τ t = 0)
      (fun t _ ht => hg t fun h0 => ht (by rw [h0, zero_smul]))]
    exact (sum_subtype _ (by simp) fun t => g t • v t).symm
  have zero : ∀ t, g t = 0 := fun t => by
    by_contra ht
    exact ht (Fintype.linearIndependent_iff.1 h (fun t => g t) sub ⟨t, hg t ht⟩)
  exact fun m => ⟨zero (m, false), zero (m, true)⟩

/-- **One side slides, and one corner stands still.** Let the point `c` stand still on the screen, and let `a` and `b` move along the line `ab`.
If `c` is not on the plane at `ab`, then the motion has no turn about `u`, and its axis is perpendicular to `ab`. -/
theorem no_turn {a b c u ω : ℝ³} (hc : heightAboveSide a b u c ≠ 0) (ha : det3 (b - a) (cross ω (a - c)) u = 0)
    (hb : det3 (b - a) (cross ω (b - c)) u = 0) : ⟪ω, u⟫ = 0 ∧ ⟪ω, b - a⟫ = 0 := by
  have e : heightAboveSide a b u c = ⟪u, c - a⟫ * ⟪b - a, b - a⟫ - ⟪u, b - a⟫ * ⟪b - a, c - a⟫ := by coords
  have ha' : ⟪ω, u⟫ * ⟪b - a, c - a⟫ - ⟪u, c - a⟫ * ⟪ω, b - a⟫ = 0 := by
    have : ⟪ω, u⟫ * ⟪b - a, c - a⟫ - ⟪u, c - a⟫ * ⟪ω, b - a⟫ = -det3 (b - a) (cross ω (a - c)) u := by coords
    rw [this, ha, neg_zero]
  have hd : ⟪ω, u⟫ * ⟪b - a, b - a⟫ - ⟪u, b - a⟫ * ⟪ω, b - a⟫ = 0 := by
    have : ⟪ω, u⟫ * ⟪b - a, b - a⟫ - ⟪u, b - a⟫ * ⟪ω, b - a⟫ =
        det3 (b - a) (cross ω (b - c)) u - det3 (b - a) (cross ω (a - c)) u := by coords
    rw [this, ha, hb, sub_zero]
  constructor
  · refine (mul_eq_zero.1 ?_).resolve_left hc
    rw [e]; linear_combination ⟪u, c - a⟫ * hd - ⟪u, b - a⟫ * ha'
  · refine (mul_eq_zero.1 ?_).resolve_left hc
    rw [e]; linear_combination ⟪b - a, c - a⟫ * hd - ⟪b - a, b - a⟫ * ha'

end MinimalityExtra.Counterforces
