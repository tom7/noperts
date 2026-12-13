module

public import Minimality.Type29CapAngular
public import Minimality.EdgePlaneLevel

@[expose] public section

open Finset Filter
open scoped RealInnerProductSpace Topology

namespace Minimality.H29

open H29K1

private theorem capArc_inner (u v n : ℝ³) (t : ℝ) :
    ⟪n,capArcView u v t⟫ = (1-t)*⟪n,u⟫+t*⟪n,v⟫ := by
  simp only [capArcView,inner_add_right,real_inner_smul_right]

/-- A linear form that is not identically zero on a cap arc
is nonzero at all sufficiently small moves towards another point. -/
private theorem capArc_inner_eventually_ne (u v n : ℝ³) {s t : ℝ} (hst : s ≠ t)
    (hn : ⟪n,u⟫ ≠ 0 ∨ ⟪n,v⟫ ≠ 0) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ⟪n,capArcView u v t+e • ((s-t) • (v-u))⟫ ≠ 0 := by
  have ht : ⟪n,capArcView u v t⟫ = 0 →
      ⟪n,(s-t) • (v-u)⟫ ≠ 0 := by
    intro hz
    rw [capArc_inner] at hz
    rw [real_inner_smul_right,inner_sub_right]
    apply mul_ne_zero (sub_ne_zero.mpr hst)
    intro h
    have he := sub_eq_zero.mp h
    rw [he] at hz
    have hu : ⟪n,u⟫ = 0 := by linarith only [hz]
    exact hn.elim (fun h => h hu) (fun h => h (he.trans hu))
  simpa only [inner_add_right,real_inner_smul_right] using eventually_affine_ne ht

private theorem capArc_move (u v : ℝ³) (s t e : ℝ) :
    capArcView u v (t+e*(s-t)) = capArcView u v t+e • ((s-t) • (v-u)) := by
  unfold capArcView
  module

set_option maxHeartbeats 800000 in
/-- A strict split on a cap arc survives both level ties, provided
neither of the two nondegeneracy forms vanishes identically along the
arc. This includes views where both forms vanish simultaneously. -/
theorem capSandwichClosedFree29_of_arcSplitRows_on_tie {x : Fin 7 → ℝ³}
    {f : ℝ³} (hf : Cap29Foot x f) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (j : Fin 7) (hj : j = 4 ∨ j = 5)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (lab : ZMod k → Fin 6) (a c : ZMod k) (σ : ℝ)
    (hinj : Function.Injective lab)
    (h : let u := x 3-f
      let v := x j-f
      let w := capArcView u v t
      let X := fun i => capBase29 x (lab i)
      let E := X (a+1)-X a
      let C := X c-X a
      let G := ⟪E,E⟫ • C-⟪C,E⟫ • E
      Split.StrictRimN (capBase29 x) w lab ∧ Split.HiddenInTriangles (capBase29 x) w lab ∧
      Split.SplitRows X w a c σ ∧
      (⟪E,u⟫ ≠ 0 ∨ ⟪E,v⟫ ≠ 0) ∧ (⟪G,u⟫ ≠ 0 ∨ ⟪G,v⟫ ≠ 0)) :
    CapSandwichClosedFree29 x := by
  let u := x 3-f
  let v := x j-f
  let w := capArcView u v t
  let X := fun i => capBase29 x (lab i)
  let E := X (a+1)-X a
  let C := X c-X a
  let G := ⟪E,E⟫ • C-⟪C,E⟫ • E
  obtain ⟨hr,hh,hs,hE,hG⟩ := h
  have ha : ∃ s ∈ Set.Icc (0 : ℝ) 1, s ≠ t := by
    by_cases hz : t = 0
    · exact ⟨1,⟨zero_le_one,le_rfl⟩,by rw [hz]; exact one_ne_zero⟩
    · exact ⟨0,⟨le_rfl,zero_le_one⟩,Ne.symm hz⟩
  obtain ⟨s,hs',hst⟩ := ha
  let d := (s-t) • (v-u)
  have he : ∀ᶠ e in 𝓝[>] (0 : ℝ), e ∈ Set.Ioo (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,
      Split.HEL.ev_pos_of_cont (g := fun e : ℝ => 1-e) (by fun_prop) (by simp)] with e h0 h1
    exact ⟨h0,sub_pos.mp h1⟩
  have hRE := Split.strictRim_ev hr d
  have hHE := Split.Level.hidden_ev hh d
  have hSE := Split.splitRows_ev hs d
  obtain ⟨e,he',hr',hh',hs'',hE',hG'⟩ :=
    (he.and (hRE.and (hHE.and (hSE.and
      ((capArc_inner_eventually_ne u v E hst hE).and
        (capArc_inner_eventually_ne u v G hst hG)))))).exists
  let r := t+e*(s-t)
  have hrI : r ∈ Set.Icc (0 : ℝ) 1 := by
    have he0 : 0 ≤ e := he'.1.le
    have he1 : 0 ≤ 1-e := sub_nonneg.mpr he'.2.le
    constructor
    · dsimp only [r]
      nlinarith only [mul_nonneg he1 ht.1,mul_nonneg he0 hs'.1]
    · dsimp only [r]
      nlinarith only [mul_nonneg he1 (sub_nonneg.mpr ht.2),mul_nonneg he0 (sub_nonneg.mpr hs'.2)]
  have hv : capArcView u v r = w+e • d := capArc_move u v s t e
  have hG'' : ⟪E,E⟫*⟪C,w+e • d⟫-⟪C,E⟫*⟪E,w+e • d⟫ ≠ 0 := by
    simpa only [G,inner_sub_left,real_inner_smul_left] using hG'
  apply capSandwichClosedFree29_of_arcSplitRows hf hrI j hj hk lab a c σ hinj
  change Split.StrictRimN _ (capArcView u v r) _ ∧
    Split.HiddenInTriangles _ (capArcView u v r) _ ∧ Split.SplitRows X (capArcView u v r) a c σ ∧
    ⟪E,capArcView u v r⟫ ≠ 0 ∧ ⟪E,E⟫*⟪C,capArcView u v r⟫-⟪C,E⟫*⟪E,capArcView u v r⟫ ≠ 0
  rw [hv]
  exact ⟨hr',hh',hs'',hE',hG''⟩

/-- The edge-15 level gap with pivot 0 is nonzero at the face normal.
The base edge is perpendicular to that normal, while vertex 0 lies
strictly off the base plane. -/
theorem cap29_edge15_gap_at_normal {x : Fin 7 → ℝ³} (N : NF29 x) {f : ℝ³}
    (hf : Cap29Foot x f) :
    let E := x 5-x 1
    let C := x 0-x 1
    0 < ⟪⟪E,E⟫ • C-⟪C,E⟫ • E,x 3-f⟫ := by
  intro E C
  obtain ⟨⟨a,b,hf⟩,hf4,hf5⟩ := hf
  have hf' : f-x 1 = a • (x 4-x 1)+b • (x 5-x 1) := by rw [hf]; abel
  have hvol : det3 (x 3-x 1) (x 4-x 1) (x 5-x 1) = -N.D := by
    dsimp only [NF29.D]
    nf29_simp N
    simp only [det3c]
    ring
  have hu : x 3-f ≠ 0 := by
    intro hz
    have hv : x 3-x 1 = a • (x 4-x 1)+b • (x 5-x 1) :=
      (congrArg (fun y : ℝ³ => y-x 1) (sub_eq_zero.mp hz)).trans hf'
    rw [hv] at hvol
    have hzero : det3 (a • (x 4-x 1)+b • (x 5-x 1)) (x 4-x 1) (x 5-x 1) = 0 := by
      simp only [det3_expand,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
      ring
    exact (neg_ne_zero.mpr N.hD) (hvol.symm.trans hzero)
  have hC : C = N.a0 • (x 4-x 1)+N.b0 • (x 5-x 1)+N.h0 • (x 3-x 1) := by
    dsimp only [C]
    nf29_vec N
  have h3 : ⟪x 3-f,x 3-x 1⟫ = ⟪x 3-f,x 3-f⟫ := by
    rw [show x 3-x 1 = x 3-f+(f-x 1) by abel, hf']
    simp only [inner_add_right,real_inner_smul_right,hf4,hf5,mul_zero,add_zero]
  have hc : 0 < ⟪x 3-f,C⟫ := by
    rw [hC]
    simp only [inner_add_right,real_inner_smul_right,hf4,hf5,h3,mul_zero,zero_add]
    exact mul_pos N.hh0 (real_inner_self_pos.mpr hu)
  rw [real_inner_comm,inner_sub_right,real_inner_smul_right,real_inner_smul_right]
  change 0 < ⟪E,E⟫*⟪x 3-f,C⟫-⟪C,E⟫*⟪x 3-f,x 5-x 1⟫
  rw [hf5,mul_zero,sub_zero]
  exact mul_pos (real_inner_self_pos.mpr (sub_ne_zero.mpr (N.inj.ne (by decide : (5 : Fin 7) ≠ 1)))) hc

def capRim0153 : ZMod 4 → Fin 6 := ![0,1,5,3]

/-- The positive split on 0153 at edge 15 and pivot 0 needs just
three depth comparisons and the orientation of the opposite edge. -/
theorem capSplitRows0153 {x : Fin 7 → ℝ³} {w : ℝ³}
    (hr : Split.StrictRimN (capBase29 x) w capRim0153)
    (h1 : ⟪x 0,w⟫ < ⟪x 1,w⟫) (h5 : ⟪x 5,w⟫ < ⟪x 0,w⟫)
    (h3 : ⟪x 3,w⟫ < ⟪x 0,w⟫)
    (hopp : Split.det3 (x 0-x 3) (x 5-x 1) w < 0) :
    Split.SplitRows (fun i => capBase29 x (capRim0153 i)) w 1 0 1 := by
  have hd0 : 0 < Split.det3 (x 1-x 0) (x 5-x 1) w := by
    have he : Split.det3 (x 1-x 0) (x 5-x 1) w =
        Split.det3 (x 1-x 0) (x 5-x 0) w := by
      simp only [Split.det3,PiLp.sub_apply]; ring
    rw [he]
    exact hr 5 0 (by decide) (by decide)
  have hd2 : Split.det3 (x 3-x 5) (x 5-x 1) w < 0 := by
    have he : Split.det3 (x 3-x 5) (x 5-x 1) w =
        -Split.det3 (x 5-x 1) (x 3-x 1) w := by
      simp only [Split.det3,PiLp.sub_apply]; ring
    rw [he]
    exact neg_neg_of_pos (hr 3 1 (by decide) (by decide))
  intro i j hi hj hjc
  have cases4 : ∀ i j : ZMod 4, i ≠ 1 → (j = i ∨ j = i+1) → j ≠ 0 →
      (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 3) := by
    decide
  rcases cases4 i j hi hj hjc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · change 0 < 1*(⟪x 1-x 0,w⟫*Split.det3 (x 1-x 0) (x 5-x 1) w)
    rw [one_mul,inner_sub_left]
    exact mul_pos (sub_pos.mpr h1) hd0
  · change 0 < 1*(⟪x 5-x 0,w⟫*Split.det3 (x 3-x 5) (x 5-x 1) w)
    rw [one_mul,inner_sub_left]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr h5) hd2
  · change 0 < 1*(⟪x 3-x 0,w⟫*Split.det3 (x 3-x 5) (x 5-x 1) w)
    rw [one_mul,inner_sub_left]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr h3) hd2
  · change 0 < 1*(⟪x 3-x 0,w⟫*Split.det3 (x 0-x 3) (x 5-x 1) w)
    rw [one_mul,inner_sub_left]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr h3) hopp

set_option maxHeartbeats 800000 in
/-- A uniform cover on the 0153 rim for edge 15 and pivot 0.
The base geometry removes both nondegeneracy checks. -/
theorem capSandwichClosedFree29_of_0153_edge15 {x : Fin 7 → ℝ³} (N : NF29 x)
    {f : ℝ³} (hf : Cap29Foot x f) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (j : Fin 7) (hj : j = 4 ∨ j = 5)
    (h : let w := capArcView (x 3-f) (x j-f) t
      Split.StrictRimN (capBase29 x) w capRim0153 ∧
      Split.HiddenInTriangles (capBase29 x) w capRim0153 ∧
      ⟪x 0,w⟫ < ⟪x 1,w⟫ ∧ ⟪x 5,w⟫ < ⟪x 0,w⟫ ∧ ⟪x 3,w⟫ < ⟪x 0,w⟫ ∧
      Split.det3 (x 0-x 3) (x 5-x 1) w < 0) :
    CapSandwichClosedFree29 x := by
  obtain ⟨hr,hh,h1,h5,h3,hopp⟩ := h
  have hi : Function.Injective capRim0153 := by decide
  apply capSandwichClosedFree29_of_arcSplitRows_on_tie hf ht j hj (by decide) capRim0153 1 0 1 hi
  refine ⟨hr,hh,capSplitRows0153 hr h1 h5 h3 hopp,?_,?_⟩
  · change ⟪x 5-x 1,x 3-f⟫ ≠ 0 ∨ ⟪x 5-x 1,x j-f⟫ ≠ 0
    by_contra! hz
    have hh := capArc_inner (x 3-f) (x j-f) (x 5-x 1) t
    rw [hz.1,hz.2,mul_zero,mul_zero,add_zero,inner_sub_left] at hh
    exact (sub_neg.mpr (h5.trans h1)).ne hh
  · exact Or.inl (cap29_edge15_gap_at_normal N hf).ne'

end Minimality.H29
