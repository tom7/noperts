module

public import Minimality.Type29ChamberResidual
public import Minimality.Type29CellII44
public import Minimality.ArcEnvelope

@[expose] public section

open scoped RealInnerProductSpace
open Minimality.H21 Minimality.H29S

namespace Minimality.H29

/-- The cap chamber inherits the generic segment and facet-pair tests
from the first Type 29 reduction. -/
theorem Chamber29Remaining.genResid {x : Fin 7 → ℝ³} {N : NF29 x}
    (h : Chamber29Remaining N) : H29GenResid N.facets := by
  have h23 : Hole29R23 x N := h.2.1.1.1.1.1.1
  exact (hole29_of_hole29R7 h23.1.1.1.1.1.1.1.1.1.1.1.1.1).2.2.2.1

/-- The common four-rim facing pattern from the exact segment replay. -/
def capSegment1235Pattern : Fin 9 → Bool :=
  ![false,false,false,false,true,true,true,true,true]

private theorem capSegment02Good :
    (h29g_seg 0 2 capSegment1235Pattern).Good s0x_S29 := by decide

private theorem capSegment03Good :
    (h29g_seg 0 3 capSegment1235Pattern).Good s0x_S29 := by decide

/-- Only the facets 1456, 346 and 356 are free for the segment 02
pattern with rim 1235. The signs at other facets are forced or tied. -/
theorem capSegment02_1235 {x : Fin 7 → ℝ³} (N : NF29 x)
    (h5 : 0 < ⟪(s0x_fac29 N.facets).N 5,x 2-x 0⟫)
    (h7 : 0 < ⟪(s0x_fac29 N.facets).N 7,x 2-x 0⟫)
    (h8 : 0 < ⟪(s0x_fac29 N.facets).N 8,x 2-x 0⟫)
    (hdepth : RobUni (fun i : ZMod 4 => ⟪x ((![1,2,3,5] : ZMod 4 → Fin 7) i),x 2-x 0⟫)) :
    H29GSegLeaf N.facets 0 2 capSegment1235Pattern := by
  refine ⟨capSegment02Good, ?_, ?_⟩
  · intro t hi hj
    have ht : t = 5 ∨ t = 7 ∨ t = 8 := by
      have H : ∀ t : Fin 9, 0 ∉ s0x_S29 t → 2 ∉ s0x_S29 t →
          t = 5 ∨ t = 7 ∨ t = 8 := by decide
      exact H t hi hj
    rcases ht with rfl | rfl | rfl
    · exact ⟨fun _ => by rw [(s0x_fac29 N.facets).hN]; exact h5, fun hn => absurd hn (by decide)⟩
    · exact ⟨fun _ => by rw [(s0x_fac29 N.facets).hN]; exact h7, fun hn => absurd hn (by decide)⟩
    · exact ⟨fun _ => by rw [(s0x_fac29 N.facets).hN]; exact h8, fun hn => absurd hn (by decide)⟩
  · exact h29g_robUni_tr capSegment1235Pattern (k := 4) (by decide) ![1,2,3,5]
      (by intro i; fin_cases i <;> decide) (x 2-x 0) hdepth

/-- Eliminate the vertex 4 coordinate from x0 using x2. -/
theorem capSegment1235_balance {x : Fin 7 → ℝ³} (N : NF29 x) (w : ℝ³) :
    let A := -N.a2
    let B := -N.a0
    let C := A*N.b0-B*N.b2
    let D := A*N.h0-B*N.h2
    let E := A-B-C-D
    A*⟪x 0,w⟫ = B*⟪x 2,w⟫+C*⟪x 5,w⟫+D*⟪x 3,w⟫+E*⟪x 1,w⟫ := by
  dsimp only
  have he : (-N.a2) • x 0 =
      (-N.a0) • x 2 + ((-N.a2)*N.b0-(-N.a0)*N.b2) • x 5 +
        ((-N.a2)*N.h0-(-N.a0)*N.h2) • x 3 +
          ((-N.a2)-(-N.a0)-((-N.a2)*N.b0-(-N.a0)*N.b2)-
            ((-N.a2)*N.h0-(-N.a0)*N.h2)) • x 1 := by
    nf29_vec N
  simpa only [inner_add_left,real_inner_smul_left] using
    congrArg (fun v : ℝ³ => ⟪v,w⟫) he

/-- The free 02 facings can be read from three shape inequalities. -/
theorem capSegment02_facings {x : Fin 7 → ℝ³} (N : NF29 x)
    (hh : N.h2 < N.h0)
    (h346 : 0 < N.t*((N.a2+N.h2)-(N.a0+N.h0))+(1-N.s)*(N.b2-N.b0))
    (h356 : 0 < (1-N.t)*(N.a2-N.a0)+N.s*((N.b2+N.h2)-(N.b0+N.h0))) :
    0 < ⟪(s0x_fac29 N.facets).N 5,x 2-x 0⟫ ∧
      0 < ⟪(s0x_fac29 N.facets).N 7,x 2-x 0⟫ ∧
      0 < ⟪(s0x_fac29 N.facets).N 8,x 2-x 0⟫ := by
  have hD : 0 < N.D^2 := sq_pos_of_ne_zero N.hD
  have h5 :
      ⟪(s0x_fac29 N.facets).N 5,x 2-x 0⟫ = N.D^2*(N.h0-N.h2) := by
    rw [(s0x_fac29 N.facets).inner_sub]
    change N.f1456.f (x 2) - N.f1456.f (x 0) = _
    simp only [NF29.f1456,Face16.ofPoly]
    nf29_simp N
    simp only [det3c,NF29.D]
    ring
  have h7 :
      ⟪(s0x_fac29 N.facets).N 7,x 2-x 0⟫ =
        N.D^2*(N.t*((N.a2+N.h2)-(N.a0+N.h0))+(1-N.s)*(N.b2-N.b0)) := by
    rw [(s0x_fac29 N.facets).inner_sub]
    change N.f346.f (x 2) - N.f346.f (x 0) = _
    simp only [NF29.f346,Face16.ofPoly]
    nf29_simp N
    simp only [det3c,NF29.D]
    ring
  have h8 :
      ⟪(s0x_fac29 N.facets).N 8,x 2-x 0⟫ =
        N.D^2*((1-N.t)*(N.a2-N.a0)+N.s*((N.b2+N.h2)-(N.b0+N.h0))) := by
    rw [(s0x_fac29 N.facets).inner_sub]
    change N.f356.f (x 2) - N.f356.f (x 0) = _
    simp only [NF29.f356,Face16.ofPoly]
    nf29_simp N
    simp only [det3c,NF29.D]
    ring
  rw [h5,h7,h8]
  exact ⟨mul_pos hD (sub_pos.mpr hh),mul_pos hD h346,mul_pos hD h356⟩

theorem Chamber29Remaining.segment02_1235_alternates {x : Fin 7 → ℝ³} {N : NF29 x}
    (h : Chamber29Remaining N) (hh : N.h2 < N.h0)
    (h346 : 0 < N.t*((N.a2+N.h2)-(N.a0+N.h0))+(1-N.s)*(N.b2-N.b0))
    (h356 : 0 < (1-N.t)*(N.a2-N.a0)+N.s*((N.b2+N.h2)-(N.b0+N.h0))) :
    let z := fun i : Fin 7 => ⟪x i,x 2-x 0⟫
    NF29.Alt4 (z 1) (z 2) (z 3) (z 5) := by
  let z := fun i : Fin 7 => ⟪x i,x 2-x 0⟫
  obtain ⟨h5,h7,h8⟩ := capSegment02_facings N hh h346 h356
  have hn : ¬ RobUni (fun i : ZMod 4 => z ((![1,2,3,5] : ZMod 4 → Fin 7) i)) :=
    fun hu => h.genResid.1 _ _ _ (capSegment02_1235 N h5 h7 h8 hu)
  exact NF29.alt4_of_not_robUni_four hn

/-- When the 02 facings select rim 1235, the height order forces
the same low diagonal as in the 03 view. -/
theorem Chamber29Remaining.segment02_1235_low25 {x : Fin 7 → ℝ³} {N : NF29 x}
    (h : Chamber29Remaining N) (hh : N.h2 < N.h0)
    (h346 : 0 < N.t*((N.a2+N.h2)-(N.a0+N.h0))+(1-N.s)*(N.b2-N.b0))
    (h356 : 0 < (1-N.t)*(N.a2-N.a0)+N.s*((N.b2+N.h2)-(N.b0+N.h0))) :
    let z := fun i : Fin 7 => ⟪x i,x 2-x 0⟫
    z 2 ≤ z 1 ∧ z 5 ≤ z 1 ∧ z 2 ≤ z 3 ∧ z 5 ≤ z 3 := by
  let w := x 2-x 0
  let z := fun i : Fin 7 => ⟪x i,w⟫
  rcases h.segment02_1235_alternates hh h346 h356 with h25 | ⟨h12,h32,h15,h35⟩
  · exact h25
  exfalso
  let A := -N.a2
  let B := -N.a0
  let C := A*N.b0-B*N.b2
  let D := A*N.h0-B*N.h2
  let E := A-B-C-D
  have hA : 0 < A := neg_pos.mpr h.1.1
  have hB : 0 < B := neg_pos.mpr N.ha0
  have hC : 0 < C :=
    sub_pos.mpr ((mul_neg_of_pos_of_neg hB N.hb2).trans (mul_pos hA h.1.2.1))
  have hD : D < 0 := by dsimp only [A,B,D]; linarith only [N.hF5]
  have hE : E < 0 := by dsimp only [A,B,C,D,E]; nlinarith only [N.hDG5]
  have hAB : A < B := by
    by_contra! hba
    have h0 := mul_pos hA (sub_pos.mpr hh)
    have h1 := mul_nonneg (sub_nonneg.mpr hba) N.hh2.le
    dsimp only [D] at hD
    nlinarith only [hD,h0,h1]
  have heq : A*z 0 = B*z 2+C*z 5+D*z 3+E*z 1 := capSegment1235_balance N w
  have hsum : A = B+C+D+E := by dsimp only [E]; ring
  have hpos : 0 < z 2-z 0 := by
    rw [show z 2-z 0 = ⟪w,w⟫ by simp only [z,w,inner_sub_left]]
    exact real_inner_self_pos.mpr (sub_ne_zero.mpr (N.inj.ne (by decide)))
  have hp := mul_pos hA hpos
  rcases le_total (z 2) (z 5) with h25 | h52
  · have h5 := mul_nonneg hC.le (sub_nonneg.mpr h25)
    have h3 := mul_nonneg (neg_nonneg.mpr hD.le) (sub_nonneg.mpr h32)
    have h1 := mul_nonneg (neg_nonneg.mpr hE.le) (sub_nonneg.mpr h12)
    have hsum2 := congrArg (fun a : ℝ => a*z 2) hsum
    nlinarith only [hp,heq,h5,h3,h1,hsum2]
  · have h2 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hAB.le) (sub_nonneg.mpr h52)
    have h3 := mul_nonneg (neg_nonneg.mpr hD.le) (sub_nonneg.mpr h35)
    have h1 := mul_nonneg (neg_nonneg.mpr hE.le) (sub_nonneg.mpr h15)
    have hsum5 := congrArg (fun a : ℝ => a*z 5) hsum
    nlinarith only [hp,heq,h2,h3,h1,hsum5]

/-- Two points in the ball with diameter `ab` satisfy a chord-length
bound with an additional term for the displacement of their midpoint. -/
private theorem diameterChord_bound (a b p q : ℝ³)
    (hp : 0 ≤ ⟪b - p, p - a⟫) (hq : 0 ≤ ⟪b - q, q - a⟫) :
    ⟪p - q, p - q⟫ + ⟪p + q - (a + b), p + q - (a + b)⟫ ≤ ⟪b - a, b - a⟫ := by
  have he : ⟪b - a, b - a⟫ -
      (⟪p - q, p - q⟫ + ⟪p + q - (a + b), p + q - (a + b)⟫) =
      2 * (⟪b - p, p - a⟫ + ⟪b - q, q - a⟫) := by
    simp only [Minimality.Split.inner3, PiLp.sub_apply, PiLp.add_apply]
    ring
  linarith only [he, hp, hq]

private theorem segment02_05_chord25_of_depth {x : Fin 7 → ℝ³} {N : NF29 x}
    (h : Chamber29Remaining N) (hh : N.h2 < N.h0)
    (h346 : 0 < N.t*((N.a2+N.h2)-(N.a0+N.h0))+(1-N.s)*(N.b2-N.b0))
    (h356 : 0 < (1-N.t)*(N.a2-N.a0)+N.s*((N.b2+N.h2)-(N.b0+N.h0)))
    (h51 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 1, x 5 - x 0⟫)
    (h53 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫)
    {j : Fin 7} (hj : j = 1 ∨ j = 3) :
    let d := x 2 + x 5 - (x 0 + x j)
    ⟪x 2 - x 5, x 2 - x 5⟫ + ⟪d,d⟫ ≤ ⟪x j - x 0, x j - x 0⟫ := by
  obtain ⟨h21, _, h23, _⟩ := h.segment02_1235_low25 hh h346 h356
  apply diameterChord_bound
  · rw [inner_sub_left, sub_nonneg]
    rcases hj with rfl | rfl
    · exact h21
    · exact h23
  · rw [inner_sub_left, sub_nonneg]
    rcases hj with rfl | rfl
    · exact h51
    · exact h53

/-- The 0143 pattern on the interior of the 023 facet circle. -/
def facet023Rim0143Pattern : Fin 9 → Bool :=
  ![true,false,true,false,true,false,true,false,false]

/-- With the 01 order strict, any of these three comparisons rules
out the remaining alternating order on rim 0143. -/
def facet023OppositeDepthRow {x : Fin 7 → ℝ³} (q : Fin 3) : ℝ³ :=
  ![x 3-x 4, x 3-x 0, x 1-x 4] q

/-- A 023 arc with rim 0143 closes if the two depth rows have a common
strict solution. The endpoint criterion checks that feasibility without
choosing an angle in advance. -/
private theorem isRupert_of_facet023_rim0143_arc_row {x : Fin 7 → ℝ³} (N : NF29 x)
    (u v tilt : ℝ³) (q : Fin 3)
    (hf : ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
      S0xFacOK (s0x_fac29 N.facets) facet023Rim0143Pattern ((1-θ) • u + θ • v) tilt)
    (hab : let row := fun (w : ℝ³) (i : Fin 2) =>
        if i = 0 then ⟪x 0-x 1,w⟫ else ⟪facet023OppositeDepthRow (x := x) q,w⟫
      ¬ (ArcEnvelope.H1 (row u) (row v) ∨ ArcEnvelope.H2 (row u) (row v))) :
    IsRupert (Finset.univ.image x) := by
  let row := fun (w : ℝ³) (i : Fin 2) =>
    if i = 0 then ⟪x 0-x 1,w⟫ else ⟪facet023OppositeDepthRow (x := x) q,w⟫
  have hex : ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ i, (1-θ)*row u i + θ*row v i < 0 := by
    by_contra! hn
    exact hab ((ArcEnvelope.lemmaH_Ioo (row u) (row v)).mp hn)
  obtain ⟨θ,hθ,hr⟩ := hex
  let w := (1-θ) • u + θ • v
  let lab : ZMod 4 → Fin 7 := ![0,1,4,3]
  let z := fun i => ⟪x (lab i),w⟫
  have h01 : z 0 < z 1 := by
    have h0 := hr 0
    change (1-θ)*⟪x 0-x 1,u⟫ + θ*⟪x 0-x 1,v⟫ < 0 at h0
    change ⟪x 0,w⟫ < ⟪x 1,w⟫
    simp only [w, inner_add_right, real_inner_smul_right]
    simp only [inner_sub_left] at h0
    linarith only [h0]
  have hrow : ⟪facet023OppositeDepthRow (x := x) q,w⟫ < 0 := by
    have h1 := hr 1
    change (1-θ)*⟪facet023OppositeDepthRow (x := x) q,u⟫ +
      θ*⟪facet023OppositeDepthRow (x := x) q,v⟫ < 0 at h1
    simpa only [w, inner_add_right, real_inner_smul_right] using h1
  have hz : RobUni z := by
    by_contra hn
    rcases NF29.alt4_of_not_robUni_four hn with ha | hb
    · exact h01.not_ge ha.1
    · fin_cases q
      · change ⟪x 3-x 4,w⟫ < 0 at hrow
        rw [inner_sub_left,sub_neg] at hrow
        exact hrow.not_ge hb.2.2.2
      · change ⟪x 3-x 0,w⟫ < 0 at hrow
        rw [inner_sub_left,sub_neg] at hrow
        exact hrow.not_ge hb.2.2.1
      · change ⟪x 1-x 4,w⟫ < 0 at hrow
        rw [inner_sub_left,sub_neg] at hrow
        exact hrow.not_ge hb.2.1
  have hw : w ≠ 0 := by
    intro h0
    simp [z,h0] at h01
  have hc : S0xCycOK (k := 4) s0x_S29 lab facet023Rim0143Pattern := by
    intro i
    fin_cases i
    · refine ⟨0,1, ?_⟩
      decide
    · refine ⟨4,5, ?_⟩
      decide
    · refine ⟨6,7, ?_⟩
      decide
    · refine ⟨2,3, ?_⟩
      decide
  obtain ⟨D⟩ := s0x_silL (s0x_fac29 N.facets) hc (hf θ hθ)
  have hi : Function.Injective lab := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert hij; decide)
  exact s0x_sil_isRupert_lex (by decide) N.inj hi hw D hz

/-- An interior 023 arc has rim 0143 when every other signed facing
is nonnegative at both endpoints and positive at one of them.
The endpoints may be facet crossings. -/
private theorem isRupert_of_facet023_rim0143_endpoints_row {x : Fin 7 → ℝ³} (N : NF29 x)
    (u v : ℝ³) (q : Fin 3)
    (hu : ⟪(s0x_fac29 N.facets).N 2,u⟫ = 0)
    (hv : ⟪(s0x_fac29 N.facets).N 2,v⟫ = 0)
    (hf : let face := fun (w : ℝ³) (i : Fin 9) =>
        (if facet023Rim0143Pattern i then 1 else -1) * ⟪(s0x_fac29 N.facets).N i,w⟫
      ∀ i, i ≠ 2 → 0 ≤ face u i ∧ 0 ≤ face v i ∧ (0 < face u i ∨ 0 < face v i))
    (hab : let row := fun (w : ℝ³) (i : Fin 2) =>
        if i = 0 then ⟪x 0-x 1,w⟫ else ⟪facet023OppositeDepthRow (x := x) q,w⟫
      ¬ (ArcEnvelope.H1 (row u) (row v) ∨ ArcEnvelope.H2 (row u) (row v))) :
    IsRupert (Finset.univ.image x) := by
  let F := s0x_fac29 N.facets
  refine isRupert_of_facet023_rim0143_arc_row N u v (F.N 2) q ?_ hab
  intro θ hθ i
  by_cases hi : i = 2
  · subst i
    have hn : F.N 2 ≠ 0 := by
      intro he
      have ht := F.neg 2 1 (by decide)
      have hh := F.inner_sub 2 1 0
      rw [he, inner_zero_left, F.zero 2 0 (by decide), sub_zero] at hh
      exact ht.ne' hh
    refine ⟨fun _ => Or.inr ⟨?_, real_inner_self_pos.mpr hn⟩, fun hp => absurd hp (by decide)⟩
    simp only [inner_add_right, real_inner_smul_right, hu, hv, mul_zero, add_zero]
  · obtain ⟨ha,hb,hp⟩ := hf i hi
    have h₀ : 0 < 1-θ := sub_pos.mpr hθ.2
    have hp' := hp.elim
      (fun hp => add_pos_of_pos_of_nonneg (mul_pos h₀ hp) (mul_nonneg hθ.1.le hb))
      (fun hp => add_pos_of_nonneg_of_pos (mul_nonneg h₀.le ha) (mul_pos hθ.1 hp))
    constructor
    · intro hs
      simp only [hs, ite_true, one_mul] at hp'
      exact Or.inl (by simpa only [inner_add_right, real_inner_smul_right] using hp')
    · intro hs
      simp only [hs, Bool.false_eq_true, ite_false, neg_one_mul] at hp'
      apply Or.inl
      simp only [inner_add_right, real_inner_smul_right]
      linarith only [hp']

/-- The facet-346 crossing on the 023 circle between segment views
32 and 02. Its coefficients are positive under the 02 facing sign. -/
noncomputable def facet023Cross346 {x : Fin 7 → ℝ³} (N : NF29 x) : ℝ³ :=
  let n := (s0x_fac29 N.facets).N 7
  ⟪n,x 2-x 0⟫ • (x 2-x 3) - ⟪n,x 2-x 3⟫ • (x 2-x 0)

theorem facet023Cross346_faces {x : Fin 7 → ℝ³} (N : NF29 x) :
    ⟪(s0x_fac29 N.facets).N 2,facet023Cross346 N⟫ = 0 ∧
    ⟪(s0x_fac29 N.facets).N 7,facet023Cross346 N⟫ = 0 := by
  let F := s0x_fac29 N.facets
  have h32 : ⟪F.N 2,x 2-x 3⟫ = 0 := by
    rw [F.inner_sub, F.zero 2 2 (by decide), F.zero 2 3 (by decide), sub_self]
  have h02 : ⟪F.N 2,x 2-x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 2 2 (by decide), F.zero 2 0 (by decide), sub_self]
  constructor
  · change ⟪F.N 2, ⟪F.N 7,x 2-x 0⟫ • (x 2-x 3) -
        ⟪F.N 7,x 2-x 3⟫ • (x 2-x 0)⟫ = 0
    simp only [inner_sub_right, real_inner_smul_right, h32, h02, mul_zero, sub_self]
  · change ⟪F.N 7, ⟪F.N 7,x 2-x 0⟫ • (x 2-x 3) -
        ⟪F.N 7,x 2-x 3⟫ • (x 2-x 0)⟫ = 0
    simp only [inner_sub_right, real_inner_smul_right]
    ring

/-- If both depth comparisons hold at the 346 endpoint, they hold
together slightly inside the facing arc. No depth determinant is needed. -/
theorem isRupert_of_facet023_rim0143_cross346_strict_row {x : Fin 7 → ℝ³} (N : NF29 x) (q : Fin 3)
    (hf : let face := fun (w : ℝ³) (i : Fin 9) =>
        (if facet023Rim0143Pattern i then 1 else -1) * ⟪(s0x_fac29 N.facets).N i,w⟫
      ∀ i, i ≠ 2 → 0 ≤ face (x 2-x 3) i ∧ 0 ≤ face (facet023Cross346 N) i ∧
        (0 < face (x 2-x 3) i ∨ 0 < face (facet023Cross346 N) i))
    (h01 : ⟪x 0-x 1,facet023Cross346 N⟫ < 0)
    (h34 : ⟪facet023OppositeDepthRow (x := x) q,facet023Cross346 N⟫ < 0) :
    IsRupert (Finset.univ.image x) := by
  let F := s0x_fac29 N.facets
  have h32 : ⟪F.N 2,x 2-x 3⟫ = 0 := by
    rw [F.inner_sub, F.zero 2 2 (by decide), F.zero 2 3 (by decide), sub_self]
  apply isRupert_of_facet023_rim0143_endpoints_row N _ _ q h32 (facet023Cross346_faces N).1 hf
  let row := fun (w : ℝ³) (i : Fin 2) =>
    if i = 0 then ⟪x 0-x 1,w⟫ else ⟪facet023OppositeDepthRow (x := x) q,w⟫
  change ¬ (ArcEnvelope.H1 (row (x 2-x 3)) (row (facet023Cross346 N)) ∨
    ArcEnvelope.H2 (row (x 2-x 3)) (row (facet023Cross346 N)))
  intro he
  obtain ⟨i,hi⟩ := ArcEnvelope.helly_of (row (x 2-x 3)) (row (facet023Cross346 N))
    he 1 ⟨zero_le_one,le_rfl⟩
  have hn : row (facet023Cross346 N) i < 0 := by
    fin_cases i
    · exact h01
    · exact h34
  exact hn.not_ge (by simpa using hi)

/-- The 02 low-diagonal constraint transfers the weak 01 order at
segment 32 into a strict 01 order at the 346 crossing. -/
theorem Chamber29Remaining.facet023Cross346_depth01 {x : Fin 7 → ℝ³} {N : NF29 x}
    (h : Chamber29Remaining N) (hh : N.h2 < N.h0)
    (h346 : 0 < N.t*((N.a2+N.h2)-(N.a0+N.h0))+(1-N.s)*(N.b2-N.b0))
    (h356 : 0 < (1-N.t)*(N.a2-N.a0)+N.s*((N.b2+N.h2)-(N.b0+N.h0)))
    (h32 : ⟪x 0-x 1,x 2-x 3⟫ ≤ 0) :
    ⟪x 0-x 1,facet023Cross346 N⟫ < 0 := by
  let F := s0x_fac29 N.facets
  have hpos := (capSegment02_facings N hh h346 h356).2.1
  have hneg : ⟪F.N 7,x 2-x 3⟫ < 0 := by
    rw [F.inner_sub, F.zero 7 3 (by decide), sub_zero]
    exact F.neg 7 2 (by decide)
  have h02 := (h.segment02_1235_low25 hh h346 h356).1
  have hd : ⟪x 0-x 1,x 2-x 0⟫ < 0 := by
    have hp : 0 < ⟪x 2-x 0,x 2-x 0⟫ :=
      real_inner_self_pos.mpr (sub_ne_zero.mpr (N.inj.ne (by decide)))
    rw [inner_sub_left] at hp ⊢
    linarith only [hp,h02]
  unfold facet023Cross346
  dsimp only
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  exact sub_neg.mpr ((mul_nonpos_of_nonneg_of_nonpos hpos.le h32).trans_lt
    (mul_pos_of_neg_of_neg hneg hd))

/-- For the 32-to-346 arc, incidence forces all the signed facings
apart from three comparisons on facets 015, 1456 and 356. -/
private theorem facet023_cross346_endpoint_facings_aux {x : Fin 7 → ℝ³} (N : NF29 x)
    (h5 : 0 < ⟪(s0x_fac29 N.facets).N 5,x 2-x 0⟫)
    (h7 : 0 < ⟪(s0x_fac29 N.facets).N 7,x 2-x 0⟫)
    (h1 : ⟪(s0x_fac29 N.facets).N 1,x 2-x 3⟫ ≤ 0)
    (h5' : ⟪(s0x_fac29 N.facets).N 5,facet023Cross346 N⟫ ≤ 0)
    (h8 : ⟪(s0x_fac29 N.facets).N 8,facet023Cross346 N⟫ ≤ 0) :
    let face := fun (w : ℝ³) (i : Fin 9) =>
      (if facet023Rim0143Pattern i then 1 else -1) * ⟪(s0x_fac29 N.facets).N i,w⟫
    (∀ i, i ≠ 2 → 0 ≤ face (x 2-x 3) i ∧ 0 ≤ face (facet023Cross346 N) i ∧
      (0 < face (x 2-x 3) i ∨ 0 < face (facet023Cross346 N) i)) ∧
    (⟪(s0x_fac29 N.facets).N 5,facet023Cross346 N⟫ < 0 →
      ∀ i, i ≠ 2 → i ≠ 7 → i ≠ 8 → 0 < face (facet023Cross346 N) i) := by
  let F := s0x_fac29 N.facets
  let u := x 2-x 3
  let v := x 2-x 0
  let w := facet023Cross346 N
  let d := fun i : Fin 9 => fun z : ℝ³ => ⟪F.N i,z⟫
  have hin (i : Fin 9) (j k : Fin 7) (hj : j ∈ s0x_S29 i) (hk : k ∉ s0x_S29 i) :
      0 < d i (x j-x k) := by
    change 0 < ⟪F.N i,x j-x k⟫
    rw [F.inner_sub,F.zero i j hj,zero_sub]
    exact neg_pos.mpr (F.neg i k hk)
  have hout (i : Fin 9) (j k : Fin 7) (hj : j ∉ s0x_S29 i) (hk : k ∈ s0x_S29 i) :
      d i (x j-x k) < 0 := by
    change ⟪F.N i,x j-x k⟫ < 0
    rw [F.inner_sub,F.zero i k hk,sub_zero]
    exact F.neg i j hj
  have hzero (i : Fin 9) (j k : Fin 7) (hj : j ∈ s0x_S29 i) (hk : k ∈ s0x_S29 i) :
      d i (x j-x k) = 0 := by
    change ⟪F.N i,x j-x k⟫ = 0
    rw [F.inner_sub,F.zero i j hj,F.zero i k hk,sub_self]
  have ha : 0 < d 7 v := h7
  have hb : 0 < -d 7 u := neg_pos.mpr (hout 7 2 3 (by decide) (by decide))
  have hw (i : Fin 9) : d i w = d 7 v*d i u + (-d 7 u)*d i v := by
    change ⟪F.N i,facet023Cross346 N⟫ = _
    unfold facet023Cross346
    dsimp only
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    simp only [F,d,u,v,neg_mul,sub_eq_add_neg]
  have pos (i : Fin 9) (h0 : 0 ≤ d i u) (h1 : 0 ≤ d i v)
      (hs : 0 < d i u ∨ 0 < d i v) : 0 < d i w := by
    rw [hw]
    exact hs.elim
      (fun h => add_pos_of_pos_of_nonneg (mul_pos ha h) (mul_nonneg hb.le h1))
      (fun h => add_pos_of_nonneg_of_pos (mul_nonneg ha.le h0) (mul_pos hb h))
  have neg (i : Fin 9) (h0 : d i u ≤ 0) (h1 : d i v < 0) : d i w < 0 := by
    rw [hw]
    exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos ha.le h0) (mul_neg_of_pos_of_neg hb h1)
  have hp0 := hin 0 2 3 (by decide) (by decide)
  have hp4 := hin 4 2 3 (by decide) (by decide)
  have hn3 := hout 3 2 3 (by decide) (by decide)
  have hn7 := hout 7 2 3 (by decide) (by decide)
  have hn8 := hout 8 2 3 (by decide) (by decide)
  have hz6 := hzero 6 2 3 (by decide) (by decide)
  have hn5 : d 5 u < 0 := by
    by_contra! h0
    have hpos := pos 5 h0 h5.le (Or.inr h5)
    exact hpos.not_ge h5'
  have hp0' := pos 0 hp0.le (hzero 0 2 0 (by decide) (by decide)).ge (Or.inl hp0)
  have hn1' := neg 1 h1 (hout 1 2 0 (by decide) (by decide))
  have hn3' := neg 3 hn3.le (hout 3 2 0 (by decide) (by decide))
  have hp4' := pos 4 hp4.le (hin 4 2 0 (by decide) (by decide)).le (Or.inl hp4)
  have hp6' := pos 6 hz6.ge (hin 6 2 0 (by decide) (by decide)).le
    (Or.inr (hin 6 2 0 (by decide) (by decide)))
  dsimp only
  constructor
  · intro i hi
    let face := fun (w : ℝ³) (i : Fin 9) =>
      (if facet023Rim0143Pattern i then 1 else -1) * ⟪F.N i,w⟫
    fin_cases i
    · change 0 ≤ 1*d 0 u ∧ 0 ≤ 1*d 0 w ∧ (0 < 1*d 0 u ∨ 0 < 1*d 0 w)
      simp only [one_mul]
      exact ⟨hp0.le, hp0'.le, Or.inl hp0⟩
    · change 0 ≤ -1*d 1 u ∧ 0 ≤ -1*d 1 w ∧ (0 < -1*d 1 u ∨ 0 < -1*d 1 w)
      simp only [neg_one_mul, neg_nonneg, neg_pos]
      exact ⟨h1, hn1'.le, Or.inr hn1'⟩
    · exact (hi rfl).elim
    · change 0 ≤ -1*d 3 u ∧ 0 ≤ -1*d 3 w ∧ (0 < -1*d 3 u ∨ 0 < -1*d 3 w)
      simp only [neg_one_mul, neg_nonneg, neg_pos]
      exact ⟨hn3.le, hn3'.le, Or.inl hn3⟩
    · change 0 ≤ 1*d 4 u ∧ 0 ≤ 1*d 4 w ∧ (0 < 1*d 4 u ∨ 0 < 1*d 4 w)
      simp only [one_mul]
      exact ⟨hp4.le, hp4'.le, Or.inl hp4⟩
    · change 0 ≤ -1*d 5 u ∧ 0 ≤ -1*d 5 w ∧ (0 < -1*d 5 u ∨ 0 < -1*d 5 w)
      simp only [neg_one_mul, neg_nonneg, neg_pos]
      exact ⟨hn5.le, h5', Or.inl hn5⟩
    · change 0 ≤ 1*d 6 u ∧ 0 ≤ 1*d 6 w ∧ (0 < 1*d 6 u ∨ 0 < 1*d 6 w)
      simp only [one_mul]
      exact ⟨hz6.ge, hp6'.le, Or.inr hp6'⟩
    · change 0 ≤ -1*d 7 u ∧ 0 ≤ -1*d 7 w ∧ (0 < -1*d 7 u ∨ 0 < -1*d 7 w)
      simp only [neg_one_mul, neg_nonneg, neg_pos]
      exact ⟨hn7.le, (facet023Cross346_faces N).2.le, Or.inl hn7⟩
    · change 0 ≤ -1*d 8 u ∧ 0 ≤ -1*d 8 w ∧ (0 < -1*d 8 u ∨ 0 < -1*d 8 w)
      simp only [neg_one_mul, neg_nonneg, neg_pos]
      exact ⟨hn8.le, h8, Or.inl hn8⟩
  · intro hs5 i hi2 hi7 hi8
    fin_cases i
    · change 0 < 1*d 0 w
      simpa only [one_mul] using hp0'
    · change 0 < -1*d 1 w
      simpa only [neg_one_mul,neg_pos] using hn1'
    · exact (hi2 rfl).elim
    · change 0 < -1*d 3 w
      simpa only [neg_one_mul,neg_pos] using hn3'
    · change 0 < 1*d 4 w
      simpa only [one_mul] using hp4'
    · change 0 < -1*d 5 w
      simpa only [neg_one_mul,neg_pos] using hs5
    · change 0 < 1*d 6 w
      simpa only [one_mul] using hp6'
    · exact (hi7 rfl).elim
    · exact (hi8 rfl).elim

theorem facet023_cross346_endpoint_facings {x : Fin 7 → ℝ³} (N : NF29 x)
    (h5 : 0 < ⟪(s0x_fac29 N.facets).N 5,x 2-x 0⟫)
    (h7 : 0 < ⟪(s0x_fac29 N.facets).N 7,x 2-x 0⟫)
    (h1 : ⟪(s0x_fac29 N.facets).N 1,x 2-x 3⟫ ≤ 0)
    (h5' : ⟪(s0x_fac29 N.facets).N 5,facet023Cross346 N⟫ ≤ 0)
    (h8 : ⟪(s0x_fac29 N.facets).N 8,facet023Cross346 N⟫ ≤ 0) :
    let face := fun (w : ℝ³) (i : Fin 9) =>
      (if facet023Rim0143Pattern i then 1 else -1) * ⟪(s0x_fac29 N.facets).N i,w⟫
    ∀ i, i ≠ 2 → 0 ≤ face (x 2-x 3) i ∧ 0 ≤ face (facet023Cross346 N) i ∧
      (0 < face (x 2-x 3) i ∨ 0 < face (facet023Cross346 N) i) :=
  (facet023_cross346_endpoint_facings_aux N h5 h7 h1 h5' h8).1

/-- Exact affine inequalities for the three remaining facings of the
32-to-346 arc. The common positive frame factors cancel. -/
theorem facet023_cross346_three_facings_iff {x : Fin 7 → ℝ³} (N : NF29 x) :
    let F := s0x_fac29 N.facets
    let A := N.t*((N.a2+N.h2)-(N.a0+N.h0))+(1-N.s)*(N.b2-N.b0)
    let B := N.t*(1-N.a2-N.h2)+(N.s-1)*N.b2
    let C := (1-N.t)*(N.a2-N.a0)+N.s*((N.b2+N.h2)-(N.b0+N.h0))
    (⟪F.N 1,x 2-x 3⟫ ≤ 0 ∧ ⟪F.N 5,facet023Cross346 N⟫ ≤ 0 ∧
      ⟪F.N 8,facet023Cross346 N⟫ ≤ 0) ↔
    (N.a0*N.h2-N.a2*N.h0-N.a0 ≤ 0 ∧ A*(1-N.h2)+B*(N.h0-N.h2) ≤ 0 ∧
      A*((1-N.t)*N.a2+N.s*(N.b2+N.h2-1))+B*C ≤ 0) := by
  dsimp only
  let F := s0x_fac29 N.facets
  let A := N.t*((N.a2+N.h2)-(N.a0+N.h0))+(1-N.s)*(N.b2-N.b0)
  let B := N.t*(1-N.a2-N.h2)+(N.s-1)*N.b2
  let C := (1-N.t)*(N.a2-N.a0)+N.s*((N.b2+N.h2)-(N.b0+N.h0))
  have e1 : ⟪F.N 1,x 2-x 3⟫ = N.D^2 * (N.a0*N.h2-N.a2*N.h0-N.a0) := by
    rw [F.inner_sub]
    change N.f015.f (x 2) - N.f015.f (x 3) = _
    simp only [NF29.f015,Face16.ofPoly]
    nf29_simp N
    simp only [det3c,NF29.D]
    ring
  have e7u : ⟪F.N 7,x 2-x 3⟫ = N.D^2 * (-B) := by
    rw [F.inner_sub]
    change N.f346.f (x 2) - N.f346.f (x 3) = _
    simp only [NF29.f346,Face16.ofPoly]
    nf29_simp N
    simp only [det3c,NF29.D,B]
    ring
  have e7v : ⟪F.N 7,x 2-x 0⟫ = N.D^2 * (A) := by
    rw [F.inner_sub]
    change N.f346.f (x 2) - N.f346.f (x 0) = _
    simp only [NF29.f346,Face16.ofPoly]
    nf29_simp N
    simp only [det3c,NF29.D,A]
    ring
  have e5u : ⟪F.N 5,x 2-x 3⟫ = N.D^2 * (1-N.h2) := by
    rw [F.inner_sub]
    change N.f1456.f (x 2) - N.f1456.f (x 3) = _
    simp only [NF29.f1456,Face16.ofPoly]
    nf29_simp N
    simp only [det3c,NF29.D]
    ring
  have e5v : ⟪F.N 5,x 2-x 0⟫ = N.D^2 * (N.h0-N.h2) := by
    rw [F.inner_sub]
    change N.f1456.f (x 2) - N.f1456.f (x 0) = _
    simp only [NF29.f1456,Face16.ofPoly]
    nf29_simp N
    simp only [det3c,NF29.D]
    ring
  have e8u : ⟪F.N 8,x 2-x 3⟫ = N.D^2 * ((1-N.t)*N.a2+N.s*(N.b2+N.h2-1)) := by
    rw [F.inner_sub]
    change N.f356.f (x 2) - N.f356.f (x 3) = _
    simp only [NF29.f356,Face16.ofPoly]
    nf29_simp N
    simp only [det3c,NF29.D]
    ring
  have e8v : ⟪F.N 8,x 2-x 0⟫ = N.D^2 * (C) := by
    rw [F.inner_sub]
    change N.f356.f (x 2) - N.f356.f (x 0) = _
    simp only [NF29.f356,Face16.ofPoly]
    nf29_simp N
    simp only [det3c,NF29.D,C]
    ring
  have e5 : ⟪F.N 5,facet023Cross346 N⟫ =
      N.D^4 * (A*(1-N.h2)+B*(N.h0-N.h2)) := by
    change ⟪F.N 5, ⟪F.N 7,x 2-x 0⟫ • (x 2-x 3) -
      ⟪F.N 7,x 2-x 3⟫ • (x 2-x 0)⟫ = _
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,e7u,e7v,e5u,e5v]
    ring
  have e8 : ⟪F.N 8,facet023Cross346 N⟫ =
      N.D^4 * (A*((1-N.t)*N.a2+N.s*(N.b2+N.h2-1))+B*C) := by
    change ⟪F.N 8, ⟪F.N 7,x 2-x 0⟫ • (x 2-x 3) -
      ⟪F.N 7,x 2-x 3⟫ • (x 2-x 0)⟫ = _
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,e7u,e7v,e8u,e8v]
    ring
  change (⟪F.N 1,x 2-x 3⟫ ≤ 0 ∧ ⟪F.N 5,facet023Cross346 N⟫ ≤ 0 ∧
      ⟪F.N 8,facet023Cross346 N⟫ ≤ 0) ↔
    (N.a0*N.h2-N.a2*N.h0-N.a0 ≤ 0 ∧ A*(1-N.h2)+B*(N.h0-N.h2) ≤ 0 ∧
      A*((1-N.t)*N.a2+N.s*(N.b2+N.h2-1))+B*C ≤ 0)
  have hD : 0 < N.D^2 := sq_pos_of_ne_zero N.hD
  have hD4 : 0 < N.D^4 := by rw [show (4 : ℕ) = 2*2 by decide,pow_mul]; exact pow_pos hD 2
  have cancel {p : ℝ} (hp : 0 < p) (r : ℝ) : p*r ≤ 0 ↔ r ≤ 0 :=
    ⟨fun h => le_of_not_gt fun hr => (mul_pos hp hr).not_ge h,
      mul_nonpos_of_nonneg_of_nonpos hp.le⟩
  simp only [e1,e5,e8,cancel hD,cancel hD4]

/-- In the existing shape invariants, the 356 crossing condition is a
product comparison, and the 1456 condition compares the height excesses. -/
theorem facet023_cross346_three_facings_invariants {x : Fin 7 → ℝ³} (N : NF29 x) :
    let F := s0x_fac29 N.facets
    let P := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
    let Q := NF29.P2_sp N.a2 N.b2 N.h2 N.s N.t
    let D := NF29.D234_sp N.a2 N.b2 N.h2 N.s N.t
    let E := NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t
    (⟪F.N 1,x 2-x 3⟫ ≤ 0 ∧ ⟪F.N 5,facet023Cross346 N⟫ ≤ 0 ∧
      ⟪F.N 8,facet023Cross346 N⟫ ≤ 0) ↔
    N.a0*(N.h2-1) ≤ N.a2*N.h0 ∧ D*(N.h0-1) ≤ P*(N.h2-1) ∧ D*E ≤ P*Q := by
  have he := facet023_cross346_three_facings_iff N
  dsimp only at he ⊢
  rw [he]
  dsimp only [NF29.P0_sp,NF29.P2_sp,NF29.D234_sp,NF29.D035_sp]
  constructor <;> rintro ⟨h1,h5,h8⟩
  · exact ⟨by nlinarith only [h1], by nlinarith only [h5], by nlinarith only [h8]⟩
  · exact ⟨by nlinarith only [h1], by nlinarith only [h5], by nlinarith only [h8]⟩

/-- The forward fourth-edge branch supplies the 1456 guard. The
sign of the weighted 02 shape coordinates suffices for the 356 guard. -/
theorem Chamber29Remaining.facet023_cross346_forward_guards {x : Fin 7 → ℝ³}
    {N : NF29 x} (h : Chamber29Remaining N) (hs : N.s < 1)
    (h012 : (1-N.s)*N.P5 < N.t*N.P4)
    (h346 : 0 < N.t*((N.a2+N.h2)-(N.a0+N.h0))+(1-N.s)*(N.b2-N.b0))
    (hcoord : N.s*N.b2 ≤ N.t*N.a2)
    (h015 : N.a0*(N.h2-1) ≤ N.a2*N.h0) :
    ⟪(s0x_fac29 N.facets).N 1,x 2-x 3⟫ ≤ 0 ∧
      ⟪(s0x_fac29 N.facets).N 5,facet023Cross346 N⟫ ≤ 0 ∧
      ⟪(s0x_fac29 N.facets).N 8,facet023Cross346 N⟫ ≤ 0 := by
  let P := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let Q := NF29.P2_sp N.a2 N.b2 N.h2 N.s N.t
  let D := NF29.D234_sp N.a2 N.b2 N.h2 N.s N.t
  let E := NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t
  have hD : 0 < D := by
    dsimp only [D,NF29.D234_sp]
    linarith only [N.d234]
  have hP : 0 < P := by
    have hPD : 0 < P-D := by
      dsimp only [P,D,NF29.P0_sp,NF29.D234_sp]
      nlinarith only [h346]
    linarith only [hPD,hD]
  have hheight : D*(N.h0-1) ≤ P*(N.h2-1) := by
    have he : P*(N.h2-1)-D*(N.h0-1) = (1-N.s)*N.dG4-N.t*N.dG := by
      dsimp only [P,D,NF29.P0_sp,NF29.D234_sp,NF29.dG4,NF29.dG]
      ring
    linarith only [he,h.fourthEdge_023_negative N hs h012]
  have hprod : D*E ≤ P*Q := by
    have hbal : N.t*(P*Q-D*E) =
        (N.s+N.t-1)*(P*(N.t*N.a2-N.s*N.b2)+D*(N.s*N.b0-N.t*N.a0)) := by
      dsimp only [P,Q,D,E,NF29.P0_sp,NF29.P2_sp,NF29.D234_sp,NF29.D035_sp]
      ring
    have hlat : 0 < N.s*N.b0-N.t*N.a0 :=
      sub_pos.mpr ((mul_neg_of_pos_of_neg N.ht N.ha0).trans (mul_pos N.hs h.1.2.1))
    have hp := mul_pos (sub_pos.mpr N.hst)
      (add_pos_of_nonneg_of_pos (mul_nonneg hP.le (sub_nonneg.mpr hcoord)) (mul_pos hD hlat))
    rw [← hbal] at hp
    exact (sub_pos.mp ((mul_pos_iff_of_pos_left N.ht).mp hp)).le
  exact (facet023_cross346_three_facings_invariants N).mpr ⟨h015,hheight,hprod⟩

/-- For depth tests on the 346 crossing, the frame scale cancels.
The coefficients of segments 32 and 02 are respectively P0 - D234 and D234. -/
theorem facet023Cross346_inner_eq {x : Fin 7 → ℝ³} (N : NF29 x) (y : ℝ³) :
    let P := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
    let D := NF29.D234_sp N.a2 N.b2 N.h2 N.s N.t
    ⟪y,facet023Cross346 N⟫ =
      N.D^2*((P-D)*⟪y,x 2-x 3⟫+D*⟪y,x 2-x 0⟫) := by
  let F := s0x_fac29 N.facets
  let P := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let D := NF29.D234_sp N.a2 N.b2 N.h2 N.s N.t
  change ⟪y,facet023Cross346 N⟫ = N.D^2*((P-D)*⟪y,x 2-x 3⟫+D*⟪y,x 2-x 0⟫)
  have h32 : ⟪F.N 7,x 2-x 3⟫ = -N.D^2*D := by
    rw [F.inner_sub]
    change N.f346.f (x 2) - N.f346.f (x 3) = _
    simp only [NF29.f346,Face16.ofPoly]
    nf29_simp N
    simp only [det3c,NF29.D,D,NF29.D234_sp]
    ring
  have h02 : ⟪F.N 7,x 2-x 0⟫ = N.D^2*(P-D) := by
    rw [F.inner_sub]
    change N.f346.f (x 2) - N.f346.f (x 0) = _
    simp only [NF29.f346,Face16.ofPoly]
    nf29_simp N
    simp only [det3c,NF29.D,D,P,NF29.D234_sp,NF29.P0_sp]
    ring
  change ⟪y, ⟪F.N 7,x 2-x 0⟫ • (x 2-x 3) - ⟪F.N 7,x 2-x 3⟫ • (x 2-x 0)⟫ = _
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,h32,h02]
  ring

/-- Express the 346 crossing in the two edges from vertex 6.
Multiplication by t avoids divisions in both shape coefficients. -/
theorem facet023Cross346_corner_inner_eq {x : Fin 7 → ℝ³} (N : NF29 x) (y : ℝ³) :
    let P := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
    let D := NF29.D234_sp N.a2 N.b2 N.h2 N.s N.t
    let T := N.t*(P*(N.h2-1)-D*(N.h0-1))
    let L := D*(N.b0+N.t*(N.h0-1))-P*(N.b2+N.t*(N.h2-1))
    let u := x 3-x 6
    let v := x 4-x 6
    N.t*⟪y,facet023Cross346 N⟫ =
      N.D^2*(T*⟪y,u⟫+L*⟪y,v⟫) := by
  let P := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let D := NF29.D234_sp N.a2 N.b2 N.h2 N.s N.t
  let T := N.t*(P*(N.h2-1)-D*(N.h0-1))
  let L := D*(N.b0+N.t*(N.h0-1))-P*(N.b2+N.t*(N.h2-1))
  let u := x 3-x 6
  let v := x 4-x 6
  have hv : N.t • ((P-D) • (x 2-x 3)+D • (x 2-x 0)) = T • u+L • v := by
    dsimp only [P,D,T,L,u,v,NF29.P0_sp,NF29.D234_sp]
    nf29_vec N
  have he := facet023Cross346_inner_eq N y
  change ⟪y,facet023Cross346 N⟫ =
    N.D^2*((P-D)*⟪y,x 2-x 3⟫+D*⟪y,x 2-x 0⟫) at he
  have hr := congrArg (fun w : ℝ³ => ⟪y,w⟫) hv
  simp only [inner_add_right,real_inner_smul_right] at hr
  change N.t*⟪y,facet023Cross346 N⟫ = N.D^2*(T*⟪y,u⟫+L*⟪y,v⟫)
  rw [he, mul_left_comm, hr]

/-- Above the t-wall, a positive fourth-edge depth gives the 14
comparison whenever the crossing lies in the corner cone. -/
theorem facet023Cross346_depth14_of_corner {x : Fin 7 → ℝ³} (N : NF29 x)
    (hOB : H29K1.OB6 x) (ht : 1 < N.t)
    (hcone : let P := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
      let D := NF29.D234_sp N.a2 N.b2 N.h2 N.s N.t
      0 ≤ N.t*(P*(N.h2-1)-D*(N.h0-1)) ∧
        0 ≤ D*(N.b0+N.t*(N.h0-1))-P*(N.b2+N.t*(N.h2-1)))
    (h4 : 0 < ⟪x 4-x 6,facet023Cross346 N⟫) :
    ⟪x 1-x 4,facet023Cross346 N⟫ < 0 := by
  let w := facet023Cross346 N
  have he := facet023Cross346_corner_inner_eq N (x 5-x 6)
  have hn5 : ⟪x 5-x 6,w⟫ ≤ 0 := by
    have hu : ⟪x 5-x 6,x 3-x 6⟫ ≤ 0 := by rw [real_inner_comm]; exact hOB.2.1
    have hv : ⟪x 5-x 6,x 4-x 6⟫ ≤ 0 := by rw [real_inner_comm]; exact hOB.2.2
    dsimp only at he hcone
    have hn := add_nonpos (mul_nonpos_of_nonneg_of_nonpos hcone.1 hu)
      (mul_nonpos_of_nonneg_of_nonpos hcone.2 hv)
    have hn' := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg N.D) hn
    rw [← he] at hn'
    exact le_of_not_gt fun hp => (mul_pos N.ht hp).not_ge hn'
  have hvec : (N.s+N.t-1) • (x 1-x 4) =
      (1-N.t) • (x 4-x 6)+N.t • (x 5-x 6) := by nf29_vec N
  have hrow := congrArg (fun y : ℝ³ => ⟪y,w⟫) hvec
  simp only [real_inner_smul_left,inner_add_left] at hrow
  have hn : (N.s+N.t-1)*⟪x 1-x 4,w⟫ < 0 := by
    rw [hrow]
    exact add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos (sub_neg.mpr ht) h4)
      (mul_nonpos_of_nonneg_of_nonpos N.ht.le hn5)
  exact lt_of_not_ge fun hp => hn.not_ge (mul_nonneg (sub_nonneg.mpr N.hst.le) hp)

/-- Above the wall, a nonpositive 34 row in the corner cone forces
the 14 order. A nonzero crossing cannot have both generating edges
at nonpositive depth. -/
theorem facet023Cross346_depth14_of_nonpositive34 {x : Fin 7 → ℝ³} (N : NF29 x)
    (hOB : H29K1.OB6 x) (ht : 1 < N.t) (hw : facet023Cross346 N ≠ 0)
    (hcone : let P := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
      let D := NF29.D234_sp N.a2 N.b2 N.h2 N.s N.t
      0 ≤ N.t*(P*(N.h2-1)-D*(N.h0-1)) ∧
        0 ≤ D*(N.b0+N.t*(N.h0-1))-P*(N.b2+N.t*(N.h2-1)))
    (h34 : ⟪x 3-x 4,facet023Cross346 N⟫ ≤ 0) :
    ⟪x 1-x 4,facet023Cross346 N⟫ < 0 := by
  apply facet023Cross346_depth14_of_corner N hOB ht hcone
  let w := facet023Cross346 N
  by_contra! hv
  have hu : ⟪x 3-x 6,w⟫ ≤ 0 := by
    have hdiff : ⟪x 3-x 4,w⟫ ≤ 0 := h34
    simp only [inner_sub_left,sub_nonpos] at hdiff
    simp only [inner_sub_left] at hv ⊢
    linarith only [hdiff,hv]
  have he := facet023Cross346_corner_inner_eq N w
  have hD : 0 ≤ N.D^2 := sq_nonneg _
  have hu' : ⟪w,x 3-x 6⟫ ≤ 0 := by rw [real_inner_comm]; exact hu
  have hv' : ⟪w,x 4-x 6⟫ ≤ 0 := by rw [real_inner_comm]; exact hv
  dsimp only at he hcone
  have hn := mul_nonpos_of_nonneg_of_nonpos hD
    (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hcone.1 hu')
      (mul_nonpos_of_nonneg_of_nonpos hcone.2 hv'))
  rw [← he] at hn
  exact (mul_pos N.ht (real_inner_self_pos.mpr hw)).not_ge hn

/-- The corner crossing has positive fourth-edge depth when the
weighted length of edge 46 dominates the weighted length of edge 36.
This includes equality and permits either unweighted length ordering. -/
theorem facet023Cross346_depth46_of_weighted_length {x : Fin 7 → ℝ³} (N : NF29 x)
    (hw : facet023Cross346 N ≠ 0)
    (hmetric : let P := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
      let D := NF29.D234_sp N.a2 N.b2 N.h2 N.s N.t
      let T := N.t*(P*(N.h2-1)-D*(N.h0-1))
      let L := D*(N.b0+N.t*(N.h0-1))-P*(N.b2+N.t*(N.h2-1))
      0 ≤ L ∧ T^2*⟪x 3-x 6,x 3-x 6⟫ ≤ L^2*⟪x 4-x 6,x 4-x 6⟫) :
    0 < ⟪x 4-x 6,facet023Cross346 N⟫ := by
  let P := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let D := NF29.D234_sp N.a2 N.b2 N.h2 N.s N.t
  let T := N.t*(P*(N.h2-1)-D*(N.h0-1))
  let L := D*(N.b0+N.t*(N.h0-1))-P*(N.b2+N.t*(N.h2-1))
  let u := x 3-x 6
  let v := x 4-x 6
  let w := facet023Cross346 N
  let q := T • u+L • v
  have hrep (y : ℝ³) : N.t*⟪y,w⟫ = N.D^2*⟪y,q⟫ := by
    have he := facet023Cross346_corner_inner_eq N y
    simpa only [q,w,inner_add_right,real_inner_smul_right] using he
  have hq : q ≠ 0 := by
    intro he
    have hp := hrep w
    rw [he,inner_zero_right,mul_zero] at hp
    exact (mul_pos N.ht (real_inner_self_pos.mpr hw)).ne' hp
  have hbal : 2*L*⟪v,q⟫ = ⟪q,q⟫+L^2*⟪v,v⟫-T^2*⟪u,u⟫ := by
    simp only [q,inner_add_left,inner_add_right,real_inner_smul_left,
      real_inner_smul_right, real_inner_comm v u]
    ring
  have hlen : T^2*⟪u,u⟫ ≤ L^2*⟪v,v⟫ := hmetric.2
  have hp : 0 < 2*L*⟪v,q⟫ := by
    linarith only [hbal,hlen,real_inner_self_pos.mpr hq]
  have hqv : 0 < ⟪v,q⟫ :=
    lt_of_not_ge fun hn => hp.not_ge
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) hmetric.1) hn)
  have hpos : 0 < N.D^2*⟪v,q⟫ := mul_pos (sq_pos_of_ne_zero N.hD) hqv
  rw [← hrep v] at hpos
  exact lt_of_not_ge fun hn => hpos.not_ge (mul_nonpos_of_nonneg_of_nonpos N.ht.le hn)

/-- The weak 41 order bounds the 30 depth gap through the affine
relations for vertices 1 and 0. -/
theorem facet023_depth30_bound_of_depth41 {x : Fin 7 → ℝ³} (N : NF29 x)
    (hb : 0 < N.b0) (w : ℝ³)
    (h41 : ⟪x 4,w⟫ ≤ ⟪x 1,w⟫) :
    let z := fun i : Fin 7 => ⟪x i-x 6,w⟫
    N.t*(N.h0-1)*(z 3-z 4) - N.b0*z 4 ≤ N.t*(z 0-z 3) := by
  let z := fun i : Fin 7 => ⟪x i-x 6,w⟫
  have h41' : z 4 ≤ z 1 := by
    dsimp only [z]
    simp only [inner_sub_left]
    linarith only [h41]
  have h45 : -z 4 ≤ N.t*(z 5-z 4) := by
    have hvec : (N.s+N.t-1) • (x 1-x 4) =
        (1-N.t) • (x 4-x 6)+N.t • (x 5-x 6) := by nf29_vec N
    have hr := congrArg (fun y : ℝ³ => ⟪y,w⟫) hvec
    simp only [real_inner_smul_left,inner_add_left,inner_sub_left (x 1) (x 4) w] at hr
    have hdiff : 0 ≤ ⟪x 1,w⟫-⟪x 4,w⟫ := sub_nonneg.mpr h41
    have hpos := mul_nonneg (sub_nonneg.mpr N.hst.le) hdiff
    change (N.s+N.t-1)*(⟪x 1,w⟫-⟪x 4,w⟫) = (1-N.t)*z 4+N.t*z 5 at hr
    linarith only [hr,hpos]
  let δ := 1-N.a0-N.b0-N.h0
  have hδ : 0 < δ := by dsimp only [δ]; linarith only [N.t345_0]
  have hvec : x 0-x 6 = N.a0 • (x 4-x 6)+N.b0 • (x 5-x 6)+
      N.h0 • (x 3-x 6)+δ • (x 1-x 6) := by
    dsimp only [δ]
    nf29_vec N
  have hr := congrArg (fun y : ℝ³ => ⟪y,w⟫) hvec
  simp only [real_inner_smul_left,inner_add_left] at hr
  change z 0 = N.a0*z 4+N.b0*z 5+N.h0*z 3+δ*z 1 at hr
  have hq := mul_le_mul_of_nonneg_left h45 hb.le
  have hq' := mul_nonneg (mul_nonneg N.ht.le hδ.le) (sub_nonneg.mpr h41')
  have he : δ+N.a0+N.b0+N.h0 = 1 := by dsimp only [δ]; ring
  have he' := congrArg (fun r : ℝ => N.t*z 4*r) he
  have hr' := congrArg (fun r : ℝ => N.t*r) hr
  change N.t*(N.h0-1)*(z 3-z 4)-N.b0*z 4 ≤ N.t*(z 0-z 3)
  nlinarith only [hq,hq',he',hr']

/-- With the third edge at positive depth and the fourth at
nonpositive depth, the weak 41 order forces 0 above 3. -/
private theorem facet023_depth30_of_corner_signs {x : Fin 7 → ℝ³} (N : NF29 x)
    (hh : 1 < N.h0) (hb : 0 < N.b0) (w : ℝ³)
    (h41 : ⟪x 4,w⟫ ≤ ⟪x 1,w⟫)
    (h3 : 0 < ⟪x 3-x 6,w⟫) (h4 : ⟪x 4-x 6,w⟫ ≤ 0) :
    ⟪x 3,w⟫ < ⟪x 0,w⟫ := by
  let z := fun i : Fin 7 => ⟪x i-x 6,w⟫
  have hr := facet023_depth30_bound_of_depth41 N hb w h41
  change N.t*(N.h0-1)*(z 3-z 4)-N.b0*z 4 ≤ N.t*(z 0-z 3) at hr
  have hp := mul_pos (mul_pos N.ht (sub_pos.mpr hh)) (sub_pos.mpr (h4.trans_lt h3))
  have hq := mul_nonpos_of_nonneg_of_nonpos hb.le h4
  have ht : 0 < N.t*(z 0-z 3) := by linarith only [hr,hp,hq]
  have hz := sub_pos.mp ((mul_pos_iff_of_pos_left N.ht).mp ht)
  dsimp only [z] at hz
  simp only [inner_sub_left] at hz
  linarith only [hz]

/-- The 02 low diagonal places segment 32 strictly on the successful
side of the 30 row. Otherwise both angles at 2 and 3 of triangle 023
would be nonacute. -/
theorem Chamber29Remaining.segment32_depth30 {x : Fin 7 → ℝ³} {N : NF29 x}
    (h : Chamber29Remaining N) (hh : N.h2 < N.h0)
    (h346 : 0 < N.t*((N.a2+N.h2)-(N.a0+N.h0))+(1-N.s)*(N.b2-N.b0))
    (h356 : 0 < (1-N.t)*(N.a2-N.a0)+N.s*((N.b2+N.h2)-(N.b0+N.h0))) :
    ⟪x 3-x 0,x 2-x 3⟫ < 0 := by
  have hlow := (h.segment02_1235_low25 hh h346 h356).2.2.1
  have hnonneg : 0 ≤ ⟪x 3-x 2,x 2-x 0⟫ := by
    rw [inner_sub_left,sub_nonneg]
    exact hlow
  have hpos : 0 < ⟪x 2-x 3,x 2-x 3⟫ :=
    real_inner_self_pos.mpr (sub_ne_zero.mpr (N.inj.ne (by decide)))
  have he : ⟪x 3-x 0,x 2-x 3⟫ =
      -⟪x 2-x 3,x 2-x 3⟫-⟪x 3-x 2,x 2-x 0⟫ := by
    simp only [Minimality.Split.inner3,PiLp.sub_apply]
    ring
  rw [he]
  linarith only [hpos,hnonneg]

/-- The 32 endpoint supplies the second strict depth comparison,
while the crossing makes the first strict. An interior point then
has both strict comparisons, including when 01 ties at 32. -/
theorem Chamber29Remaining.rupert_of_facet023_cross346_of_depth01
    {x : Fin 7 → ℝ³} {N : NF29 x} (h : Chamber29Remaining N) (hh : N.h2 < N.h0)
    (h346 : 0 < N.t*((N.a2+N.h2)-(N.a0+N.h0))+(1-N.s)*(N.b2-N.b0))
    (h356 : 0 < (1-N.t)*(N.a2-N.a0)+N.s*((N.b2+N.h2)-(N.b0+N.h0)))
    (hf : let face := fun (w : ℝ³) (i : Fin 9) =>
        (if facet023Rim0143Pattern i then 1 else -1) * ⟪(s0x_fac29 N.facets).N i,w⟫
      ∀ i, i ≠ 2 → 0 ≤ face (x 2-x 3) i ∧ 0 ≤ face (facet023Cross346 N) i ∧
        (0 < face (x 2-x 3) i ∨ 0 < face (facet023Cross346 N) i))
    (h01 : ⟪x 0-x 1,x 2-x 3⟫ ≤ 0) :
    IsRupert (Finset.univ.image x) := by
  let F := s0x_fac29 N.facets
  let u := x 2-x 3
  let v := facet023Cross346 N
  let row := fun (w : ℝ³) (i : Fin 2) =>
    if i = 0 then ⟪x 0-x 1,w⟫ else ⟪x 3-x 0,w⟫
  have hu : ⟪F.N 2,u⟫ = 0 := by
    change ⟪F.N 2,x 2-x 3⟫ = 0
    rw [F.inner_sub, F.zero 2 2 (by decide), F.zero 2 3 (by decide), sub_self]
  apply isRupert_of_facet023_rim0143_endpoints_row N u v 1 hu
    (facet023Cross346_faces N).1 hf
  change ¬ (ArcEnvelope.H1 (row u) (row v) ∨ ArcEnvelope.H2 (row u) (row v))
  have ha0 : row u 0 ≤ 0 := h01
  have ha1 : row u 1 < 0 := h.segment32_depth30 hh h346 h356
  have hb0 : row v 0 < 0 := h.facet023Cross346_depth01 hh h346 h356 h01
  rintro (⟨i,hi,hj⟩ | ⟨i,j,hi,hj,hdet⟩)
  · fin_cases i
    · exact hb0.not_ge hj
    · exact ha1.not_ge hi
  · fin_cases i <;> fin_cases j
    · exact hb0.not_ge hj
    · have hz : row u 0 = 0 := le_antisymm ha0 hi
      have hp := mul_pos_of_neg_of_neg ha1 hb0
      change row u 1*row v 0 ≤ row u 0*row v 1 at hdet
      rw [hz,zero_mul] at hdet
      exact hp.not_ge hdet
    · exact ha1.not_ge hi
    · exact ha1.not_ge hi

/-- The affine forward guards and the weak 01 order at 32 suffice.
The crossing depth orders and all corner metric branches are covered. -/
theorem Chamber29Remaining.rupert_of_facet023_forward_depth01
    {x : Fin 7 → ℝ³} {N : NF29 x} (h : Chamber29Remaining N) (hh : N.h2 < N.h0)
    (hs : N.s < 1)
    (h012 : (1-N.s)*N.P5 < N.t*N.P4)
    (h346 : 0 < N.t*((N.a2+N.h2)-(N.a0+N.h0))+(1-N.s)*(N.b2-N.b0))
    (h356 : 0 < (1-N.t)*(N.a2-N.a0)+N.s*((N.b2+N.h2)-(N.b0+N.h0)))
    (hcoord : N.s*N.b2 ≤ N.t*N.a2)
    (h015 : N.a0*(N.h2-1) ≤ N.a2*N.h0)
    (h01 : ⟪x 0-x 1,x 2-x 3⟫ ≤ 0) :
    IsRupert (Finset.univ.image x) := by
  obtain ⟨hf1,hf5,hf8⟩ := h.facet023_cross346_forward_guards hs h012 h346 hcoord h015
  obtain ⟨hp5,hp7,_⟩ := capSegment02_facings N hh h346 h356
  exact h.rupert_of_facet023_cross346_of_depth01 hh h346 h356
    (facet023_cross346_endpoint_facings N hp5 hp7 hf1 hf5 hf8) h01

/-- At the crossing, a weak 34 order suffices in the obtuse corner
cone above the wall. The 14 row supplies the strict comparison
even at a 34 tie, independently of the 30 threshold. -/
theorem Chamber29Remaining.rupert_of_facet023_forward_cross_depth34
    {x : Fin 7 → ℝ³} {N : NF29 x} (h : Chamber29Remaining N) (hh : N.h2 < N.h0)
    (hs : N.s < 1)
    (h012 : (1-N.s)*N.P5 < N.t*N.P4)
    (h346 : 0 < N.t*((N.a2+N.h2)-(N.a0+N.h0))+(1-N.s)*(N.b2-N.b0))
    (h356 : 0 < (1-N.t)*(N.a2-N.a0)+N.s*((N.b2+N.h2)-(N.b0+N.h0)))
    (hcoord : N.s*N.b2 ≤ N.t*N.a2)
    (h015 : N.a0*(N.h2-1) ≤ N.a2*N.h0)
    (hOB : H29K1.OB6 x) (ht : 1 < N.t)
    (hcone : let P := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
      let D := NF29.D234_sp N.a2 N.b2 N.h2 N.s N.t
      0 ≤ N.t*(P*(N.h2-1)-D*(N.h0-1)) ∧
        0 ≤ D*(N.b0+N.t*(N.h0-1))-P*(N.b2+N.t*(N.h2-1)))
    (h01 : ⟪x 0-x 1,facet023Cross346 N⟫ < 0)
    (h34 : ⟪x 3-x 4,facet023Cross346 N⟫ ≤ 0) :
    IsRupert (Finset.univ.image x) := by
  have hw : facet023Cross346 N ≠ 0 := by
    intro he
    rw [he,inner_zero_right] at h01
    exact (lt_irrefl _ h01)
  obtain ⟨hf1,hf5,hf8⟩ := h.facet023_cross346_forward_guards hs h012 h346 hcoord h015
  obtain ⟨hp5,hp7,_⟩ := capSegment02_facings N hh h346 h356
  exact isRupert_of_facet023_rim0143_cross346_strict_row N 2
    (facet023_cross346_endpoint_facings N hp5 hp7 hf1 hf5 hf8) h01
    (facet023Cross346_depth14_of_nonpositive34 N hOB ht hw hcone h34)

/-- After 01 changes sign, any opposite row that is strictly
negative at the 01 tie stays negative just beyond the tie. -/
theorem isRupert_of_facet023_cross346_at_depth01_tie
    {x : Fin 7 → ℝ³} (N : NF29 x) (q : Fin 3)
    (hf : let face := fun (w : ℝ³) (i : Fin 9) =>
        (if facet023Rim0143Pattern i then 1 else -1) * ⟪(s0x_fac29 N.facets).N i,w⟫
      ∀ i, i ≠ 2 → 0 ≤ face (x 2-x 3) i ∧ 0 ≤ face (facet023Cross346 N) i ∧
        (0 < face (x 2-x 3) i ∨ 0 < face (facet023Cross346 N) i))
    (ha : 0 < ⟪x 0-x 1,x 2-x 3⟫)
    (hb : ⟪x 0-x 1,facet023Cross346 N⟫ < 0)
    (hd : let r := facet023OppositeDepthRow (x := x) q
      ⟪x 0-x 1,x 2-x 3⟫ * ⟪r,facet023Cross346 N⟫ <
        ⟪r,x 2-x 3⟫ * ⟪x 0-x 1,facet023Cross346 N⟫) :
    IsRupert (Finset.univ.image x) := by
  let F := s0x_fac29 N.facets
  let u := x 2-x 3
  let v := facet023Cross346 N
  let r := facet023OppositeDepthRow (x := x) q
  let row := fun (w : ℝ³) (i : Fin 2) => if i = 0 then ⟪x 0-x 1,w⟫ else ⟪r,w⟫
  have hu : ⟪F.N 2,u⟫ = 0 := by
    change ⟪F.N 2,x 2-x 3⟫ = 0
    rw [F.inner_sub, F.zero 2 2 (by decide), F.zero 2 3 (by decide), sub_self]
  apply isRupert_of_facet023_rim0143_endpoints_row N u v q hu (facet023Cross346_faces N).1 hf
  change ¬ (ArcEnvelope.H1 (row u) (row v) ∨ ArcEnvelope.H2 (row u) (row v))
  have ha0 : 0 < row u 0 := ha
  have hb0 : row v 0 < 0 := hb
  have hd' : row u 0 * row v 1 < row u 1 * row v 0 := hd
  have hn : ¬ (0 ≤ row u 1 ∧ 0 ≤ row v 1) := by
    rintro ⟨h1,h2⟩
    exact hd'.not_ge ((mul_nonpos_of_nonneg_of_nonpos h1 hb0.le).trans
      (mul_nonneg ha0.le h2))
  rintro (⟨j,hj,hj'⟩ | ⟨j,k,hj,hk,hjk⟩)
  · fin_cases j
    · exact hb0.not_ge hj'
    · exact hn ⟨hj,hj'⟩
  · fin_cases j <;> fin_cases k
    · exact hb0.not_ge hk
    · exact hd'.not_ge hjk
    · exact hb0.not_ge hk
    · exact hn ⟨hj,hk⟩

/-- In the forward affine sector, a surviving shape must start with
reversed 01 depth. If the 01 threshold is reached, all three
opposite rows must be nonnegative at both the 01 tie and the
crossing. Above the wall in the obtuse corner cone, the 34 order
is strict and the weighted 36 length dominates 46. -/
def ForwardArcResidual29 {x : Fin 7 → ℝ³} (N : NF29 x) : Prop :=
  N.h2 < N.h0 → N.s < 1 → (1-N.s)*N.P5 < N.t*N.P4 →
  0 < N.t*((N.a2+N.h2)-(N.a0+N.h0))+(1-N.s)*(N.b2-N.b0) →
  0 < (1-N.t)*(N.a2-N.a0)+N.s*((N.b2+N.h2)-(N.b0+N.h0)) →
  N.s*N.b2 ≤ N.t*N.a2 → N.a0*(N.h2-1) ≤ N.a2*N.h0 →
  0 < ⟪x 0-x 1,x 2-x 3⟫ ∧
    (⟪x 0-x 1,facet023Cross346 N⟫ < 0 →
      (∀ q : Fin 3, let r := facet023OppositeDepthRow (x := x) q
        ⟪r,x 2-x 3⟫ * ⟪x 0-x 1,facet023Cross346 N⟫ ≤
          ⟪x 0-x 1,x 2-x 3⟫ * ⟪r,facet023Cross346 N⟫) ∧
      (∀ q : Fin 3, 0 ≤ ⟪facet023OppositeDepthRow (x := x) q,facet023Cross346 N⟫) ∧
      (H29K1.OB6 x → 1 < N.t →
        (let P := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
         let D := NF29.D234_sp N.a2 N.b2 N.h2 N.s N.t
         0 ≤ N.t*(P*(N.h2-1)-D*(N.h0-1)) ∧
           0 ≤ D*(N.b0+N.t*(N.h0-1))-P*(N.b2+N.t*(N.h2-1))) →
        (let P := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
         let D := NF29.D234_sp N.a2 N.b2 N.h2 N.s N.t
         let T := N.t*(P*(N.h2-1)-D*(N.h0-1))
         let L := D*(N.b0+N.t*(N.h0-1))-P*(N.b2+N.t*(N.h2-1))
         0 < ⟪x 3-x 4,facet023Cross346 N⟫ ∧
           L^2*⟪x 4-x 6,x 4-x 6⟫ < T^2*⟪x 3-x 6,x 3-x 6⟫)))

theorem Chamber29Remaining.forwardArcResidual29 {x : Fin 7 → ℝ³} {N : NF29 x}
    (h : Chamber29Remaining N) (hn : ¬ IsRupert (Finset.univ.image x)) :
    ForwardArcResidual29 N := by
  intro hh hs h012 h346 h356 hcoord h015
  obtain ⟨hf1,hf5,hf8⟩ := h.facet023_cross346_forward_guards hs h012 h346 hcoord h015
  obtain ⟨hp5,hp7,_⟩ := capSegment02_facings N hh h346 h356
  have hf := facet023_cross346_endpoint_facings N hp5 hp7 hf1 hf5 hf8
  have ha01 : 0 < ⟪x 0-x 1,x 2-x 3⟫ := lt_of_not_ge (fun h01 =>
    hn (h.rupert_of_facet023_forward_depth01 hh hs h012 h346 h356 hcoord h015 h01))
  refine ⟨ha01, fun hb01 => ⟨fun q => le_of_not_gt (fun hdet =>
      hn (isRupert_of_facet023_cross346_at_depth01_tie N q hf ha01 hb01 hdet)),
      fun q => le_of_not_gt (fun hq =>
        hn (isRupert_of_facet023_rim0143_cross346_strict_row N q hf hb01 hq)),
      ?_⟩⟩
  intro hOB ht hcone
  refine ⟨lt_of_not_ge (fun h34 =>
    hn (h.rupert_of_facet023_forward_cross_depth34 hh hs h012 h346 h356 hcoord h015
      hOB ht hcone hb01 h34)), lt_of_not_ge (fun hlen => ?_)⟩
  have hw : facet023Cross346 N ≠ 0 := by
    intro he
    rw [he,inner_zero_right] at hb01
    exact (lt_irrefl _ hb01)
  have h46 := facet023Cross346_depth46_of_weighted_length N hw ⟨hcone.2,hlen⟩
  exact hn (isRupert_of_facet023_rim0143_cross346_strict_row N 2 hf hb01
    (facet023Cross346_depth14_of_corner N hOB ht hcone h46))

/-- At the right-angle wall, a tilt toward the 346-forward side
also makes 14 strict. Adding edge 36 to the tilt turns 023 forward
without changing either of those comparisons. -/
private theorem facet023_wall_adjacent_tilt_tangent8 {x : Fin 7 → ℝ³} (N : NF29 x)
    (ht : N.t = 1) (ho : ⟪x 3-x 6,x 5-x 6⟫ = 0) :
    let F := s0x_fac29 N.facets
    ∃ d : ℝ³, 0 < ⟪F.N 2,d⟫ ∧ 0 < ⟪F.N 7,d⟫ ∧ ⟪x 1-x 4,d⟫ < 0 ∧
      ⟪F.N 8,d⟫ = 0 ∧
      (⟪x 4-x 6,x 5-x 6⟫ = 0 → ⟪x 4-x 6,x 3-x 6⟫ < 0 →
        ⟪x 4-x 6,d⟫ < 0) := by
  let F := s0x_fac29 N.facets
  let u := x 3-x 6
  let q := x 5-x 6
  have hu2 : 0 < ⟪F.N 2,u⟫ := by
    rw [show u = x 3-x 6 by rfl, F.inner_sub, F.zero 2 3 (by decide), zero_sub, neg_pos]
    exact F.neg 2 6 (by decide)
  have hu7 : ⟪F.N 7,u⟫ = 0 := by
    rw [show u = x 3-x 6 by rfl, F.inner_sub, F.zero 7 3 (by decide),
      F.zero 7 6 (by decide), sub_self]
  have hq7 : ⟪F.N 7,q⟫ < 0 := by
    rw [show q = x 5-x 6 by rfl, F.inner_sub, F.zero 7 6 (by decide), sub_zero]
    exact F.neg 7 5 (by decide)
  let num := max 0 ⟪F.N 2,q⟫+1
  let k := num/⟪F.N 2,u⟫
  let d := k • u-q
  have hk : k*⟪F.N 2,u⟫ = num := div_mul_cancel₀ _ hu2.ne'
  have hkp : 0 < k := div_pos (by dsimp only [num]; linarith [le_max_left 0 ⟪F.N 2,q⟫]) hu2
  have hq : ⟪q,u⟫ = 0 := (real_inner_comm u q) ▸ ho
  have hvec : (N.s+N.t-1) • (x 1-x 4) =
      (1-N.t) • (x 4-x 6)+N.t • (x 5-x 6) := by nf29_vec N
  have hr := congrArg (fun y : ℝ³ => ⟪y,d⟫) hvec
  simp only [inner_add_left,real_inner_smul_left,ht,sub_self,zero_mul,zero_add,one_mul] at hr
  have hqd : ⟪q,d⟫ < 0 := by
    have hp : 0 < ⟪q,q⟫ := real_inner_self_pos.mpr
      (sub_ne_zero.mpr (N.inj.ne (by decide)))
    simp only [d,inner_sub_right,real_inner_smul_right,hq,mul_zero,zero_sub]
    exact neg_neg_of_pos hp
  refine ⟨d,?_,?_,?_,?_,?_⟩
  · change 0 < ⟪F.N 2,d⟫
    simp only [d,inner_sub_right,real_inner_smul_right,hk]
    dsimp only [num]
    linarith only [le_max_right 0 ⟪F.N 2,q⟫]
  · change 0 < ⟪F.N 7,d⟫
    simp only [d,inner_sub_right,real_inner_smul_right,hu7,mul_zero,zero_sub]
    exact neg_pos.mpr hq7
  · exact lt_of_not_ge (fun hn => hqd.not_ge (hr ▸ mul_nonneg
      (by linarith only [N.hs]) hn))
  · have hu8 : ⟪F.N 8,u⟫ = 0 := by
      change ⟪F.N 8,x 3-x 6⟫ = 0
      rw [F.inner_sub,F.zero 8 3 (by decide),F.zero 8 6 (by decide),sub_self]
    have hq8 : ⟪F.N 8,q⟫ = 0 := by
      change ⟪F.N 8,x 5-x 6⟫ = 0
      rw [F.inner_sub,F.zero 8 5 (by decide),F.zero 8 6 (by decide),sub_self]
    change ⟪F.N 8,d⟫ = 0
    simp only [d,inner_sub_right,real_inner_smul_right,hu8,hq8,mul_zero,sub_self]
  · intro hvq hvu
    change ⟪x 4-x 6,q⟫ = 0 at hvq
    change ⟪x 4-x 6,u⟫ < 0 at hvu
    simp only [d,inner_sub_right,real_inner_smul_right,hvq,sub_zero]
    exact mul_neg_of_pos_of_neg hkp hvu

open Filter Topology in
/-- A further tilt toward 46 opens facet 356 whenever its facing ties,
while retaining all strict comparisons of the original tilt. -/
theorem facet023_wall_adjacent_tilt {x : Fin 7 → ℝ³} (N : NF29 x)
    (ht : N.t = 1) (ho : ⟪x 3-x 6,x 5-x 6⟫ = 0) :
    let F := s0x_fac29 N.facets
    ∃ d : ℝ³, 0 < ⟪F.N 2,d⟫ ∧ 0 < ⟪F.N 7,d⟫ ∧ ⟪x 1-x 4,d⟫ < 0 ∧
      ⟪F.N 8,d⟫ < 0 ∧
      (⟪x 4-x 6,x 5-x 6⟫ = 0 → ⟪x 4-x 6,x 3-x 6⟫ < 0 →
        ⟪x 4-x 6,d⟫ < 0) := by
  let F := s0x_fac29 N.facets
  let v := x 4-x 6
  obtain ⟨d,hd2,hd7,hd14,hd8,hd46⟩ := facet023_wall_adjacent_tilt_tangent8 N ht ho
  let ray (e : ℝ) := d+e • v
  have ev (y : ℝ³) (hp : 0 < ⟪y,d⟫ ∨ (⟪y,d⟫ = 0 ∧ 0 < ⟪y,v⟫)) :
      ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < ⟪y,ray e⟫ := by
    simpa only [ray,inner_add_right,real_inner_smul_right] using eventually_pos_affine hp
  have hv8 : ⟪F.N 8,v⟫ < 0 := by
    change ⟪F.N 8,x 4-x 6⟫ < 0
    rw [F.inner_sub,F.zero 8 6 (by decide),sub_zero]
    exact F.neg 8 4 (by decide)
  have h8 := ev (-F.N 8) (Or.inr ⟨by simpa only [inner_neg_left,neg_eq_zero] using hd8,
    by simpa only [inner_neg_left,neg_pos] using hv8⟩)
  have h14 := ev (-(x 1-x 4)) (Or.inl (by simpa only [inner_neg_left,neg_pos] using hd14))
  have h46 : ∀ᶠ e in 𝓝[>] (0 : ℝ), ⟪v,x 5-x 6⟫ = 0 →
      ⟪v,x 3-x 6⟫ < 0 → ⟪v,ray e⟫ < 0 := by
    by_cases hcond : ⟪v,x 5-x 6⟫ = 0 ∧ ⟪v,x 3-x 6⟫ < 0
    · filter_upwards [ev (-v) (Or.inl
        (by simpa only [inner_neg_left,neg_pos] using hd46 hcond.1 hcond.2))] with e he _ _
      simpa only [inner_neg_left,neg_pos] using he
    · exact Eventually.of_forall fun _ h₁ h₂ => (hcond ⟨h₁,h₂⟩).elim
  have hfinal : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < ⟪F.N 2,ray e⟫ ∧ 0 < ⟪F.N 7,ray e⟫ ∧
      ⟪x 1-x 4,ray e⟫ < 0 ∧ ⟪F.N 8,ray e⟫ < 0 ∧
      (⟪v,x 5-x 6⟫ = 0 → ⟪v,x 3-x 6⟫ < 0 → ⟪v,ray e⟫ < 0) := by
    filter_upwards [ev (F.N 2) (Or.inl hd2),ev (F.N 7) (Or.inl hd7),h14,h8,h46]
      with e he2 he7 he14 he8 he46
    exact ⟨he2,he7,by simpa only [inner_neg_left,neg_pos] using he14,
      by simpa only [inner_neg_left,neg_pos] using he8,he46⟩
  obtain ⟨e,he⟩ := hfinal.exists
  exact ⟨ray e,he⟩

private def wallAdjacentCycle29 : ZMod 5 → Fin 7 := ![0,1,4,6,3]

private theorem wallAdjacent_robUni (z : Fin 7 → ℝ)
    (h01 : z 0 < z 1) (h14 : z 1 < z 4) (h46 : z 4 < z 6) :
    RobUni (fun i => z (wallAdjacentCycle29 i)) := by
  intro B b c d hb hbc hcd hd H
  have hb' : b ≤ 2 := by omega
  have hc' : c ≤ 3 := by omega
  have hd' : d ≤ 4 := by omega
  have h04 := h01.trans h14
  have h06 := h04.trans h46
  have h16 := h14.trans h46
  fin_cases B <;> interval_cases b <;> interval_cases c <;> interval_cases d <;>
    obtain ⟨ha,hb,hc,hd⟩ := H <;>
    solve_by_elim only [h01.not_ge,h14.not_ge,h46.not_ge,
      h04.not_ge,h06.not_ge,h16.not_ge,ha,hb,hc,hd]

open Filter Topology in
/-- The adjacent pentagon covers the right-angle wall when the other
facings are strict and 6 lies beyond 4 at the crossing. The four
successive depths 0, 1, 4, 6 are enough, regardless of depth 3. -/
theorem isRupert_of_facet023_wall_adjacent {x : Fin 7 → ℝ³} (N : NF29 x)
    (ht : N.t = 1) (ho : ⟪x 3-x 6,x 5-x 6⟫ = 0)
    (hf : let F := s0x_fac29 N.facets
      ∀ i, i ≠ 2 → i ≠ 7 → i ≠ 8 →
        0 < if facet023Rim0143Pattern i then ⟪F.N i,facet023Cross346 N⟫
          else -⟪F.N i,facet023Cross346 N⟫)
    (hf8 : ⟪(s0x_fac29 N.facets).N 8,facet023Cross346 N⟫ ≤ 0)
    (h01 : ⟪x 0-x 1,facet023Cross346 N⟫ < 0)
    (h14 : ⟪x 1-x 4,facet023Cross346 N⟫ ≤ 0)
    (h46 : ⟪x 4-x 6,facet023Cross346 N⟫ < 0 ∨
      (⟪x 4-x 6,facet023Cross346 N⟫ = 0 ∧ ⟪x 4-x 6,x 5-x 6⟫ = 0 ∧
        ⟪x 4-x 6,x 3-x 6⟫ < 0)) :
    IsRupert (Finset.univ.image x) := by
  let F := s0x_fac29 N.facets
  let w := facet023Cross346 N
  obtain ⟨d,hd2,hd7,hd14,hd8,hd46⟩ := facet023_wall_adjacent_tilt N ht ho
  let ray (e : ℝ) := w+e • d
  let U : Finset (Fin 9) := {0,2,4,6,7}
  let Dn : Finset (Fin 9) := {1,3,5,8}
  let face (i : Fin 9) := if i ∈ U then F.N i else -F.N i
  have hfaces : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ i, 0 < ⟪face i,ray e⟫ := by
    apply eventually_all.mpr
    intro i
    have hi : 0 < ⟪face i,w⟫ ∨ (⟪face i,w⟫ = 0 ∧ 0 < ⟪face i,d⟫) := by
      by_cases hi2 : i = 2
      · subst i
        exact Or.inr ⟨(facet023Cross346_faces N).1,hd2⟩
      by_cases hi7 : i = 7
      · subst i
        exact Or.inr ⟨(facet023Cross346_faces N).2,hd7⟩
      by_cases hi8 : i = 8
      · subst i
        change 0 < ⟪-F.N 8,w⟫ ∨ (⟪-F.N 8,w⟫ = 0 ∧ 0 < ⟪-F.N 8,d⟫)
        simp only [inner_neg_left,neg_pos,neg_eq_zero]
        exact hf8.lt_or_eq.imp id (fun he => ⟨he,hd8⟩)
      left
      have h := hf i hi2 hi7 hi8
      fin_cases i <;> first | contradiction |
        simpa [face,U,F,w,facet023Rim0143Pattern,Matrix.cons_val,inner_neg_left] using h
    simpa only [ray,inner_add_right,real_inner_smul_right] using eventually_pos_affine hi
  have ev (a b : Fin 7) (h : ⟪x a-x b,w⟫ < 0 ∨
      (⟪x a-x b,w⟫ = 0 ∧ ⟪x a-x b,d⟫ < 0)) :
      ∀ᶠ e in 𝓝[>] (0 : ℝ), ⟪x a,ray e⟫ < ⟪x b,ray e⟫ := by
    have hp : 0 < -⟪x a-x b,w⟫ ∨ (-⟪x a-x b,w⟫ = 0 ∧ 0 < -⟪x a-x b,d⟫) := by
      rcases h with h | ⟨hh,hd⟩
      · exact Or.inl (neg_pos.mpr h)
      · exact Or.inr ⟨by rw [hh,neg_zero],neg_pos.mpr hd⟩
    filter_upwards [eventually_pos_affine hp] with e he
    apply sub_neg.mp
    rw [← inner_sub_left]
    simp only [ray,inner_add_right,real_inner_smul_right]
    linarith only [he]
  have eh14 : ⟪x 1-x 4,w⟫ < 0 ∨ (⟪x 1-x 4,w⟫ = 0 ∧ ⟪x 1-x 4,d⟫ < 0) :=
    h14.lt_or_eq.imp id (fun h => ⟨h,hd14⟩)
  have eh46 : ⟪x 4-x 6,w⟫ < 0 ∨ (⟪x 4-x 6,w⟫ = 0 ∧ ⟪x 4-x 6,d⟫ < 0) :=
    h46.imp id (fun ⟨he,ho',hc⟩ => ⟨he,hd46 ho' hc⟩)
  have hh : ∀ᶠ e in 𝓝[>] (0 : ℝ), CellAt F U Dn (ray e) ∧
      RobUni (fun i => ⟪x (wallAdjacentCycle29 i),ray e⟫) := by
    filter_upwards [hfaces,ev 0 1 (Or.inl h01),ev 1 4 eh14,ev 4 6 eh46]
      with e hf h01 h14 h46
    refine ⟨⟨fun i hi => ?_,fun i hi => ?_⟩,wallAdjacent_robUni (fun i => ⟪x i,ray e⟫) h01 h14 h46⟩
    · simpa only [face,ite_eq_left hi] using hf i
    · have hu : i ∉ U := by fin_cases i <;> simp [U,Dn] at hi ⊢
      exact neg_pos.mp (by simpa only [face,ite_eq_right hu,inner_neg_left] using hf i)
  obtain ⟨e,hcell,hrob⟩ := hh.exists
  exact isRupert_of_closedCell (by decide) F N.inj
    (c := wallAdjacentCycle29) (by decide) (by decide) hcell hcell.cellLe hrob

/-- With the adjacent pentagon's facing guards, a surviving wall
shape cannot have 6 strictly beyond vertex 4. -/
def WallAdjacentResidual29 {x : Fin 7 → ℝ³} (N : NF29 x) : Prop :=
  N.t = 1 → ⟪x 3-x 6,x 5-x 6⟫ = 0 →
  (let F := s0x_fac29 N.facets
   ∀ i, i ≠ 2 → i ≠ 7 → i ≠ 8 →
     0 < if facet023Rim0143Pattern i then ⟪F.N i,facet023Cross346 N⟫
       else -⟪F.N i,facet023Cross346 N⟫) →
  ⟪(s0x_fac29 N.facets).N 8,facet023Cross346 N⟫ ≤ 0 →
  ⟪x 0-x 1,facet023Cross346 N⟫ < 0 →
  ⟪x 1-x 4,facet023Cross346 N⟫ ≤ 0 →
  0 ≤ ⟪x 4-x 6,facet023Cross346 N⟫ ∧
    (⟪x 4-x 6,x 5-x 6⟫ = 0 → ⟪x 4-x 6,x 3-x 6⟫ < 0 →
      0 < ⟪x 4-x 6,facet023Cross346 N⟫)

theorem wallAdjacentResidual29 {x : Fin 7 → ℝ³} (N : NF29 x)
    (hn : ¬ IsRupert (Finset.univ.image x)) : WallAdjacentResidual29 N := by
  intro ht ho hf hf8 h01 h14
  have hle : 0 ≤ ⟪x 4-x 6,facet023Cross346 N⟫ :=
    le_of_not_gt fun hp => hn (isRupert_of_facet023_wall_adjacent N ht ho hf hf8 h01 h14 (Or.inl hp))
  refine ⟨hle,fun ho' hc => lt_of_le_of_ne hle ?_⟩
  intro he
  exact hn (isRupert_of_facet023_wall_adjacent N ht ho hf hf8 h01 h14 (Or.inr ⟨he.symm,ho',hc⟩))

end Minimality.H29
