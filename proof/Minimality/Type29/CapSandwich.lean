module

public import Minimality.Type29.ChamberResidual
public import Minimality.HiddenCapFree
public import Minimality.HiddenEnd
public import Minimality.ScreenSpin
public import Minimality.Q45B2View

@[expose] public section

open Finset Filter
open scoped RealInnerProductSpace Topology

namespace Minimality.H29
open H29K1

variable {x : Fin 7 → ℝ³}

/-- The orthogonal foot on the plane of 145, specified using only the six
retained vertices. -/
def Cap29Foot (x : Fin 7 → ℝ³) (f : ℝ³) : Prop :=
  (∃ a b : ℝ, f = x 1 + a • (x 4-x 1) + b • (x 5-x 1)) ∧
    ⟪x 3-f,x 4-x 1⟫ = 0 ∧ ⟪x 3-f,x 5-x 1⟫ = 0

def CapSandwichFree29 (x : Fin 7 → ℝ³) : Prop :=
  ∃ f : ℝ³, Cap29Foot x f ∧ ∃ c₃ c₄ c₅ : ℝ, 0 < c₃ ∧ 0 < c₄ ∧ 0 < c₅ ∧
    Split.FreeAt ((univ.erase 6).image x) (c₃ • (x 3-f)+c₄ • (x 4-f)+c₅ • (x 5-f))

/-- A foot-cone ray in barycentric direction coordinates. -/
noncomputable def cap29Ray (x : Fin 7 → ℝ³) (f : ℝ³) (c : Fin 3 → ℝ) : ℝ³ :=
  c 0 • (x 3-f)+c 1 • (x 4-f)+c 2 • (x 5-f)

/-- A fixed motion can certify a one-sided view at a tied boundary of
the foot cone. The view and the three cone weights may all be quadratic
in the same positive parameter. -/
theorem capSandwichFree29_of_lex (f : ℝ³) (hf : Cap29Foot x f)
    (c d e : Fin 3 → ℝ) (hcone : ∀ i, Split.HEL.LexPos3 (c i) (d i) (e i))
    (ω τ : ℝ³) (h : ∀ y ∈ (univ.erase 6).image x,
      Split.HEL.LexTiltCert ((univ.erase 6).image x)
        (cap29Ray x f c) (cap29Ray x f d) (cap29Ray x f e) ω τ y) :
    CapSandwichFree29 x := by
  let O := (univ.erase 6).image x
  let w (s : ℝ) (i : Fin 3) := c i+s*d i+s^2*e i
  have hpos : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ i, 0 < w s i :=
    Filter.eventually_all.2 fun i => (hcone i).eventually
  have hfree : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      Split.FreeAt O (Split.HEL.tiltView (cap29Ray x f c) (cap29Ray x f d) (cap29Ray x f e) s) := by
    filter_upwards [(Filter.eventually_all_finset O).2 fun y hy => (h y hy).eventually]
      with s hs
    exact ⟨ω,τ,hs⟩
  obtain ⟨s,hs,hv⟩ := (hpos.and hfree).exists
  have he : Split.HEL.tiltView (cap29Ray x f c) (cap29Ray x f d) (cap29Ray x f e) s =
      cap29Ray x f (w s) := by
    dsimp only [Split.HEL.tiltView,cap29Ray,w]
    module
  rw [he] at hv
  exact ⟨f,hf,w s 0,w s 1,w s 2,hs 0,hs 1,hs 2,hv⟩

/-- The boundary itself suffices if the six-point motion already has
strict determinant rows there. -/
theorem capSandwichFree29_of_closed (f : ℝ³) (hf : Cap29Foot x f)
    (c : Fin 3 → ℝ) (hc : ∀ i, 0 ≤ c i)
    (h : Split.FreeAt ((univ.erase 6).image x) (cap29Ray x f c)) :
    CapSandwichFree29 x := by
  obtain ⟨ω,τ,h⟩ := h
  refine capSandwichFree29_of_lex f hf c (fun _ => 1) (fun _ => 0) (fun i => ?_)
    ω τ (fun y hy => Split.HEL.lexTilt_of_tiltCert (h y hy))
  rcases (hc i).lt_or_eq with hp | hz
  · exact Or.inl hp
  · exact Or.inr ⟨hz.symm,Or.inl zero_lt_one⟩

/-- The dispatcher can ask for a view in the closed cone. Strict motion
rows make this equivalent to asking for an interior free view. -/
def CapSandwichClosedFree29 (x : Fin 7 → ℝ³) : Prop :=
  ∃ f : ℝ³, Cap29Foot x f ∧ ∃ c : Fin 3 → ℝ, (∀ i, 0 ≤ c i) ∧
    Split.FreeAt ((univ.erase 6).image x) (cap29Ray x f c)

theorem capSandwichClosedFree29_iff :
    CapSandwichClosedFree29 x ↔ CapSandwichFree29 x := by
  constructor
  · rintro ⟨f,hf,c,hc,h⟩
    exact capSandwichFree29_of_closed f hf c hc h
  · rintro ⟨f,hf,a,b,c,ha,hb,hc,h⟩
    refine ⟨f,hf,![a,b,c],?_,h⟩
    intro i
    fin_cases i
    · exact ha.le
    · exact hb.le
    · exact hc.le

/-- The cap test in a fixed-spin motion gauge. -/
def CapSandwichClosedSpin29 (x : Fin 7 → ℝ³) : Prop :=
  ∃ f : ℝ³, Cap29Foot x f ∧ ∃ c : Fin 3 → ℝ, (∀ i, 0 ≤ c i) ∧
    let O := (univ.erase 6).image x
    let w := cap29Ray x f c
    ∃ ω τ : ℝ³, |⟪ω,w⟫| = 1 ∧ ⟪τ,w⟫ = 0 ∧ ∀ y ∈ O, Split.TiltCert O w ω τ y

theorem capSandwichClosedSpin29_iff :
    CapSandwichClosedSpin29 x ↔ CapSandwichClosedFree29 x := by
  have hne : ((univ.erase 6).image x).Nonempty :=
    ⟨x 0,mem_image_of_mem x (mem_erase.2 ⟨by decide,mem_univ _⟩)⟩
  constructor
  · rintro ⟨f,hf,c,hc,h⟩
    exact ⟨f,hf,c,hc,(Split.freeAt_iff_unitSpin hne _).2 h⟩
  · rintro ⟨f,hf,c,hc,h⟩
    exact ⟨f,hf,c,hc,(Split.freeAt_iff_unitSpin hne _).1 h⟩

private theorem cap29_det (N : NF29 x) :
    det3 (x 3-x 6) (x 4-x 6) (x 5-x 6) = (N.s+N.t-1)*N.D := by
  dsimp only [NF29.D]
  nf29_simp N
  simp only [det3c]
  ring

/-- The projections of the two sides incident to the cap solve a
two-by-two Gram system with nonnegative inverse entries. -/
theorem cap29Foot_sandwich (N : NF29 x) (ho : OB6 x) :
    ∃ f : ℝ³, Cap29Foot x f ∧ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      f = x 6 - a • (x 4-x 6) - b • (x 5-x 6) := by
  let e := x 4-x 6
  let d := x 5-x 6
  let w := x 3-x 6
  have hne : det3 w e d ≠ 0 :=
    (cap29_det N).symm ▸ mul_ne_zero (sub_pos.mpr N.hst).ne' N.hD
  have hG : 0 < ⟪e,e⟫ * ⟪d,d⟫ - ⟪e,d⟫^2 :=
    T24.Q45.gram_pos e d (cross w e)
      (sub_ne_zero.mpr (N.inj.ne (by decide : (4 : Fin 7) ≠ 6))) (inner_cross_right w e)
      (by
        rw [← det3_eq_inner_cross, show det3 e d w = det3 w e d by
          simp only [det3_expand]; ring]
        exact hne)
  let G := ⟪e,e⟫ * ⟪d,d⟫ - ⟪e,d⟫^2
  let a := (⟪e,d⟫*⟪w,d⟫-⟪d,d⟫*⟪w,e⟫)/G
  let b := (⟪e,d⟫*⟪w,e⟫-⟪e,e⟫*⟪w,d⟫)/G
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr
    ((mul_nonpos_of_nonneg_of_nonpos real_inner_self_nonneg ho.1).trans
      (mul_nonneg_of_nonpos_of_nonpos ho.2.2 ho.2.1))) hG.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr
    ((mul_nonpos_of_nonneg_of_nonpos real_inner_self_nonneg ho.2.1).trans
      (mul_nonneg_of_nonpos_of_nonpos ho.2.2 ho.1))) hG.le
  let f := x 6-a • e-b • d
  have hwe : ⟪x 3-f,e⟫ = 0 := by
    have hv : x 3-f = w+a • e+b • d := by dsimp only [f,w]; abel
    rw [hv]
    simp only [inner_add_left,real_inner_smul_left]
    dsimp only [a,b]
    field_simp [show G ≠ 0 from hG.ne']
    dsimp only [G]
    rw [real_inner_comm d e]
    ring
  have hwd : ⟪x 3-f,d⟫ = 0 := by
    have hv : x 3-f = w+a • e+b • d := by dsimp only [f,w]; abel
    rw [hv]
    simp only [inner_add_left,real_inner_smul_left]
    dsimp only [a,b]
    field_simp [show G ≠ 0 from hG.ne']
    dsimp only [G]
    rw [real_inner_comm d e]
    ring
  have hplane : ∀ p q : ℝ,
      x 1 + (N.s+(1-N.s)*p-N.s*q) • (x 4-x 1) +
        (N.t-N.t*p+(1-N.t)*q) • (x 5-x 1) = x 6+p • e+q • d := by
    intro p q
    dsimp only [e,d]
    nf29_vec N
  have hbase (p q : ℝ) :
      (N.s+N.t-1) • (p • (x 4-x 1)+q • (x 5-x 1)) =
        ((N.t-1)*p-N.s*q) • e+((N.s-1)*q-N.t*p) • d := by
    dsimp only [e,d]
    nf29_vec N
  have horth (p q : ℝ) : ⟪x 3-f,p • (x 4-x 1)+q • (x 5-x 1)⟫ = 0 := by
    have he := congrArg (fun z : ℝ³ => ⟪x 3-f,z⟫) (hbase p q)
    simp only [real_inner_smul_right,inner_add_right,hwe,hwd,mul_zero,add_zero] at he
    simpa only [inner_add_right,real_inner_smul_right] using
      (mul_eq_zero.mp he).resolve_left (sub_pos.mpr N.hst).ne'
  refine ⟨f,⟨?_,?_,?_⟩,a,b,ha,hb,rfl⟩
  · refine ⟨N.s+(1-N.s)*(-a)-N.s*(-b), N.t-N.t*(-a)+(1-N.t)*(-b),?_⟩
    rw [hplane (-a) (-b)]
    dsimp only [f]
    simp only [neg_smul,sub_eq_add_neg]
  · simpa using horth 1 0
  · simpa using horth 0 1

private theorem cap29Foot_unique {f g : ℝ³} (hf : Cap29Foot x f) (hg : Cap29Foot x g) :
    f = g := by
  obtain ⟨⟨a,b,ha⟩,hfa,hfb⟩ := hf
  obtain ⟨⟨c,d,hc⟩,hga,hgb⟩ := hg
  have he : f-g = (a-c) • (x 4-x 1)+(b-d) • (x 5-x 1) := by
    rw [ha,hc,sub_smul,sub_smul]
    abel
  have horth (z : ℝ³) (hfz : ⟪x 3-f,z⟫ = 0) (hgz : ⟪x 3-g,z⟫ = 0) :
      ⟪f-g,z⟫ = 0 := by
    have hx : f-g = (x 3-g)-(x 3-f) := by abel
    rw [hx,inner_sub_left,hfz,hgz,sub_self]
  have hh : ⟪f-g,f-g⟫ = 0 := by
    calc
      _ = ⟪f-g,(a-c) • (x 4-x 1)+(b-d) • (x 5-x 1)⟫ :=
        congrArg (fun z : ℝ³ => ⟪f-g,z⟫) he
      _ = 0 := by simp only [inner_add_right,real_inner_smul_right,
        horth _ hfa hga,horth _ hfb hgb,mul_zero,add_zero]
  by_contra hne
  exact (real_inner_self_pos.mpr (sub_ne_zero.mpr hne)).ne' hh

/-- A single free view in the foot cone works at the original cap. -/
theorem isRupert_of_capSandwichFree29 (N : NF29 x) (ho : OB6 x)
    (h : CapSandwichFree29 x) : IsRupert (univ.image x) := by
  obtain ⟨f,hf,c₃,c₄,c₅,h₃,h₄,h₅,hfree⟩ := h
  obtain ⟨g,hg,a,b,ha,hb,he⟩ := cap29Foot_sandwich N ho
  rw [← cap29Foot_unique hf hg] at he
  let A := c₄+(c₃+c₄+c₅)*a
  let B := c₅+(c₃+c₄+c₅)*b
  have hA : 0 < A := add_pos_of_pos_of_nonneg h₄
    (mul_nonneg (add_pos (add_pos h₃ h₄) h₅).le ha)
  have hB : 0 < B := add_pos_of_pos_of_nonneg h₅
    (mul_nonneg (add_pos (add_pos h₃ h₄) h₅).le hb)
  have hv : c₃ • (x 3-f)+c₄ • (x 4-f)+c₅ • (x 5-f) =
      c₃ • (x 3-x 6)+A • (x 4-x 6)+B • (x 5-x 6) := by
    dsimp only [A,B]
    rw [he]
    module
  have hd : Split.det3 (x 3-x 6) (x 4-x 6) (x 5-x 6) ≠ 0 := by
    have h' : det3 (x 3-x 6) (x 4-x 6) (x 5-x 6) ≠ 0 :=
      (cap29_det N).symm ▸ mul_ne_zero (sub_pos.mpr N.hst).ne' N.hD
    simpa only [Split.det3, det3_expand] using h'
  let O := (univ.erase 6).image x
  have hm (i : Fin 7) (hi : i ≠ 6) : x i ∈ O :=
    mem_image_of_mem x (mem_erase.2 ⟨hi,mem_univ _⟩)
  rw [hv] at hfree
  have hfull := Split.freeAt_insert_of_cone O (x 6) (x 3) (x 4) (x 5)
    (hm _ (by decide)) (hm _ (by decide)) (hm _ (by decide)) hd c₃ A B
    (Or.inl ⟨h₃,hA,hB⟩) hfree
  have hnv : c₃ • (x 3-x 6)+A • (x 4-x 6)+B • (x 5-x 6) ≠ 0 := by
    intro hz
    have heq := congrArg (fun w : ℝ³ => Split.det3 w (x 4-x 6) (x 5-x 6)) hz
    apply mul_ne_zero h₃.ne' hd
    simp only [Split.det3,PiLp.add_apply,PiLp.smul_apply,PiLp.zero_apply,smul_eq_mul] at heq ⊢
    linear_combination heq
  have hi : insert (x 6) O = univ.image x := by
    dsimp only [O]
    rw [← Finset.image_insert,Finset.insert_erase (mem_univ _)]
  exact hi ▸ hfull.isRupert hnv

/-- The canonical Type 29 hole after the cap-sandwich test. -/
def CapSandwichHole29 (N : NF29 x) : Prop :=
  Hole29Remaining N ∧ ¬ CapSandwichClosedFree29 x

theorem type29_cap_or_remaining (N : NF29 x) (hk : K1_29 N)
    (hZ : ¬ Z29 x) (hOB : OB6 x) :
    IsRupert (univ.image x) ∨
      ∃ (y : Fin 7 → ℝ³) (M : NF29 y), univ.image y = univ.image x ∧ Chamber29Remaining M ∧
        ¬ CapSandwichClosedFree29 y := by
  by_cases hc : CapSandwichClosedSpin29 x
  · exact Or.inl (isRupert_of_capSandwichFree29 N hOB ((capSandwichClosedSpin29_iff.trans capSandwichClosedFree29_iff).mp hc))
  by_cases hc' : CapSandwichClosedSpin29 (x ∘ sigma29)
  · exact Or.inl (image_sigma29 x ▸ isRupert_of_capSandwichFree29 N.sigma (show OB6 (x ∘ sigma29) from ⟨hOB.2.1,hOB.1,(real_inner_comm _ _).le.trans hOB.2.2⟩) ((capSandwichClosedSpin29_iff.trans capSandwichClosedFree29_iff).mp hc'))
  refine (type29_rupert_or_canonical N hk hZ hOB).imp id ?_
  rintro ⟨y,M,hy,hch,he⟩
  rcases he with he | he
  · subst y
    exact ⟨x,M,hy,hch,hc ∘ capSandwichClosedSpin29_iff.mpr⟩
  · subst y
    exact ⟨x ∘ sigma29,M,hy,hch,hc' ∘ capSandwichClosedSpin29_iff.mpr⟩

end Minimality.H29
