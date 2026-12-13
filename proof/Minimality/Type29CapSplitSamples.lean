module

public import Minimality.Type29CapArcSamples
public import Minimality.Type29CapAngular

@[expose] public section

open Finset
open scoped RealInnerProductSpace

namespace Minimality.H29

/-- A sign condition includes both strict signs, and hence zero. -/
def CapSameSign (a b : ℝ) : Prop :=
  (0 < a ↔ 0 < b) ∧ (a < 0 ↔ b < 0)

theorem CapSameSign.ne_zero {a b : ℝ} (h : CapSameSign a b) :
    a ≠ 0 ↔ b ≠ 0 := by
  rw [ne_iff_lt_or_gt, ne_iff_lt_or_gt, h.1, h.2]

theorem CapSameSign.mul_pos {a b c d r : ℝ} (h : CapSameSign a b) (h' : CapSameSign c d) :
    0 < r * (a * c) ↔ 0 < r * (b * d) := by
  have hp : 0 < a * c ↔ 0 < b * d := by simp only [mul_pos_iff, h.1, h.2, h'.1, h'.2]
  have hn : a * c < 0 ↔ b * d < 0 := by simp only [mul_neg_iff, h.1, h.2, h'.1, h'.2]
  simp only [mul_pos_iff, hp, hn]

/-- A strict sign at the source persists at the destination. -/
def CapKeepsSign (a b : ℝ) : Prop :=
  (0 < b → 0 < a) ∧ (b < 0 → a < 0)

theorem CapKeepsSign.ne_zero {a b : ℝ} (h : CapKeepsSign a b) (hb : b ≠ 0) : a ≠ 0 :=
  (lt_or_gt_of_ne hb).elim (fun hn => (h.2 hn).ne) (fun hp => (h.1 hp).ne')

theorem CapKeepsSign.mul_pos {a b c d r : ℝ} (h : CapKeepsSign a b)
    (h' : CapKeepsSign c d) (hp : 0 < r * (b * d)) : 0 < r * (a * c) := by
  rcases mul_pos_iff.mp hp with ⟨hr, hp⟩ | ⟨hr, hn⟩
  · exact _root_.mul_pos hr ((mul_pos_iff.mp hp).elim
      (fun hbd => _root_.mul_pos (h.1 hbd.1) (h'.1 hbd.2))
      (fun hbd => mul_pos_of_neg_of_neg (h.2 hbd.1) (h'.2 hbd.2)))
  · exact mul_pos_of_neg_of_neg hr ((mul_neg_iff.mp hn).elim
      (fun hbd => mul_neg_of_pos_of_neg (h.1 hbd.1) (h'.2 hbd.2))
      (fun hbd => mul_neg_of_neg_of_pos (h.2 hbd.1) (h'.1 hbd.2)))

private theorem capSplitScreen (a b w : ℝ³) :
    ⟪cross a b,w⟫ = Split.det3 a b w := by
  simp only [Split.inner3, Split.det3, Split.cross_0, Split.cross_1, Split.cross_2]

/-- All directed segments between the six base vertices. -/
noncomputable def capSplitEdges (x : Fin 6 → ℝ³) : Finset ℝ³ := by
  classical
  exact (univ : Finset (Fin 6 × Fin 6)).image fun ij => x ij.2 - x ij.1

/-- The rows needed by every candidate split, including its level gap. -/
noncomputable def capSplitNormals (x : Fin 6 → ℝ³) : Finset ℝ³ := by
  classical
  let D := capSplitEdges x
  exact D ∪ (D ×ˢ D).image (fun ec => cross ec.1 ec.2) ∪
    (D ×ˢ D).image (fun ec => ⟪ec.1,ec.1⟫ • ec.2 - ⟪ec.2,ec.1⟫ • ec.1)

noncomputable def capNormalSamples (S : Finset ℝ³) (u v : ℝ³) : Finset ℝ :=
  capArcSamples (capAffineCuts (S.image fun n => (⟪n,u⟫, ⟪n,v⟫ - ⟪n,u⟫)))

theorem capNormalSamples_cover (S : Finset ℝ³) (u v : ℝ³) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ s ∈ capNormalSamples S u v, s ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ n ∈ S, CapSameSign ⟪n,capArcView u v s⟫ ⟪n,capArcView u v t⟫ := by
  classical
  obtain ⟨s, hs, hsI, hsign⟩ := capAffineSamples_cover
    (S.image fun n => (⟪n,u⟫, ⟪n,v⟫ - ⟪n,u⟫)) ht
  refine ⟨s, hs, hsI, fun n hn => ?_⟩
  have he (z : ℝ) : ⟪n,u⟫ + (⟪n,v⟫ - ⟪n,u⟫) * z = ⟪n,capArcView u v z⟫ := by
    simp only [capArcView, inner_add_right, real_inner_smul_right]
    ring
  simpa only [he, CapSameSign] using hsign (⟪n,u⟫, ⟪n,v⟫ - ⟪n,u⟫) (mem_image_of_mem _ hn)

/-- The geometric guards for one strict split at a given view. -/
def CapStrictSplit (x : Fin 6 → ℝ³) (w : ℝ³) {k : ℕ} [NeZero k]
    (lab : ZMod k → Fin 6) (a c : ZMod k) (σ : ℝ) : Prop :=
  let X := fun i => x (lab i)
  let E := X (a+1)-X a
  let C := X c-X a
  Split.StrictRimN x w lab ∧ Split.HiddenInTriangles x w lab ∧ Split.SplitRows X w a c σ ∧
    ⟪E,w⟫ ≠ 0 ∧ ⟪E,E⟫*⟪C,w⟫-⟪C,E⟫*⟪E,w⟫ ≠ 0

private theorem capHidden_transport {x : Fin 6 → ℝ³} {s t : ℝ³} {k : ℕ}
    {lab : ZMod k → Fin 6} (hh : Split.HiddenInTriangles x t lab)
    (hc : ∀ i j k l : Fin 6, CapKeepsSign
      (Split.det3 (x j-x i) (x l-x k) s) (Split.det3 (x j-x i) (x l-x k) t)) :
    Split.HiddenInTriangles x s lab := by
  intro m hm
  obtain ⟨p, hp, q, hq, r, hr, h1, h2, h3, h4⟩ := hh m hm
  obtain ⟨i, _, rfl⟩ := mem_image.mp hp
  obtain ⟨j, _, rfl⟩ := mem_image.mp hq
  obtain ⟨l, _, rfl⟩ := mem_image.mp hr
  exact ⟨x i, hp, x j, hq, x l, hr, (hc i j i l).1 h1,
    (hc i j i m).1 h2, (hc j l j m).1 h3,
    (hc l i l m).1 h4⟩

private theorem capSplitEdge_mem (x : Fin 6 → ℝ³) (i j : Fin 6) :
    x j-x i ∈ capSplitEdges x := by
  classical
  unfold capSplitEdges
  exact mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩

private theorem capSplitNormal_mem_edge {x : Fin 6 → ℝ³} {e : ℝ³}
    (he : e ∈ capSplitEdges x) : e ∈ capSplitNormals x := by
  classical
  simp only [capSplitNormals, mem_union]
  exact Or.inl (Or.inl he)

private theorem capSplitNormal_mem_cross {x : Fin 6 → ℝ³} {e f : ℝ³}
    (he : e ∈ capSplitEdges x) (hf : f ∈ capSplitEdges x) : cross e f ∈ capSplitNormals x := by
  classical
  simp only [capSplitNormals, mem_union, mem_image, mem_product]
  exact Or.inl (Or.inr ⟨(e, f), ⟨he, hf⟩, rfl⟩)

private theorem capSplitNormal_mem_gap {x : Fin 6 → ℝ³} {e f : ℝ³}
    (he : e ∈ capSplitEdges x) (hf : f ∈ capSplitEdges x) :
    ⟪e,e⟫ • f-⟪f,e⟫ • e ∈ capSplitNormals x := by
  classical
  simp only [capSplitNormals, mem_union, mem_image, mem_product]
  exact Or.inr ⟨(e, f), ⟨he, hf⟩, rfl⟩

attribute [local irreducible] capSplitEdges capSplitNormals

theorem CapStrictSplit.transport_strict {x : Fin 6 → ℝ³} {s t : ℝ³} {k : ℕ} [NeZero k]
    {lab : ZMod k → Fin 6} {a c : ZMod k} {σ : ℝ}
    (h : CapStrictSplit x t (k := k) lab a c σ)
    (hs : ∀ n ∈ capSplitNormals x, CapKeepsSign ⟪n,s⟫ ⟪n,t⟫) :
    CapStrictSplit x s (k := k) lab a c σ := by
  have hd (i j : Fin 6) : CapKeepsSign ⟪x j-x i,s⟫ ⟪x j-x i,t⟫ :=
    hs (x j-x i) (capSplitNormal_mem_edge (x := x) (e := x j-x i) (capSplitEdge_mem x i j))
  have hc (i j p q : Fin 6) :
      CapKeepsSign (Split.det3 (x j-x i) (x q-x p) s)
        (Split.det3 (x j-x i) (x q-x p) t) := by
    rw [← capSplitScreen, ← capSplitScreen]
    exact hs (cross (x j-x i) (x q-x p))
      (capSplitNormal_mem_cross (x := x) (e := x j-x i) (f := x q-x p)
        (capSplitEdge_mem x i j) (capSplitEdge_mem x p q))
  unfold CapStrictSplit at h ⊢
  obtain ⟨hr, hh, hp, he, hg⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m i h1 h2
    exact (hc (lab i) (lab (i+1)) (lab i) m).1 (hr m i h1 h2)
  · exact capHidden_transport hh hc
  · intro i j h1 h2 h3
    exact ((hd (lab c) (lab j)).mul_pos
      (hc (lab i) (lab (i+1)) (lab a) (lab (a+1)))) (hp i j h1 h2 h3)
  · exact (hd (lab a) (lab (a+1))).ne_zero he
  · let E := x (lab (a+1))-x (lab a)
    let C := x (lab c)-x (lab a)
    have hG := hs (⟪E,E⟫ • C-⟪C,E⟫ • E)
      (capSplitNormal_mem_gap (x := x) (e := E) (f := C) (capSplitEdge_mem x (lab a) (lab (a+1)))
        (capSplitEdge_mem x (lab a) (lab c)))
    have ht : ⟪⟪E,E⟫ • C-⟪C,E⟫ • E,t⟫ ≠ 0 := by
      simpa only [E, C, inner_sub_left, real_inner_smul_left] using hg
    simpa only [E, C, inner_sub_left, real_inner_smul_left] using hG.ne_zero ht

theorem CapStrictSplit.transport {x : Fin 6 → ℝ³} {s t : ℝ³} {k : ℕ} [NeZero k]
    {lab : ZMod k → Fin 6} {a c : ZMod k} {σ : ℝ}
    (h : CapStrictSplit x t (k := k) lab a c σ)
    (hs : ∀ n ∈ capSplitNormals x, CapSameSign ⟪n,s⟫ ⟪n,t⟫) :
    CapStrictSplit x s (k := k) lab a c σ :=
  h.transport_strict (fun n hn => ⟨(hs n hn).1.mpr, (hs n hn).2.mpr⟩)

attribute [local irreducible] capNormalSamples CapStrictSplit
set_option maxHeartbeats 800000 in
/-- The full strict split test on one closed arc is equivalent to a test
at its finitely many representatives. -/
theorem capStrictSplit_exists_iff_samples (x : Fin 6 → ℝ³) (u v : ℝ³)
    {k : ℕ} [NeZero k] (lab : ZMod k → Fin 6) (a c : ZMod k) (σ : ℝ) :
    (∃ t ∈ Set.Icc (0 : ℝ) 1, CapStrictSplit x (capArcView u v t) (k := k) lab a c σ) ↔
      ∃ s ∈ capNormalSamples (capSplitNormals x) u v, s ∈ Set.Icc (0 : ℝ) 1 ∧
        CapStrictSplit x (capArcView u v s) (k := k) lab a c σ := by
  constructor
  · rintro ⟨t, ht, h⟩
    obtain ⟨s, hs, hsI, hsign⟩ := capNormalSamples_cover (capSplitNormals x) u v (t := t) ht
    exact ⟨s, hs, hsI, CapStrictSplit.transport (k := k) (s := capArcView u v s) (t := capArcView u v t) h hsign⟩
  · rintro ⟨s, _, hs, h⟩
    exact ⟨s, hs, h⟩

set_option maxHeartbeats 800000 in
/-- Any passing split at a representative contradicts the cap residue. -/
theorem CapSandwichHole29.no_sample_split {x : Fin 7 → ℝ³} {N : NF29 x}
    (h : CapSandwichHole29 N) {f : ℝ³} (hf : Cap29Foot x f)
    (j : Fin 7) (hj : j = 4 ∨ j = 5)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (lab : ZMod k → Fin 6)
    (hinj : Function.Injective lab) (a c : ZMod k) (σ : ℝ) :
    ¬ ∃ s ∈ capNormalSamples (capSplitNormals (capBase29 x)) (x 3-f) (x j-f),
      s ∈ Set.Icc (0 : ℝ) 1 ∧
        CapStrictSplit (capBase29 x) (capArcView (x 3-f) (x j-f) s) (k := k) lab a c σ := by
  rintro ⟨s, _, hs, hsplit⟩
  unfold CapStrictSplit at hsplit
  exact h.2 (capSandwichClosedFree29_of_arcSplitRows hf hs j hj hk lab a c σ hinj hsplit)

end Minimality.H29
