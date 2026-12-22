module

public import Minimality.Type29CapArcSamples
public import Minimality.Farkas3DConverse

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

attribute [local irreducible] capNormalSamples CapStrictSplit

end Minimality.H29
