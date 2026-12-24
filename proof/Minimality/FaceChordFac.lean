module

public import Minimality.FaceChordLeaf
public import Minimality.FaceCircleClosed
public import Minimality.SlideE
public import Minimality.EdgeSlide
public import Minimality.Octahedron
public import Minimality.OctaTools
public import Minimality.BadViews
public import Minimality.Type24SAT.Facets24

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace Minimality.FaceChord
open Minimality Minimality.H21

/-- **The on-face-circle chord-middle leaf for an arbitrary facet.**
A view `u` on the face circle of facet `t` of an `S0xFac` solid (`⟪F.N t, u⟫ = 0`), with rim
edge `r a → r (a + 1)` in facet `t`: the rim is strictly convex at `u` (`hcyc`), every point off
the facet and off the rim is strictly inside (`hin`), every point of `S t` off the rim is a chord
middle over `r a → r (a + 1)` (`hmid`), the rim depths are distinct (`hinj`) and unimodal or
depth-separated (`hz`), the rim vertex `r w` minimizes `F.f t` on the rim (`hfar`), and its foot
is off the chord (`hoff`). Then `x` has an inward motion. -/
theorem hasInwardMotion_faceChord_fac {N nf : ℕ} {S : Fin nf → Finset (Fin N)} {x : Fin N → ℝ³}
    (F : S0xFac nf S x) (t : Fin nf) {u : ℝ³} (hnu : ⟪F.N t, u⟫ = 0)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (r : ZMod k → Fin N) {a : ZMod k}
    (hA : r a ∈ S t) (hB : r (a + 1) ∈ S t) {ρ : ℝ} (hρ : ρ ≠ 0)
    (hcyc : ∀ i j, j ≠ i → j ≠ i + 1 →
      0 < ρ * det3 (x (r (i + 1)) - x (r i)) (x (r j) - x (r i)) u)
    (hin : ∀ q, q ∉ S t → (∀ j, q ≠ r j) → ∀ i,
      0 < ρ * det3 (x (r (i + 1)) - x (r i)) (x q - x (r i)) u)
    (hmid : ∀ q ∈ S t, (∀ j, q ≠ r j) → ∃ s δ : ℝ, 0 < s ∧ s < 1 ∧ δ ≠ 0 ∧
      x q = x (r a) + s • (x (r (a + 1)) - x (r a)) + δ • u)
    (hinj : Function.Injective fun i => ⟪x (r i), u⟫) (hz : UniOrSep (fun i => x (r i)) u)
    {w : ZMod k} (hwS : r w ∉ S t)
    (hfar : ∀ m, m ≠ w → r m ∉ S t → F.f t (x (r w)) < F.f t (x (r m)))
    (hoff : ⟪F.N t, cross (x (r (a + 1)) - x (r a)) (x (r w) - x (r a))⟫ ≠ 0 ∨
      ⟪x (r w) - x (r a), x (r (a + 1)) - x (r a)⟫ < 0 ∨
      ⟪x (r w) - x (r (a + 1)), x (r a) - x (r (a + 1))⟫ < 0) :
    HasInwardMotion (univ.image x) := by
  classical
  set n := F.N t with hn
  have Nsub : ∀ i j : Fin N, ⟪n, x i - x j⟫ = F.f t (x i) - F.f t (x j) := F.inner_sub t
  have fA : F.f t (x (r a)) = 0 := F.zero t _ hA
  have fB : F.f t (x (r (a + 1))) = 0 := F.zero t _ hB
  have fw : F.f t (x (r w)) < 0 := F.neg t _ hwS
  set M : Finset ℝ³ := ((S t).filter (fun q => ∀ j, q ≠ r j)).image x
  have hle : ∀ z ∈ univ.image x, ⟪n, z⟫ ≤ ⟪n, x (r a)⟫ := by
    intro z hz
    obtain ⟨j, -, rfl⟩ := mem_image.mp hz
    have := Nsub j (r a)
    rw [inner_sub_right, fA] at this
    linarith [F.le t j]
  have hA_inner : ⟪n, x (r a)⟫ = ⟪n, x (r a)⟫ := rfl
  have hB_inner : ⟪n, x (r (a + 1))⟫ = ⟪n, x (r a)⟫ := by
    have := Nsub (r (a + 1)) (r a)
    rw [inner_sub_right, fB, fA, sub_self] at this
    linarith
  have hM : ∀ m ∈ M, ∃ s δ : ℝ, 0 < s ∧ s < 1 ∧ δ ≠ 0 ∧
      m = x (r a) + s • (x (r (a + 1)) - x (r a)) + δ • u := by
    intro m hm
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hm
    rw [mem_filter] at hq
    exact hmid q hq.1 hq.2
  have hfar' : ∀ m, m ≠ w → ⟪n, x (r w)⟫ < ⟪n, x (r m)⟫ := by
    intro m hm
    have := Nsub (r w) (r m)
    rw [inner_sub_right] at this
    by_cases hmS : r m ∈ S t
    · have fm0 : F.f t (x (r m)) = 0 := F.zero t _ hmS
      linarith
    · have hlt := hfar m hm hmS
      linarith
  refine hasInwardMotion_faceChord (M := M) hk (fun i => x (r i))
    (fun i => mem_image_of_mem x (mem_univ _)) hle hA_inner hB_inner hnu hρ hcyc ?_ hM hinj hz hfar' hoff
  intro y hy hyM hyc i
  obtain ⟨q, -, rfl⟩ := mem_image.mp hy
  have hq_not_r : ∀ j, q ≠ r j := fun j hj => hyc j (by rw [hj])
  have hq_not_S : q ∉ S t := by
    intro hqS
    apply hyM
    rw [mem_image]
    exact ⟨q, mem_filter.mpr ⟨hqS, hq_not_r⟩, rfl⟩
  exact hin q hq_not_S hq_not_r i

/-- The hypotheses of `hasInwardMotion_faceChord_fac` for facet `t`, packaged as one existential. -/
def FaceChordView {N nf : ℕ} {S : Fin nf → Finset (Fin N)} {x : Fin N → ℝ³}
    (F : S0xFac nf S x) (t : Fin nf) : Prop :=
  ∃ (u : ℝ³) (k : ℕ) (_ : NeZero k) (r : ZMod k → Fin N) (a w : ZMod k) (ρ : ℝ),
    ⟪F.N t, u⟫ = 0 ∧ 3 ≤ k ∧ r a ∈ S t ∧ r (a + 1) ∈ S t ∧ ρ ≠ 0 ∧
    (∀ i j, j ≠ i → j ≠ i + 1 →
      0 < ρ * det3 (x (r (i + 1)) - x (r i)) (x (r j) - x (r i)) u) ∧
    (∀ q, q ∉ S t → (∀ j, q ≠ r j) → ∀ i,
      0 < ρ * det3 (x (r (i + 1)) - x (r i)) (x q - x (r i)) u) ∧
    (∀ q ∈ S t, (∀ j, q ≠ r j) → ∃ s δ : ℝ, 0 < s ∧ s < 1 ∧ δ ≠ 0 ∧
      x q = x (r a) + s • (x (r (a + 1)) - x (r a)) + δ • u) ∧
    Function.Injective (fun i => ⟪x (r i), u⟫) ∧ UniOrSep (fun i => x (r i)) u ∧
    r w ∉ S t ∧
    (∀ m, m ≠ w → r m ∉ S t → F.f t (x (r w)) < F.f t (x (r m))) ∧
    (⟪F.N t, cross (x (r (a + 1)) - x (r a)) (x (r w) - x (r a))⟫ ≠ 0 ∨
      ⟪x (r w) - x (r a), x (r (a + 1)) - x (r a)⟫ < 0 ∨
      ⟪x (r w) - x (r (a + 1)), x (r a) - x (r (a + 1))⟫ < 0)

theorem hasInwardMotion_of_faceChordView {N nf : ℕ} {S : Fin nf → Finset (Fin N)} {x : Fin N → ℝ³}
    (F : S0xFac nf S x) {t : Fin nf} (h : FaceChordView F t) : HasInwardMotion (univ.image x) := by
  rcases h with ⟨u, k, hne, r, a, w, ρ, hnu, hk, hA, hB, hρ, hcyc, hin, hmid, hinj, hz, hwS, hfar, hoff⟩
  have : NeZero k := hne
  exact hasInwardMotion_faceChord_fac F t hnu hk r hA hB hρ hcyc hin hmid hinj hz hwS hfar hoff

end Minimality.FaceChord

namespace Minimality.T24.FaceChord
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT

end Minimality.T24.FaceChord
