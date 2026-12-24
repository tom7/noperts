module

public import Minimality.Type29.RimW

/-!
# Type 29: the second view, the rim 02465 at the common direction of the facets 1456 and 234

When `z1 ≤ z2` at `vW` the rim 12364 gives nothing (`RimW.core_false` excludes everything else).  Then use the direction `w = (g, e, 0)`, `g = 1 + c - k`, of the line of 1456 and 234.
In the frame `B = x4 - x6`, `C = x5 - x6` both views are in the plane of 1456, and `w` is in the cone of `-vW` and `-C`:

* `row_D`: `0 ≤ ⟪x1 - x4, B⟫`, from the rim 0143 at the line of 023 and 346.
* `modesV`: a failure of the rim 02465 at `w` is `z6 ≤ z4`, or `z4 ≤ z2`, or (`z5 ≤ z0` and `z5 ≤ z6`): three statements for the ten failure modes.
* `w3_false`: `⟪x2 - x1, ·⟫ ≥ 0` at `vW` (the failure there) and at `C` (`row12_C`), so at `-w`; with `k (x0 - x1) = h (x2 - x1) - vW` all three statements fail.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.RimCerts

namespace Minimality.H29.RimV
open Minimality.H29.Edge34 Minimality.H29.RimCerts12 Minimality.H29.RimW

def cycV : ZMod 5 → Fin 7 := ![0, 2, 4, 6, 5]
def upV : Finset (Fin 9) := {0, 1, 4, 5}
def dnV : Finset (Fin 9) := {2, 3, 6, 7, 8}

section geom
variable {x : Fin 7 → ℝ³}

/-- **Three statements for the ten failure modes of 02465**, at any view of the closed cone with a direction `d` into the open cone. -/
theorem modesV (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) {v d : Fin 3 → ℝ}
    (hv : ∀ i, 0 < (if i ∈ upV then (1 : ℝ) else -1) * ffp a b h c e k s t (v 0) (v 1) (v 2) i ∨
      (0 ≤ (if i ∈ upV then (1 : ℝ) else -1) * ffp a b h c e k s t (v 0) (v 1) (v 2) i ∧
        0 < (if i ∈ upV then (1 : ℝ) else -1) * ffp a b h c e k s t (d 0) (d 1) (d 2) i)) :
    let y := fun i => ⟪x i, Y N (v 0) (v 1) (v 2)⟫
    y 4 ≤ y 6 ∨ y 2 ≤ y 4 ∨ (y 0 ≤ y 5 ∧ y 6 ≤ y 5) := by
  intro y
  obtain ⟨K, hK, hKi⟩ := exists_K _ _ hv
  have hlin : ∀ i, ffp a b h c e k s t (K * v 0 + d 0) (K * v 1 + d 1) (K * v 2 + d 2) i =
      K * ffp a b h c e k s t (v 0) (v 1) (v 2) i + ffp a b h c e k s t (d 0) (d 1) (d 2) i := by
    intro i; fin_cases i <;> simp [ffp] <;> ring
  obtain ⟨B, b', c', d', h1, h2, h3, h4, hm⟩ := CertTree.rim_mode N hN L (m := 5) (by norm_num) (cyc := cycV) (by decide) (U := upV) (D := dnV)
    (by decide) (v := v) (I := ![K * v 0 + d 0, K * v 1 + d 1, K * v 2 + d 2])
    (fun i hi => by
      have h5 := hv i
      have h6 := hKi i
      simp only [hi, ite_true, one_mul] at h5 h6
      refine ⟨h5.elim le_of_lt And.left, ?_⟩
      show 0 < ffp a b h c e k s t (K * v 0 + d 0) (K * v 1 + d 1) (K * v 2 + d 2) i
      rw [hlin]; exact h6)
    (fun i hi => by
      have hi' : i ∉ upV := by revert i; decide
      have h5 := hv i
      have h6 := hKi i
      simp only [hi', ite_false] at h5 h6
      refine ⟨by rcases h5 with h5 | h5 <;> linarith [h5], ?_⟩
      show ffp a b h c e k s t (K * v 0 + d 0) (K * v 1 + d 1) (K * v 2 + d 2) i < 0
      rw [hlin]; linarith)
  have r1 := hm _ (List.mem_cons_self ..)
  have r2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have r3 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have r4 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  clear hm
  have r1 : y (cycV (B + b')) ≤ y (cycV B) := r1
  have r2 : y (cycV (B + b')) ≤ y (cycV (B + c')) := r2
  have r3 : y (cycV (B + d')) ≤ y (cycV B) := r3
  have r4 : y (cycV (B + d')) ≤ y (cycV (B + c')) := r4
  have key : ∀ B : ZMod 5, ∀ b' c' d' : Fin 5, 0 < b' → b' < c' → c' < d' →
      (cycV (B + (b' : ℕ)), cycV B, cycV (B + (c' : ℕ)), cycV (B + (d' : ℕ))) ∈
        ([(2, 0, 4, 6), (2, 0, 4, 5), (2, 0, 6, 5), (4, 0, 6, 5), (4, 2, 6, 5), (4, 2, 6, 0), (4, 2, 5, 0), (6, 2, 5, 0), (6, 4, 5, 0), (6, 4, 5, 2), (6, 4, 0, 2), (5, 4, 0, 2), (5, 6, 0, 2), (5, 6, 0, 4), (5, 6, 2, 4), (0, 6, 2, 4), (0, 5, 2, 4), (0, 5, 2, 6), (0, 5, 4, 6), (2, 5, 4, 6)] : List (Fin 7 × Fin 7 × Fin 7 × Fin 7)) := by decide
  have hq := key B ⟨b', by omega⟩ ⟨c', by omega⟩ ⟨d', h4⟩ h1 h2 h3
  simp only at hq
  generalize cycV (B + (b' : ℕ)) = p at *
  generalize cycV B = q at *
  generalize cycV (B + (c' : ℕ)) = r at *
  generalize cycV (B + (d' : ℕ)) = u at *
  clear key hv hKi hlin
  by_contra hcon
  push Not at hcon
  obtain ⟨n1, n2, n3⟩ := hcon
  clear_value y
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hq
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq <;> obtain ⟨rfl, rfl, rfl, rfl⟩ := hq <;>
    first
    | linarith
    | (exact absurd (n3 (by linarith)) (by linarith))

end geom

end Minimality.H29.RimV
