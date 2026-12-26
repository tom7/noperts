module

public import MinimalityExtra.ParallelTrianglesUniqueness
public import MinimalityExtra.ParallelTrianglesSmallShift

/-!
# The sliding step of the uniqueness theorem for two parallel triangles and a tip
-/

@[expose] public section

namespace MinimalityExtra.ParallelTriangles

open scoped RealInnerProductSpace

/-- The solid is Rupert if the least of the numbers `h i - m` is at most `24 / 100`. -/
theorem slideCloses : SlideCloses (24 / 100) := by
  intro a b c h₀ h₁ h₂ m t hdet hab hbc hac H h12 h20 hz
  have hdet' := det3_rotate (det3_rotate (det3_swap hdet))
  have hab' := (real_inner_comm a b).trans hab
  have hbc' := (real_inner_comm b c).trans hbc
  have hac' := (real_inner_comm a c).trans hac
  have P : ∀ {A B : ℝ} {x y : ℝ}, x ≤ y → 0 < A → 0 < B → (A < B → (x + y - m) * (B - A) < (x - y) * (A + B)) → 0 < x + y - m → B ≤ A := by
    intro A B x y hxy hA hB h hp
    by_contra! hAB
    have := mul_pos hp (sub_pos.2 hAB)
    have := mul_nonneg (sub_nonneg.2 hxy) (add_pos hA hB).le
    linarith [h hAB]
  have Q : ∀ {A B : ℝ} {x y : ℝ}, y ≤ x → 0 < A → 0 < B → (A < B → (x + y - m) * (B - A) < (x - y) * (A + B)) → A ≤ B → (B - A) * (x + y - m) ≤ (x - y) * (A + B) := by
    intro A B x y hxy hA hB h hAB
    rcases hAB.lt_or_eq with h' | h'
    · linarith [h h']
    · rw [h', sub_self, zero_mul]; exact mul_nonneg (by linarith) (by linarith)
  have w0 := H.ht.trans_lt H.w0
  have w1 := H.ht.trans_lt H.w1
  have w2 := H.ht.trans_lt H.w2
  have hm := H.hm
  have l0 := H.l0
  have l1 := H.l1
  have l2 := H.l2
  have hW := P h12 w1 w2 H.r120.o (by linarith)
  have hW' := P h20 w2 w0 H.r201.o (by linarith)
  rw [← solid_reverse]
  exact isRupert_of_small_shift hdet' H.ht hbc' hab' hac' rfl rfl rfl hm l1 h12 h20 H.u0 hz (by linarith [H.r210.k]) (by linarith [H.r012.e]) hW (Q h12 w2 w1 H.r210.o hW) hW' (Q h20 w0 w2 H.r021.o hW')

end MinimalityExtra.ParallelTriangles

end
