module

public import MinimalityExtra
public import MinimalityExtra.EdgeOnSection

/-!
# A shadow in a parallelogram section, tested by two widths

Proof of `ParallelogramSectionIsRupert`, from `EdgeLongerThanShadowIsRupert`.
-/

@[expose] public section

namespace MinimalityExtra

open scoped RealInnerProductSpace

/-- Proof of `ParallelogramSectionIsRupert`. -/
theorem parallelogramSectionIsRupert : ParallelogramSectionIsRupert := by
  intro V e f p W H k he hf hV h1 h2 h3 h4 hH hW
  have hne : V.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]; rintro rfl; simp at hV
  obtain ⟨o, ho, hmin⟩ := V.exists_min_image (fun v => ⟪e 1, v⟫) hne
  have hH0 : 0 < H := by simpa using hH o ho o ho
  refine edgeLongerThanShadowIsRupert V e f o p W H (k * H) (W + k * H) he hf hV h1 h2 ?_ ?_
    (fun v hv => ⟨by rw [inner_sub_right]; linarith [hmin v hv], hH o ho v hv⟩) fun v hv w hw => ?_
  · convert h3 using 1; module
  · convert h4 using 1; module
  · have h := hW v hv w hw
    rw [inner_sub_left, real_inner_smul_left] at h
    have e1 : k * H / H = k := by field_simp
    have e2 : (W - (W + k * H)) / H = -k := by field_simp; ring
    rw [e1, e2]
    simp only [inner_sub_right] at h ⊢
    linarith

end MinimalityExtra
