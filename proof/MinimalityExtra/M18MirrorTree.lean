module

public import MathlibSubset
public import MinimalityExtra.M18MirrorData

/-!
# The test of the cover for the SeptopertM18: tree

The kernel runs `check` on the tree of `M18MirrorData.lean`, in integer arithmetic.
-/

@[expose] public section

namespace NearSept.M18

theorem check_tree : check points tree [(H, false)] = true := by decide +kernel

end NearSept.M18
