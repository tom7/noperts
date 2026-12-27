module

public import MinimalityExtra.M12MirrorData

/-!
# The test of the cover for the SeptopertM12: tree

The kernel runs `check` on the tree of `M12MirrorData.lean`, in integer arithmetic.
-/

@[expose] public section

namespace NearSept.M12

theorem check_tree : check points tree [(H, false)] = true := by decide +kernel

end NearSept.M12
