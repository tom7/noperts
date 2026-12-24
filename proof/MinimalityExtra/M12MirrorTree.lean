module

public import MathlibSubset
public import MinimalityExtra.M12MirrorData
-- Not used here: it keeps a build from running this kernel check (5 GB) together with those for M18.
import MinimalityExtra.M18MirrorImage

/-!
# The test of the cover for the SeptopertM12: tree

The kernel runs `check` on the tree of `M12MirrorData.lean`, in integer arithmetic.
-/

@[expose] public section

namespace NearSept.M12

theorem check_tree : check points tree [(H, false)] = true := by decide +kernel

end NearSept.M12
