module

public import MathlibSubset
public import MinimalityExtra.M12MirrorData
-- Not used here: it keeps a build from running both kernel checks at the same time.
import MinimalityExtra.M12MirrorTree

/-!
# The test of the cover for the SeptopertM12: mirror image of the tree

The kernel runs `check` on the mirror image of the tree of `M12MirrorData.lean`, in integer arithmetic.
-/

@[expose] public section

namespace NearSept.M12

theorem check_mirror : check points tree.mirror [(H.neg, false)] = true := by decide +kernel

end NearSept.M12
