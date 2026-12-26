module

public import CompactDeltoidalHexecontahedron.Region
public import CompactDeltoidalHexecontahedron.Solid

@[expose] public section

/-!
# All tiles are in a cap or in a tube
-/

namespace CompactDeltoidalHexecontahedron

theorem tiles_ok : tiles.all Tile.ok = true := by decide +kernel

end CompactDeltoidalHexecontahedron

end
