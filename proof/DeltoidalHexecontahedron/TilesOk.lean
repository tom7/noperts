module

public import DeltoidalHexecontahedron.Region
public import DeltoidalHexecontahedron.Solid

@[expose] public section

/-!
# All tiles are in a cap or in a tube
-/

namespace DeltoidalHexecontahedron

theorem tiles_ok : tiles.all Tile.ok = true := by decide +kernel

end DeltoidalHexecontahedron

end
