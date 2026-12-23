-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Definitions

/-!
# The curl on the square torus
-/

@[expose] public section

namespace BoseGas2D.Planar

variable {n : ℕ}

/-- The counterclockwise signed sum of an edge field around a face. -/
def curl {A : Type*} [AddCommGroup A] (E : Edge n → A) (x : Vertex n) : A :=
  E (x, .east) + E ((x.1 + 1, x.2), .north) - E ((x.1, x.2 + 1), .east) - E (x, .north)

end BoseGas2D.Planar
