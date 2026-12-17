module

public import KalaiD5.Targets
public import KalaiD5.Examples.Cube
public import KalaiD5.Examples.Sharp

/-!
# Solution

The declarations advertised in `Challenge.lean` are those of the `KalaiD5` library: the
definitions in `KalaiD5.Basic`, `KalaiD5.Geometry.Face`, `KalaiD5.Hanner.Basic` and
`KalaiD5.Examples.Cube`, the 3-cube theorems in `KalaiD5.Examples.Cube`, the sharpness example in
`KalaiD5.Examples.Sharp`, and the three main
theorems in `KalaiD5.Targets`. This module only imports them; `lake comparator` checks that they
have exactly the statements of `Challenge.lean` and use only the permitted axioms.
-/
