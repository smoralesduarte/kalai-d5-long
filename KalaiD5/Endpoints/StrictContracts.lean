module

public import KalaiD5.Endpoints.Assembly
public import KalaiD5.Endpoints.RowFourteen
public import KalaiD5.Endpoints.RowSixteenSixteen
public import KalaiD5.Endpoints.RowSixteenEighteen
public import KalaiD5.Endpoints.RowSixteenTwenty
public import KalaiD5.Endpoints.RowSixteenTwentyTwo
public import KalaiD5.Endpoints.RowSixteenTwentyFour
public import KalaiD5.Endpoints.RowEighteenEighteen
public import KalaiD5.Endpoints.RowTwentyEighteen
public import KalaiD5.Endpoints.RowEighteenTwentyTwo
public import KalaiD5.Endpoints.RowTwentyTwenty

@[expose] public section

/-!
# The strict contracts are proved

The strict contracts for the assembly bound and the target bound.

* `strictContracts : StrictContracts`: the conjunction of the row theorems, in the
  conjunct order of `StrictContracts` (`KalaiD5/Endpoints/Assembly.lean`).

With `kalai_d5_bound_of_strictContracts` this proves the bound target `kalai_d5_bound`
(`KalaiD5/Targets.lean`).
-/

namespace KalaiD5

/-- **The strict contracts hold** (strict contracts): every strict row
`(14, m)`, `(m, 14)`, `(16,16)`, `(16,18)`, `(18,16)`, `(16,20)`, `(20,16)`, `(16,22)`, `(22,16)`,
`(16,24)`, `(24,16)`, `(18,18)`, `(18,20)`, `(20,18)`, `(18,22)`, `(22,18)` and `(20,20)` is excluded,
each by its row theorem. -/
theorem strictContracts : StrictContracts :=
  ⟨strictRow_fourteen,
    strictRow_sixteen_sixteen,
    strictRow_sixteen_eighteen, strictRow_eighteen_sixteen,
    strictRow_sixteen_twenty, strictRow_twenty_sixteen,
    strictRow_sixteen_twentyTwo, strictRow_twentyTwo_sixteen,
    strictRow_sixteen_twentyFour, strictRow_twentyFour_sixteen,
    strictRow_eighteen_eighteen,
    strictRow_eighteen_twenty, strictRow_twenty_eighteen,
    strictRow_eighteen_twentyTwo, strictRow_twentyTwo_eighteen,
    strictRow_twenty_twenty⟩

end KalaiD5
