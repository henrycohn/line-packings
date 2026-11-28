module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Box14.Bounds

/-! # Gram checks for row 17479 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17479_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram6_left.bind (run row17479Orientation.signs 32 0x93616321916021503210619390839853914363526152605280325321432150219560946021509540213053205120321060524251502140219460213032104253405121505310))).map Grid.toRows)
private def box17479_14_gram7_run0 : Option (Grid 12) := box17479_14_gram7_run0Rows.map Grid.ofRows
private theorem box17479_14_gram7_run0_eq : (box17479_14_gram6_left.bind (run row17479Orientation.signs 32 0x93616321916021503210619390839853914363526152605280325321432150219560946021509540213053205120321060524251502140219460213032104253405121505310)) = box17479_14_gram7_run0 := by decide +kernel

private def box17479_14_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram7_run0.bind (run row17479Orientation.signs 3 0x936163219160))).map Grid.toRows)
private def box17479_14_gram7_run32 : Option (Grid 12) := box17479_14_gram7_run32Rows.map Grid.ofRows
private theorem box17479_14_gram7_run32_eq : (box17479_14_gram7_run0.bind (run row17479Orientation.signs 3 0x936163219160)) = box17479_14_gram7_run32 := by decide +kernel

private theorem box17479_14_gram7_run : box17479_14_gram6_left.bind (run row17479Orientation.signs 35 0x93616321916021503210619390839853914363526152605280325321432150219560946021509540213053205120321060524251502140219460213032104253405121505310) = box17479_14_gram7_run32 :=
  run_from_eq row17479Orientation.signs 32 3 0x93616321916021503210619390839853914363526152605280325321432150219560946021509540213053205120321060524251502140219460213032104253405121505310 box17479_14_gram7_run0_eq (box17479_14_gram7_run32_eq)

def box17479_14_gram7 : Tree 12 := .close 35 0x93616321916021503210619390839853914363526152605280325321432150219560946021509540213053205120321060524251502140219460213032104253405121505310
theorem box17479_14_gram7_checked : box17479_14_gram7.checkToFrom row17479Orientation.signs (fun _ => false) box17479_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box17479_14_gram7_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
