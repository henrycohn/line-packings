module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box14.Bounds

/-! # Gram checks for row 17549 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17549_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_14_gram54_left.bind (run row17549Orientation.signs 32 0x328773a5a395a54353b2b34275329586a395a37542659853a54364b253b27382b342753286b185b182b185216421a395b154425353b261b251b27382b562813285b182b1b261b521b321b16261525321))).map Grid.toRows)
private def box17549_14_gram55_run0 : Option (Grid 12) := box17549_14_gram55_run0Rows.map Grid.ofRows
private theorem box17549_14_gram55_run0_eq : (box17549_14_gram54_left.bind (run row17549Orientation.signs 32 0x328773a5a395a54353b2b34275329586a395a37542659853a54364b253b27382b342753286b185b182b185216421a395b154425353b261b251b27382b562813285b182b1b261b521b321b16261525321)) = box17549_14_gram55_run0 := by decide +kernel

private def box17549_14_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_14_gram55_run0.bind (run row17549Orientation.signs 8 0x328773a5a395a54353b2b34275329586))).map Grid.toRows)
private def box17549_14_gram55_run32 : Option (Grid 12) := box17549_14_gram55_run32Rows.map Grid.ofRows
private theorem box17549_14_gram55_run32_eq : (box17549_14_gram55_run0.bind (run row17549Orientation.signs 8 0x328773a5a395a54353b2b34275329586)) = box17549_14_gram55_run32 := by decide +kernel

private theorem box17549_14_gram55_run : box17549_14_gram54_left.bind (run row17549Orientation.signs 40 0x328773a5a395a54353b2b34275329586a395a37542659853a54364b253b27382b342753286b185b182b185216421a395b154425353b261b251b27382b562813285b182b1b261b521b321b16261525321) = box17549_14_gram55_run32 :=
  run_from_eq row17549Orientation.signs 32 8 0x328773a5a395a54353b2b34275329586a395a37542659853a54364b253b27382b342753286b185b182b185216421a395b154425353b261b251b27382b562813285b182b1b261b521b321b16261525321 box17549_14_gram55_run0_eq (box17549_14_gram55_run32_eq)

def box17549_14_gram55 : Tree 12 := .close 40 0x328773a5a395a54353b2b34275329586a395a37542659853a54364b253b27382b342753286b185b182b185216421a395b154425353b261b251b27382b562813285b182b1b261b521b321b16261525321
theorem box17549_14_gram55_checked : box17549_14_gram55.checkToFrom row17549Orientation.signs (fun _ => false) box17549_14_gram54_left = true :=
  Tree.checkToFrom_close_eq box17549_14_gram55_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
