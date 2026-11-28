module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box13.Bounds

/-! # Gram checks for row 18909 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_13_gram26_right.bind (run row18909Orientation.signs 29 0x65326371762165946194649372936193725391536392539143516390213032107195937592532153549153919531903193759175759153919351))).map Grid.toRows)
private def box18909_13_gram54_run0 : Option (Grid 12) := box18909_13_gram54_run0Rows.map Grid.ofRows
private theorem box18909_13_gram54_run0_eq : (box18909_13_gram26_right.bind (run row18909Orientation.signs 29 0x65326371762165946194649372936193725391536392539143516390213032107195937592532153549153919531903193759175759153919351)) = box18909_13_gram54_run0 := by decide +kernel

private theorem box18909_13_gram54_run : box18909_13_gram26_right.bind (run row18909Orientation.signs 29 0x65326371762165946194649372936193725391536392539143516390213032107195937592532153549153919531903193759175759153919351) = box18909_13_gram54_run0 :=
  box18909_13_gram54_run0_eq

def box18909_13_gram54 : Tree 12 := .close 29 0x65326371762165946194649372936193725391536392539143516390213032107195937592532153549153919531903193759175759153919351
theorem box18909_13_gram54_checked : box18909_13_gram54.checkToFrom row18909Orientation.signs (fun _ => false) box18909_13_gram26_right = true :=
  Tree.checkToFrom_close_eq box18909_13_gram54_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
