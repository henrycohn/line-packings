module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

/-! # Gram checks for row 27686 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_14_gram1299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1298_left.bind (run row27686Orientation.signs 17 0x32107032a27121303210a2732130321050435471213082a775a18471437132718731))).map Grid.toRows)
private def box27686_14_gram1299_run0 : Option (Grid 12) := box27686_14_gram1299_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1299_run0_eq : (box27686_14_gram1298_left.bind (run row27686Orientation.signs 17 0x32107032a27121303210a2732130321050435471213082a775a18471437132718731)) = box27686_14_gram1299_run0 := by decide +kernel

private theorem box27686_14_gram1299_run : box27686_14_gram1298_left.bind (run row27686Orientation.signs 17 0x32107032a27121303210a2732130321050435471213082a775a18471437132718731) = box27686_14_gram1299_run0 :=
  box27686_14_gram1299_run0_eq

private def box27686_14_gram1299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1299_run0 0 0 3 7 (134763848121917) false).map Grid.toRows)
private def box27686_14_gram1299_left : Option (Grid 12) := box27686_14_gram1299_leftRows.map Grid.ofRows
private theorem box27686_14_gram1299_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1299_run0 0 0 3 7 (134763848121917) false = box27686_14_gram1299_left := by decide +kernel

private def box27686_14_gram1299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1299_run0 0 0 3 7 (134763848121917) true).map Grid.toRows)
private def box27686_14_gram1299_right : Option (Grid 12) := box27686_14_gram1299_rightRows.map Grid.ofRows
private theorem box27686_14_gram1299_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1299_run0 0 0 3 7 (134763848121917) true = box27686_14_gram1299_right := by decide +kernel

private def box27686_14_gram1300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1299_left.bind (run row27686Orientation.signs 3 0x827391737031))).map Grid.toRows)
private def box27686_14_gram1300_run0 : Option (Grid 12) := box27686_14_gram1300_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1300_run0_eq : (box27686_14_gram1299_left.bind (run row27686Orientation.signs 3 0x827391737031)) = box27686_14_gram1300_run0 := by decide +kernel

private theorem box27686_14_gram1300_run : box27686_14_gram1299_left.bind (run row27686Orientation.signs 3 0x827391737031) = box27686_14_gram1300_run0 :=
  box27686_14_gram1300_run0_eq

private def box27686_14_gram1300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1300_run0 0 0 1 10 (90676120585678) false).map Grid.toRows)
private def box27686_14_gram1300_left : Option (Grid 12) := box27686_14_gram1300_leftRows.map Grid.ofRows
private theorem box27686_14_gram1300_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1300_run0 0 0 1 10 (90676120585678) false = box27686_14_gram1300_left := by decide +kernel

private def box27686_14_gram1300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1300_run0 0 0 1 10 (90676120585678) true).map Grid.toRows)
private def box27686_14_gram1300_right : Option (Grid 12) := box27686_14_gram1300_rightRows.map Grid.ofRows
private theorem box27686_14_gram1300_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1300_run0 0 0 1 10 (90676120585678) true = box27686_14_gram1300_right := by decide +kernel

private def box27686_14_gram1301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1300_left.bind (run row27686Orientation.signs 10 0x8174817387a18490984084a7807387a282a1a471))).map Grid.toRows)
private def box27686_14_gram1301_run0 : Option (Grid 12) := box27686_14_gram1301_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1301_run0_eq : (box27686_14_gram1300_left.bind (run row27686Orientation.signs 10 0x8174817387a18490984084a7807387a282a1a471)) = box27686_14_gram1301_run0 := by decide +kernel

private theorem box27686_14_gram1301_run : box27686_14_gram1300_left.bind (run row27686Orientation.signs 10 0x8174817387a18490984084a7807387a282a1a471) = box27686_14_gram1301_run0 :=
  box27686_14_gram1301_run0_eq

def box27686_14_gram1301 : Tree 12 := .close 10 0x8174817387a18490984084a7807387a282a1a471
private theorem box27686_14_gram1301_checked : box27686_14_gram1301.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1300_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1301_run (by decide +kernel)

private def box27686_14_gram1302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1300_right.bind (run row27686Orientation.signs 32 0x71a881a771848174817387a187318490984084a7718481748173807387a14081a471873170318490a480984084a7a0877184708481748173807387a14081a471873170318490a480984084a7718481748173a073807387a14081a471873170318490a480984084a771848173807387a14081a471873170318490a480984084a771848173807387a1408184a08490a480984084a78173807387a140818471a4908490a980a940984084a78173a073807387a14081a051a32184a08490984084a7a0738073507387a275a182a1a471a271a051a941a321))).map Grid.toRows)
private def box27686_14_gram1302_run0 : Option (Grid 12) := box27686_14_gram1302_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1302_run0_eq : (box27686_14_gram1300_right.bind (run row27686Orientation.signs 32 0x71a881a771848174817387a187318490984084a7718481748173807387a14081a471873170318490a480984084a7a0877184708481748173807387a14081a471873170318490a480984084a7718481748173a073807387a14081a471873170318490a480984084a771848173807387a14081a471873170318490a480984084a771848173807387a1408184a08490a480984084a78173807387a140818471a4908490a980a940984084a78173a073807387a14081a051a32184a08490984084a7a0738073507387a275a182a1a471a271a051a941a321)) = box27686_14_gram1302_run0 := by decide +kernel

private def box27686_14_gram1302_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1302_run0.bind (run row27686Orientation.signs 32 0x71a881a771848174817387a187318490984084a7718481748173807387a14081a471873170318490a480984084a7a0877184708481748173807387a14081a471873170318490a480984084a7718481748173a073807387a14081a471873170318490a480984084a771848173807387a14081a471873170318490a480984084a771848173807387a1408184a08490a480984084a78173))).map Grid.toRows)
private def box27686_14_gram1302_run32 : Option (Grid 12) := box27686_14_gram1302_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1302_run32_eq : (box27686_14_gram1302_run0.bind (run row27686Orientation.signs 32 0x71a881a771848174817387a187318490984084a7718481748173807387a14081a471873170318490a480984084a7a0877184708481748173807387a14081a471873170318490a480984084a7718481748173a073807387a14081a471873170318490a480984084a771848173807387a14081a471873170318490a480984084a771848173807387a1408184a08490a480984084a78173)) = box27686_14_gram1302_run32 := by decide +kernel

private def box27686_14_gram1302_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1302_run32.bind (run row27686Orientation.signs 32 0x71a881a771848174817387a187318490984084a7718481748173807387a14081a471873170318490a480984084a7a0877184708481748173807387a14081a471873170318490a480984084a7718481748173a0738073))).map Grid.toRows)
private def box27686_14_gram1302_run64 : Option (Grid 12) := box27686_14_gram1302_run64Rows.map Grid.ofRows
private theorem box27686_14_gram1302_run64_eq : (box27686_14_gram1302_run32.bind (run row27686Orientation.signs 32 0x71a881a771848174817387a187318490984084a7718481748173807387a14081a471873170318490a480984084a7a0877184708481748173807387a14081a471873170318490a480984084a7718481748173a0738073)) = box27686_14_gram1302_run64 := by decide +kernel

private def box27686_14_gram1302_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1302_run64.bind (run row27686Orientation.signs 11 0x71a881a771848174817387a187318490984084a77184))).map Grid.toRows)
private def box27686_14_gram1302_run96 : Option (Grid 12) := box27686_14_gram1302_run96Rows.map Grid.ofRows
private theorem box27686_14_gram1302_run96_eq : (box27686_14_gram1302_run64.bind (run row27686Orientation.signs 11 0x71a881a771848174817387a187318490984084a77184)) = box27686_14_gram1302_run96 := by decide +kernel

private theorem box27686_14_gram1302_run : box27686_14_gram1300_right.bind (run row27686Orientation.signs 107 0x71a881a771848174817387a187318490984084a7718481748173807387a14081a471873170318490a480984084a7a0877184708481748173807387a14081a471873170318490a480984084a7718481748173a073807387a14081a471873170318490a480984084a771848173807387a14081a471873170318490a480984084a771848173807387a1408184a08490a480984084a78173807387a140818471a4908490a980a940984084a78173a073807387a14081a051a32184a08490984084a7a0738073507387a275a182a1a471a271a051a941a321) = box27686_14_gram1302_run96 :=
  run_from_eq row27686Orientation.signs 32 75 0x71a881a771848174817387a187318490984084a7718481748173807387a14081a471873170318490a480984084a7a0877184708481748173807387a14081a471873170318490a480984084a7718481748173a073807387a14081a471873170318490a480984084a771848173807387a14081a471873170318490a480984084a771848173807387a1408184a08490a480984084a78173807387a140818471a4908490a980a940984084a78173a073807387a14081a051a32184a08490984084a7a0738073507387a275a182a1a471a271a051a941a321 box27686_14_gram1302_run0_eq (run_from_eq row27686Orientation.signs 32 43 0x71a881a771848174817387a187318490984084a7718481748173807387a14081a471873170318490a480984084a7a0877184708481748173807387a14081a471873170318490a480984084a7718481748173a073807387a14081a471873170318490a480984084a771848173807387a14081a471873170318490a480984084a771848173807387a1408184a08490a480984084a78173 box27686_14_gram1302_run32_eq (run_from_eq row27686Orientation.signs 32 11 0x71a881a771848174817387a187318490984084a7718481748173807387a14081a471873170318490a480984084a7a0877184708481748173807387a14081a471873170318490a480984084a7718481748173a0738073 box27686_14_gram1302_run64_eq (box27686_14_gram1302_run96_eq)))

def box27686_14_gram1302 : Tree 12 := .close 107 0x71a881a771848174817387a187318490984084a7718481748173807387a14081a471873170318490a480984084a7a0877184708481748173807387a14081a471873170318490a480984084a7718481748173a073807387a14081a471873170318490a480984084a771848173807387a14081a471873170318490a480984084a771848173807387a1408184a08490a480984084a78173807387a140818471a4908490a980a940984084a78173a073807387a14081a051a32184a08490984084a7a0738073507387a275a182a1a471a271a051a941a321
private theorem box27686_14_gram1302_checked : box27686_14_gram1302.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1300_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1302_run (by decide +kernel)

def box27686_14_gram1300 : Tree 12 := .split 3 0x827391737031 1 10 (90676120585678) box27686_14_gram1301 box27686_14_gram1302
private theorem box27686_14_gram1300_checked : box27686_14_gram1300.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1299_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1300_run box27686_14_gram1300_left_eq box27686_14_gram1300_right_eq box27686_14_gram1301_checked box27686_14_gram1302_checked

private def box27686_14_gram1303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1299_right.bind (run row27686Orientation.signs 4 0x71a5713232717531))).map Grid.toRows)
private def box27686_14_gram1303_run0 : Option (Grid 12) := box27686_14_gram1303_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1303_run0_eq : (box27686_14_gram1299_right.bind (run row27686Orientation.signs 4 0x71a5713232717531)) = box27686_14_gram1303_run0 := by decide +kernel

private theorem box27686_14_gram1303_run : box27686_14_gram1299_right.bind (run row27686Orientation.signs 4 0x71a5713232717531) = box27686_14_gram1303_run0 :=
  box27686_14_gram1303_run0_eq

def box27686_14_gram1303 : Tree 12 := .close 4 0x71a5713232717531
private theorem box27686_14_gram1303_checked : box27686_14_gram1303.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1299_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1303_run (by decide +kernel)

def box27686_14_gram1299 : Tree 12 := .split 17 0x32107032a27121303210a2732130321050435471213082a775a18471437132718731 3 7 (134763848121917) box27686_14_gram1300 box27686_14_gram1303
theorem box27686_14_gram1299_checked : box27686_14_gram1299.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1298_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1299_run box27686_14_gram1299_left_eq box27686_14_gram1299_right_eq box27686_14_gram1300_checked box27686_14_gram1303_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
