module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_19_gram1427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1426_left.bind (run row27686Orientation.signs 5 0x507375a1437175317031))).map Grid.toRows)
private def box27686_19_gram1427_run0 : Option (Grid 12) := box27686_19_gram1427_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1427_run0_eq : (box27686_19_gram1426_left.bind (run row27686Orientation.signs 5 0x507375a1437175317031)) = box27686_19_gram1427_run0 := by decide +kernel

private theorem box27686_19_gram1427_run : box27686_19_gram1426_left.bind (run row27686Orientation.signs 5 0x507375a1437175317031) = box27686_19_gram1427_run0 :=
  box27686_19_gram1427_run0_eq

private def box27686_19_gram1427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1427_run0 0 0 1 10 (138624396537688) false).map Grid.toRows)
private def box27686_19_gram1427_left : Option (Grid 12) := box27686_19_gram1427_leftRows.map Grid.ofRows
private theorem box27686_19_gram1427_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1427_run0 0 0 1 10 (138624396537688) false = box27686_19_gram1427_left := by decide +kernel

private def box27686_19_gram1427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1427_run0 0 0 1 10 (138624396537688) true).map Grid.toRows)
private def box27686_19_gram1427_right : Option (Grid 12) := box27686_19_gram1427_rightRows.map Grid.ofRows
private theorem box27686_19_gram1427_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1427_run0 0 0 1 10 (138624396537688) true = box27686_19_gram1427_right := by decide +kernel

private def box27686_19_gram1428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1427_left.bind (run row27686Orientation.signs 28 0x807387a0807387a0807387a0807387a0807387a0807387a0807387a0807384a787a3a073a34140314351a37554715371705175a1a471a051))).map Grid.toRows)
private def box27686_19_gram1428_run0 : Option (Grid 12) := box27686_19_gram1428_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1428_run0_eq : (box27686_19_gram1427_left.bind (run row27686Orientation.signs 28 0x807387a0807387a0807387a0807387a0807387a0807387a0807387a0807384a787a3a073a34140314351a37554715371705175a1a471a051)) = box27686_19_gram1428_run0 := by decide +kernel

private theorem box27686_19_gram1428_run : box27686_19_gram1427_left.bind (run row27686Orientation.signs 28 0x807387a0807387a0807387a0807387a0807387a0807387a0807387a0807384a787a3a073a34140314351a37554715371705175a1a471a051) = box27686_19_gram1428_run0 :=
  box27686_19_gram1428_run0_eq

private def box27686_19_gram1428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1428_run0 0 0 3 7 (76643224788993) false).map Grid.toRows)
private def box27686_19_gram1428_left : Option (Grid 12) := box27686_19_gram1428_leftRows.map Grid.ofRows
private theorem box27686_19_gram1428_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1428_run0 0 0 3 7 (76643224788993) false = box27686_19_gram1428_left := by decide +kernel

private def box27686_19_gram1428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1428_run0 0 0 3 7 (76643224788993) true).map Grid.toRows)
private def box27686_19_gram1428_right : Option (Grid 12) := box27686_19_gram1428_rightRows.map Grid.ofRows
private theorem box27686_19_gram1428_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1428_run0 0 0 3 7 (76643224788993) true = box27686_19_gram1428_right := by decide +kernel

private def box27686_19_gram1429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1428_left.bind (run row27686Orientation.signs 20 0x7193978387a1917481939783917387a09840917497838073874187a0849098408073703187a084a0))).map Grid.toRows)
private def box27686_19_gram1429_run0 : Option (Grid 12) := box27686_19_gram1429_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1429_run0_eq : (box27686_19_gram1428_left.bind (run row27686Orientation.signs 20 0x7193978387a1917481939783917387a09840917497838073874187a0849098408073703187a084a0)) = box27686_19_gram1429_run0 := by decide +kernel

private theorem box27686_19_gram1429_run : box27686_19_gram1428_left.bind (run row27686Orientation.signs 20 0x7193978387a1917481939783917387a09840917497838073874187a0849098408073703187a084a0) = box27686_19_gram1429_run0 :=
  box27686_19_gram1429_run0_eq

def box27686_19_gram1429 : Tree 12 := .close 20 0x7193978387a1917481939783917387a09840917497838073874187a0849098408073703187a084a0
private theorem box27686_19_gram1429_checked : box27686_19_gram1429.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1428_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1429_run (by decide +kernel)

private def box27686_19_gram1430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1428_right.bind (run row27686Orientation.signs 3 0x703171a57531))).map Grid.toRows)
private def box27686_19_gram1430_run0 : Option (Grid 12) := box27686_19_gram1430_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1430_run0_eq : (box27686_19_gram1428_right.bind (run row27686Orientation.signs 3 0x703171a57531)) = box27686_19_gram1430_run0 := by decide +kernel

private theorem box27686_19_gram1430_run : box27686_19_gram1428_right.bind (run row27686Orientation.signs 3 0x703171a57531) = box27686_19_gram1430_run0 :=
  box27686_19_gram1430_run0_eq

def box27686_19_gram1430 : Tree 12 := .close 3 0x703171a57531
private theorem box27686_19_gram1430_checked : box27686_19_gram1430.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1428_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1430_run (by decide +kernel)

def box27686_19_gram1428 : Tree 12 := .split 28 0x807387a0807387a0807387a0807387a0807387a0807387a0807387a0807384a787a3a073a34140314351a37554715371705175a1a471a051 3 7 (76643224788993) box27686_19_gram1429 box27686_19_gram1430
private theorem box27686_19_gram1428_checked : box27686_19_gram1428.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1427_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1428_run box27686_19_gram1428_left_eq box27686_19_gram1428_right_eq box27686_19_gram1429_checked box27686_19_gram1430_checked

private def box27686_19_gram1431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1427_right.bind (run row27686Orientation.signs 3 0x753171a575a1))).map Grid.toRows)
private def box27686_19_gram1431_run0 : Option (Grid 12) := box27686_19_gram1431_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1431_run0_eq : (box27686_19_gram1427_right.bind (run row27686Orientation.signs 3 0x753171a575a1)) = box27686_19_gram1431_run0 := by decide +kernel

private theorem box27686_19_gram1431_run : box27686_19_gram1427_right.bind (run row27686Orientation.signs 3 0x753171a575a1) = box27686_19_gram1431_run0 :=
  box27686_19_gram1431_run0_eq

def box27686_19_gram1431 : Tree 12 := .close 3 0x753171a575a1
private theorem box27686_19_gram1431_checked : box27686_19_gram1431.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1427_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1431_run (by decide +kernel)

def box27686_19_gram1427 : Tree 12 := .split 5 0x507375a1437175317031 1 10 (138624396537688) box27686_19_gram1428 box27686_19_gram1431
theorem box27686_19_gram1427_checked : box27686_19_gram1427.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1426_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1427_run box27686_19_gram1427_left_eq box27686_19_gram1427_right_eq box27686_19_gram1428_checked box27686_19_gram1431_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
