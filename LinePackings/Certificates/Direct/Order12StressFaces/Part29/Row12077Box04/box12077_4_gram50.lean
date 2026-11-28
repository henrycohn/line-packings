module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box04.Bounds

/-! # Gram checks for row 12077 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12077_4_gram50_run : box12077_4_gram14_right.bind (run row12077Orientation.signs 0 0x0) = box12077_4_gram14_right :=
  run_from_zero row12077Orientation.signs 0 box12077_4_gram14_right

private def box12077_4_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram14_right 0 0 8 10 (-64837470614227) false).map Grid.toRows)
private def box12077_4_gram50_left : Option (Grid 12) := box12077_4_gram50_leftRows.map Grid.ofRows
private theorem box12077_4_gram50_left_eq : splitChild? row12077Orientation.signs box12077_4_gram14_right 0 0 8 10 (-64837470614227) false = box12077_4_gram50_left := by decide +kernel

private def box12077_4_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram14_right 0 0 8 10 (-64837470614227) true).map Grid.toRows)
private def box12077_4_gram50_right : Option (Grid 12) := box12077_4_gram50_rightRows.map Grid.ofRows
private theorem box12077_4_gram50_right_eq : splitChild? row12077Orientation.signs box12077_4_gram14_right 0 0 8 10 (-64837470614227) true = box12077_4_gram50_right := by decide +kernel

private def box12077_4_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram50_left.bind (run row12077Orientation.signs 11 0x52b8b5a8b2a8a8b682a6a6b8ba86a6b9a9b8a685a285))).map Grid.toRows)
private def box12077_4_gram51_run0 : Option (Grid 12) := box12077_4_gram51_run0Rows.map Grid.ofRows
private theorem box12077_4_gram51_run0_eq : (box12077_4_gram50_left.bind (run row12077Orientation.signs 11 0x52b8b5a8b2a8a8b682a6a6b8ba86a6b9a9b8a685a285)) = box12077_4_gram51_run0 := by decide +kernel

private theorem box12077_4_gram51_run : box12077_4_gram50_left.bind (run row12077Orientation.signs 11 0x52b8b5a8b2a8a8b682a6a6b8ba86a6b9a9b8a685a285) = box12077_4_gram51_run0 :=
  box12077_4_gram51_run0_eq

def box12077_4_gram51 : Tree 12 := .close 11 0x52b8b5a8b2a8a8b682a6a6b8ba86a6b9a9b8a685a285
private theorem box12077_4_gram51_checked : box12077_4_gram51.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram50_left = true :=
  Tree.checkToFrom_close_eq box12077_4_gram51_run (by decide +kernel)

private def box12077_4_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram50_right.bind (run row12077Orientation.signs 12 0x90b6b0a860a8a083a376a6b8a6b9a9b8a0b8b0a8a685a085))).map Grid.toRows)
private def box12077_4_gram52_run0 : Option (Grid 12) := box12077_4_gram52_run0Rows.map Grid.ofRows
private theorem box12077_4_gram52_run0_eq : (box12077_4_gram50_right.bind (run row12077Orientation.signs 12 0x90b6b0a860a8a083a376a6b8a6b9a9b8a0b8b0a8a685a085)) = box12077_4_gram52_run0 := by decide +kernel

private theorem box12077_4_gram52_run : box12077_4_gram50_right.bind (run row12077Orientation.signs 12 0x90b6b0a860a8a083a376a6b8a6b9a9b8a0b8b0a8a685a085) = box12077_4_gram52_run0 :=
  box12077_4_gram52_run0_eq

private def box12077_4_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram52_run0 0 0 10 11 (-64837470614227) false).map Grid.toRows)
private def box12077_4_gram52_left : Option (Grid 12) := box12077_4_gram52_leftRows.map Grid.ofRows
private theorem box12077_4_gram52_left_eq : splitChild? row12077Orientation.signs box12077_4_gram52_run0 0 0 10 11 (-64837470614227) false = box12077_4_gram52_left := by decide +kernel

private def box12077_4_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram52_run0 0 0 10 11 (-64837470614227) true).map Grid.toRows)
private def box12077_4_gram52_right : Option (Grid 12) := box12077_4_gram52_rightRows.map Grid.ofRows
private theorem box12077_4_gram52_right_eq : splitChild? row12077Orientation.signs box12077_4_gram52_run0 0 0 10 11 (-64837470614227) true = box12077_4_gram52_right := by decide +kernel

private def box12077_4_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram52_left.bind (run row12077Orientation.signs 11 0x65b9b5a790b675a860a8548687ba84bab4a9a9b8a6b8))).map Grid.toRows)
private def box12077_4_gram53_run0 : Option (Grid 12) := box12077_4_gram53_run0Rows.map Grid.ofRows
private theorem box12077_4_gram53_run0_eq : (box12077_4_gram52_left.bind (run row12077Orientation.signs 11 0x65b9b5a790b675a860a8548687ba84bab4a9a9b8a6b8)) = box12077_4_gram53_run0 := by decide +kernel

private theorem box12077_4_gram53_run : box12077_4_gram52_left.bind (run row12077Orientation.signs 11 0x65b9b5a790b675a860a8548687ba84bab4a9a9b8a6b8) = box12077_4_gram53_run0 :=
  box12077_4_gram53_run0_eq

private def box12077_4_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram53_run0 0 0 8 10 (-41371205271069) false).map Grid.toRows)
private def box12077_4_gram53_left : Option (Grid 12) := box12077_4_gram53_leftRows.map Grid.ofRows
private theorem box12077_4_gram53_left_eq : splitChild? row12077Orientation.signs box12077_4_gram53_run0 0 0 8 10 (-41371205271069) false = box12077_4_gram53_left := by decide +kernel

private def box12077_4_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram53_run0 0 0 8 10 (-41371205271069) true).map Grid.toRows)
private def box12077_4_gram53_right : Option (Grid 12) := box12077_4_gram53_rightRows.map Grid.ofRows
private theorem box12077_4_gram53_right_eq : splitChild? row12077Orientation.signs box12077_4_gram53_run0 0 0 8 10 (-41371205271069) true = box12077_4_gram53_right := by decide +kernel

private def box12077_4_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram53_left.bind (run row12077Orientation.signs 5 0xb5a8b5a7a8b6ba86a685))).map Grid.toRows)
private def box12077_4_gram54_run0 : Option (Grid 12) := box12077_4_gram54_run0Rows.map Grid.ofRows
private theorem box12077_4_gram54_run0_eq : (box12077_4_gram53_left.bind (run row12077Orientation.signs 5 0xb5a8b5a7a8b6ba86a685)) = box12077_4_gram54_run0 := by decide +kernel

private theorem box12077_4_gram54_run : box12077_4_gram53_left.bind (run row12077Orientation.signs 5 0xb5a8b5a7a8b6ba86a685) = box12077_4_gram54_run0 :=
  box12077_4_gram54_run0_eq

def box12077_4_gram54 : Tree 12 := .close 5 0xb5a8b5a7a8b6ba86a685
private theorem box12077_4_gram54_checked : box12077_4_gram54.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram53_left = true :=
  Tree.checkToFrom_close_eq box12077_4_gram54_run (by decide +kernel)

private def box12077_4_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram53_right.bind (run row12077Orientation.signs 32 0xa0944031431090b88096409590a45062603240313260431095b860a8b5a790b640959054a0835062603240313260431054ba95b865b890b875a860a8b5a790b6b586a376409550626032326087ba54bab4a9a9b8a6b865b8a0b890b875a865a8b0a860a8a685a083))).map Grid.toRows)
private def box12077_4_gram55_run0 : Option (Grid 12) := box12077_4_gram55_run0Rows.map Grid.ofRows
private theorem box12077_4_gram55_run0_eq : (box12077_4_gram53_right.bind (run row12077Orientation.signs 32 0xa0944031431090b88096409590a45062603240313260431095b860a8b5a790b640959054a0835062603240313260431054ba95b865b890b875a860a8b5a790b6b586a376409550626032326087ba54bab4a9a9b8a6b865b8a0b890b875a865a8b0a860a8a685a083)) = box12077_4_gram55_run0 := by decide +kernel

private def box12077_4_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram55_run0.bind (run row12077Orientation.signs 20 0xa0944031431090b88096409590a45062603240313260431095b860a8b5a790b640959054a0835062))).map Grid.toRows)
private def box12077_4_gram55_run32 : Option (Grid 12) := box12077_4_gram55_run32Rows.map Grid.ofRows
private theorem box12077_4_gram55_run32_eq : (box12077_4_gram55_run0.bind (run row12077Orientation.signs 20 0xa0944031431090b88096409590a45062603240313260431095b860a8b5a790b640959054a0835062)) = box12077_4_gram55_run32 := by decide +kernel

private theorem box12077_4_gram55_run : box12077_4_gram53_right.bind (run row12077Orientation.signs 52 0xa0944031431090b88096409590a45062603240313260431095b860a8b5a790b640959054a0835062603240313260431054ba95b865b890b875a860a8b5a790b6b586a376409550626032326087ba54bab4a9a9b8a6b865b8a0b890b875a865a8b0a860a8a685a083) = box12077_4_gram55_run32 :=
  run_from_eq row12077Orientation.signs 32 20 0xa0944031431090b88096409590a45062603240313260431095b860a8b5a790b640959054a0835062603240313260431054ba95b865b890b875a860a8b5a790b6b586a376409550626032326087ba54bab4a9a9b8a6b865b8a0b890b875a865a8b0a860a8a685a083 box12077_4_gram55_run0_eq (box12077_4_gram55_run32_eq)

def box12077_4_gram55 : Tree 12 := .close 52 0xa0944031431090b88096409590a45062603240313260431095b860a8b5a790b640959054a0835062603240313260431054ba95b865b890b875a860a8b5a790b6b586a376409550626032326087ba54bab4a9a9b8a6b865b8a0b890b875a865a8b0a860a8a685a083
private theorem box12077_4_gram55_checked : box12077_4_gram55.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram53_right = true :=
  Tree.checkToFrom_close_eq box12077_4_gram55_run (by decide +kernel)

def box12077_4_gram53 : Tree 12 := .split 11 0x65b9b5a790b675a860a8548687ba84bab4a9a9b8a6b8 8 10 (-41371205271069) box12077_4_gram54 box12077_4_gram55
private theorem box12077_4_gram53_checked : box12077_4_gram53.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram52_left = true :=
  Tree.checkToFrom_split_eq box12077_4_gram53_run box12077_4_gram53_left_eq box12077_4_gram53_right_eq box12077_4_gram54_checked box12077_4_gram55_checked

private def box12077_4_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram52_right.bind (run row12077Orientation.signs 32 0x60b8b09890b680b6b096908690a4a0626032403132606320431060b8b0a880a640a6a986a062a652603240313260a28682a5a6526032326060b8b0a860a8a286a083a25043ba65a8a3765092a6b8a0b890b8b0a8))).map Grid.toRows)
private def box12077_4_gram56_run0 : Option (Grid 12) := box12077_4_gram56_run0Rows.map Grid.ofRows
private theorem box12077_4_gram56_run0_eq : (box12077_4_gram52_right.bind (run row12077Orientation.signs 32 0x60b8b09890b680b6b096908690a4a0626032403132606320431060b8b0a880a640a6a986a062a652603240313260a28682a5a6526032326060b8b0a860a8a286a083a25043ba65a8a3765092a6b8a0b890b8b0a8)) = box12077_4_gram56_run0 := by decide +kernel

private def box12077_4_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_gram56_run0.bind (run row12077Orientation.signs 10 0x60b8b09890b680b6b096908690a4a06260324031))).map Grid.toRows)
private def box12077_4_gram56_run32 : Option (Grid 12) := box12077_4_gram56_run32Rows.map Grid.ofRows
private theorem box12077_4_gram56_run32_eq : (box12077_4_gram56_run0.bind (run row12077Orientation.signs 10 0x60b8b09890b680b6b096908690a4a06260324031)) = box12077_4_gram56_run32 := by decide +kernel

private theorem box12077_4_gram56_run : box12077_4_gram52_right.bind (run row12077Orientation.signs 42 0x60b8b09890b680b6b096908690a4a0626032403132606320431060b8b0a880a640a6a986a062a652603240313260a28682a5a6526032326060b8b0a860a8a286a083a25043ba65a8a3765092a6b8a0b890b8b0a8) = box12077_4_gram56_run32 :=
  run_from_eq row12077Orientation.signs 32 10 0x60b8b09890b680b6b096908690a4a0626032403132606320431060b8b0a880a640a6a986a062a652603240313260a28682a5a6526032326060b8b0a860a8a286a083a25043ba65a8a3765092a6b8a0b890b8b0a8 box12077_4_gram56_run0_eq (box12077_4_gram56_run32_eq)

def box12077_4_gram56 : Tree 12 := .close 42 0x60b8b09890b680b6b096908690a4a0626032403132606320431060b8b0a880a640a6a986a062a652603240313260a28682a5a6526032326060b8b0a860a8a286a083a25043ba65a8a3765092a6b8a0b890b8b0a8
private theorem box12077_4_gram56_checked : box12077_4_gram56.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram52_right = true :=
  Tree.checkToFrom_close_eq box12077_4_gram56_run (by decide +kernel)

def box12077_4_gram52 : Tree 12 := .split 12 0x90b6b0a860a8a083a376a6b8a6b9a9b8a0b8b0a8a685a085 10 11 (-64837470614227) box12077_4_gram53 box12077_4_gram56
private theorem box12077_4_gram52_checked : box12077_4_gram52.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram50_right = true :=
  Tree.checkToFrom_split_eq box12077_4_gram52_run box12077_4_gram52_left_eq box12077_4_gram52_right_eq box12077_4_gram53_checked box12077_4_gram56_checked

def box12077_4_gram50 : Tree 12 := .split 0 0x0 8 10 (-64837470614227) box12077_4_gram51 box12077_4_gram52
theorem box12077_4_gram50_checked : box12077_4_gram50.checkToFrom row12077Orientation.signs (fun _ => false) box12077_4_gram14_right = true :=
  Tree.checkToFrom_split_eq box12077_4_gram50_run box12077_4_gram50_left_eq box12077_4_gram50_right_eq box12077_4_gram51_checked box12077_4_gram52_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
