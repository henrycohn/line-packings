module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

/-! # Gram checks for row 17503 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_9_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram377_left.bind (run row17503Orientation.signs 4 0xa387a87187a18731))).map Grid.toRows)
private def box17503_9_gram378_run0 : Option (Grid 11) := box17503_9_gram378_run0Rows.map Grid.ofRows
private theorem box17503_9_gram378_run0_eq : (box17503_9_gram377_left.bind (run row17503Orientation.signs 4 0xa387a87187a18731)) = box17503_9_gram378_run0 := by decide +kernel

private theorem box17503_9_gram378_run : box17503_9_gram377_left.bind (run row17503Orientation.signs 4 0xa387a87187a18731) = box17503_9_gram378_run0 :=
  box17503_9_gram378_run0_eq

private def box17503_9_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram378_run0 0 0 1 10 (47626367285479) false).map Grid.toRows)
private def box17503_9_gram378_left : Option (Grid 11) := box17503_9_gram378_leftRows.map Grid.ofRows
private theorem box17503_9_gram378_left_eq : splitChild? row17503Orientation.signs box17503_9_gram378_run0 0 0 1 10 (47626367285479) false = box17503_9_gram378_left := by decide +kernel

private def box17503_9_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram378_run0 0 0 1 10 (47626367285479) true).map Grid.toRows)
private def box17503_9_gram378_right : Option (Grid 11) := box17503_9_gram378_rightRows.map Grid.ofRows
private theorem box17503_9_gram378_right_eq : splitChild? row17503Orientation.signs box17503_9_gram378_run0 0 0 1 10 (47626367285479) true = box17503_9_gram378_right := by decide +kernel

private def box17503_9_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram378_left.bind (run row17503Orientation.signs 4 0xa87387a1a871a371))).map Grid.toRows)
private def box17503_9_gram379_run0 : Option (Grid 11) := box17503_9_gram379_run0Rows.map Grid.ofRows
private theorem box17503_9_gram379_run0_eq : (box17503_9_gram378_left.bind (run row17503Orientation.signs 4 0xa87387a1a871a371)) = box17503_9_gram379_run0 := by decide +kernel

private theorem box17503_9_gram379_run : box17503_9_gram378_left.bind (run row17503Orientation.signs 4 0xa87387a1a871a371) = box17503_9_gram379_run0 :=
  box17503_9_gram379_run0_eq

def box17503_9_gram379 : Tree 11 := .close 4 0xa87387a1a871a371
private theorem box17503_9_gram379_checked : box17503_9_gram379.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram378_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram379_run (by decide +kernel)

private theorem box17503_9_gram380_run : box17503_9_gram378_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram378_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram378_right

private def box17503_9_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram378_right 0 0 1 8 (52178918559892) false).map Grid.toRows)
private def box17503_9_gram380_left : Option (Grid 11) := box17503_9_gram380_leftRows.map Grid.ofRows
private theorem box17503_9_gram380_left_eq : splitChild? row17503Orientation.signs box17503_9_gram378_right 0 0 1 8 (52178918559892) false = box17503_9_gram380_left := by decide +kernel

private def box17503_9_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram378_right 0 0 1 8 (52178918559892) true).map Grid.toRows)
private def box17503_9_gram380_right : Option (Grid 11) := box17503_9_gram380_rightRows.map Grid.ofRows
private theorem box17503_9_gram380_right_eq : splitChild? row17503Orientation.signs box17503_9_gram378_right 0 0 1 8 (52178918559892) true = box17503_9_gram380_right := by decide +kernel

private def box17503_9_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram380_left.bind (run row17503Orientation.signs 8 0x713272a132a1a281a871a271a251a1802150512050a851a7a3875187728587a3518387a182a1a081a871a0418041403175a853a8a38787a387a184a14381a871))).map Grid.toRows)
private def box17503_9_gram381_run0 : Option (Grid 11) := box17503_9_gram381_run0Rows.map Grid.ofRows
private theorem box17503_9_gram381_run0_eq : (box17503_9_gram380_left.bind (run row17503Orientation.signs 8 0x713272a132a1a281a871a271a251a1802150512050a851a7a3875187728587a3518387a182a1a081a871a0418041403175a853a8a38787a387a184a14381a871)) = box17503_9_gram381_run0 := by decide +kernel

private def box17503_9_gram381_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram381_run0.bind (run row17503Orientation.signs 8 0x713272a132a1a281a871a271a251a1802150512050a851a7a3875187728587a3518387a182a1a081a871a04180414031))).map Grid.toRows)
private def box17503_9_gram381_run8 : Option (Grid 11) := box17503_9_gram381_run8Rows.map Grid.ofRows
private theorem box17503_9_gram381_run8_eq : (box17503_9_gram381_run0.bind (run row17503Orientation.signs 8 0x713272a132a1a281a871a271a251a1802150512050a851a7a3875187728587a3518387a182a1a081a871a04180414031)) = box17503_9_gram381_run8 := by decide +kernel

private def box17503_9_gram381_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram381_run8.bind (run row17503Orientation.signs 8 0x713272a132a1a281a871a271a251a1802150512050a851a7a3875187728587a3))).map Grid.toRows)
private def box17503_9_gram381_run16 : Option (Grid 11) := box17503_9_gram381_run16Rows.map Grid.ofRows
private theorem box17503_9_gram381_run16_eq : (box17503_9_gram381_run8.bind (run row17503Orientation.signs 8 0x713272a132a1a281a871a271a251a1802150512050a851a7a3875187728587a3)) = box17503_9_gram381_run16 := by decide +kernel

private def box17503_9_gram381_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram381_run16.bind (run row17503Orientation.signs 8 0x713272a132a1a281a871a271a251a180))).map Grid.toRows)
private def box17503_9_gram381_run24 : Option (Grid 11) := box17503_9_gram381_run24Rows.map Grid.ofRows
private theorem box17503_9_gram381_run24_eq : (box17503_9_gram381_run16.bind (run row17503Orientation.signs 8 0x713272a132a1a281a871a271a251a180)) = box17503_9_gram381_run24 := by decide +kernel

private theorem box17503_9_gram381_run : box17503_9_gram380_left.bind (run row17503Orientation.signs 32 0x713272a132a1a281a871a271a251a1802150512050a851a7a3875187728587a3518387a182a1a081a871a0418041403175a853a8a38787a387a184a14381a871) = box17503_9_gram381_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x713272a132a1a281a871a271a251a1802150512050a851a7a3875187728587a3518387a182a1a081a871a0418041403175a853a8a38787a387a184a14381a871 box17503_9_gram381_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x713272a132a1a281a871a271a251a1802150512050a851a7a3875187728587a3518387a182a1a081a871a04180414031 box17503_9_gram381_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x713272a132a1a281a871a271a251a1802150512050a851a7a3875187728587a3 box17503_9_gram381_run16_eq (box17503_9_gram381_run24_eq)))

def box17503_9_gram381 : Tree 11 := .close 32 0x713272a132a1a281a871a271a251a1802150512050a851a7a3875187728587a3518387a182a1a081a871a0418041403175a853a8a38787a387a184a14381a871
private theorem box17503_9_gram381_checked : box17503_9_gram381.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram380_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram381_run (by decide +kernel)

private def box17503_9_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram380_right.bind (run row17503Orientation.signs 4 0x81a7a87387a1a381))).map Grid.toRows)
private def box17503_9_gram382_run0 : Option (Grid 11) := box17503_9_gram382_run0Rows.map Grid.ofRows
private theorem box17503_9_gram382_run0_eq : (box17503_9_gram380_right.bind (run row17503Orientation.signs 4 0x81a7a87387a1a381)) = box17503_9_gram382_run0 := by decide +kernel

private theorem box17503_9_gram382_run : box17503_9_gram380_right.bind (run row17503Orientation.signs 4 0x81a7a87387a1a381) = box17503_9_gram382_run0 :=
  box17503_9_gram382_run0_eq

def box17503_9_gram382 : Tree 11 := .close 4 0x81a7a87387a1a381
private theorem box17503_9_gram382_checked : box17503_9_gram382.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram380_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram382_run (by decide +kernel)

def box17503_9_gram380 : Tree 11 := .split 0 0x0 1 8 (52178918559892) box17503_9_gram381 box17503_9_gram382
private theorem box17503_9_gram380_checked : box17503_9_gram380.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram378_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram380_run box17503_9_gram380_left_eq box17503_9_gram380_right_eq box17503_9_gram381_checked box17503_9_gram382_checked

def box17503_9_gram378 : Tree 11 := .split 4 0xa387a87187a18731 1 10 (47626367285479) box17503_9_gram379 box17503_9_gram380
theorem box17503_9_gram378_checked : box17503_9_gram378.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram377_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram378_run box17503_9_gram378_left_eq box17503_9_gram378_right_eq box17503_9_gram379_checked box17503_9_gram380_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
