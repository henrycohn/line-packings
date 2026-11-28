module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box26.Bounds

/-! # Gram checks for row 23860 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_26_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_26_gram166_right.bind (run row23860Orientation.signs 2 0x654054b1))).map Grid.toRows)
private def box23860_26_gram200_run0 : Option (Grid 12) := box23860_26_gram200_run0Rows.map Grid.ofRows
private theorem box23860_26_gram200_run0_eq : (box23860_26_gram166_right.bind (run row23860Orientation.signs 2 0x654054b1)) = box23860_26_gram200_run0 := by decide +kernel

private theorem box23860_26_gram200_run : box23860_26_gram166_right.bind (run row23860Orientation.signs 2 0x654054b1) = box23860_26_gram200_run0 :=
  box23860_26_gram200_run0_eq

private def box23860_26_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram200_run0 0 0 0 5 (167881222911051) false).map Grid.toRows)
private def box23860_26_gram200_left : Option (Grid 12) := box23860_26_gram200_leftRows.map Grid.ofRows
private theorem box23860_26_gram200_left_eq : splitChild? row23860Orientation.signs box23860_26_gram200_run0 0 0 0 5 (167881222911051) false = box23860_26_gram200_left := by decide +kernel

private def box23860_26_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram200_run0 0 0 0 5 (167881222911051) true).map Grid.toRows)
private def box23860_26_gram200_right : Option (Grid 12) := box23860_26_gram200_rightRows.map Grid.ofRows
private theorem box23860_26_gram200_right_eq : splitChild? row23860Orientation.signs box23860_26_gram200_run0 0 0 0 5 (167881222911051) true = box23860_26_gram200_right := by decide +kernel

private def box23860_26_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_26_gram200_left.bind (run row23860Orientation.signs 7 0x521021b6b2536152b35121505310))).map Grid.toRows)
private def box23860_26_gram201_run0 : Option (Grid 12) := box23860_26_gram201_run0Rows.map Grid.ofRows
private theorem box23860_26_gram201_run0_eq : (box23860_26_gram200_left.bind (run row23860Orientation.signs 7 0x521021b6b2536152b35121505310)) = box23860_26_gram201_run0 := by decide +kernel

private theorem box23860_26_gram201_run : box23860_26_gram200_left.bind (run row23860Orientation.signs 7 0x521021b6b2536152b35121505310) = box23860_26_gram201_run0 :=
  box23860_26_gram201_run0_eq

def box23860_26_gram201 : Tree 12 := .close 7 0x521021b6b2536152b35121505310
private theorem box23860_26_gram201_checked : box23860_26_gram201.checkToFrom row23860Orientation.signs (fun _ => false) box23860_26_gram200_left = true :=
  Tree.checkToFrom_close_eq box23860_26_gram201_run (by decide +kernel)

private def box23860_26_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_26_gram200_right.bind (run row23860Orientation.signs 11 0xb253b0623210b2532153213032102153b351b0515310))).map Grid.toRows)
private def box23860_26_gram202_run0 : Option (Grid 12) := box23860_26_gram202_run0Rows.map Grid.ofRows
private theorem box23860_26_gram202_run0_eq : (box23860_26_gram200_right.bind (run row23860Orientation.signs 11 0xb253b0623210b2532153213032102153b351b0515310)) = box23860_26_gram202_run0 := by decide +kernel

private theorem box23860_26_gram202_run : box23860_26_gram200_right.bind (run row23860Orientation.signs 11 0xb253b0623210b2532153213032102153b351b0515310) = box23860_26_gram202_run0 :=
  box23860_26_gram202_run0_eq

private def box23860_26_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram202_run0 0 0 1 11 (179047437052086) false).map Grid.toRows)
private def box23860_26_gram202_left : Option (Grid 12) := box23860_26_gram202_leftRows.map Grid.ofRows
private theorem box23860_26_gram202_left_eq : splitChild? row23860Orientation.signs box23860_26_gram202_run0 0 0 1 11 (179047437052086) false = box23860_26_gram202_left := by decide +kernel

private def box23860_26_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram202_run0 0 0 1 11 (179047437052086) true).map Grid.toRows)
private def box23860_26_gram202_right : Option (Grid 12) := box23860_26_gram202_rightRows.map Grid.ofRows
private theorem box23860_26_gram202_right_eq : splitChild? row23860Orientation.signs box23860_26_gram202_run0 0 0 1 11 (179047437052086) true = box23860_26_gram202_right := by decide +kernel

private def box23860_26_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_26_gram202_left.bind (run row23860Orientation.signs 32 0x62b5b25365b2b261b321532121b0612021b661b5b25365b2b062b2615341b32143214260321042b561b521b5b253215365b26052b26140515341b321321021b661b5b253215365b254b143b132b0b260))).map Grid.toRows)
private def box23860_26_gram203_run0 : Option (Grid 12) := box23860_26_gram203_run0Rows.map Grid.ofRows
private theorem box23860_26_gram203_run0_eq : (box23860_26_gram202_left.bind (run row23860Orientation.signs 32 0x62b5b25365b2b261b321532121b0612021b661b5b25365b2b062b2615341b32143214260321042b561b521b5b253215365b26052b26140515341b321321021b661b5b253215365b254b143b132b0b260)) = box23860_26_gram203_run0 := by decide +kernel

private def box23860_26_gram203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_26_gram203_run0.bind (run row23860Orientation.signs 8 0x62b5b25365b2b261b321532121b06120))).map Grid.toRows)
private def box23860_26_gram203_run32 : Option (Grid 12) := box23860_26_gram203_run32Rows.map Grid.ofRows
private theorem box23860_26_gram203_run32_eq : (box23860_26_gram203_run0.bind (run row23860Orientation.signs 8 0x62b5b25365b2b261b321532121b06120)) = box23860_26_gram203_run32 := by decide +kernel

private theorem box23860_26_gram203_run : box23860_26_gram202_left.bind (run row23860Orientation.signs 40 0x62b5b25365b2b261b321532121b0612021b661b5b25365b2b062b2615341b32143214260321042b561b521b5b253215365b26052b26140515341b321321021b661b5b253215365b254b143b132b0b260) = box23860_26_gram203_run32 :=
  run_from_eq row23860Orientation.signs 32 8 0x62b5b25365b2b261b321532121b0612021b661b5b25365b2b062b2615341b32143214260321042b561b521b5b253215365b26052b26140515341b321321021b661b5b253215365b254b143b132b0b260 box23860_26_gram203_run0_eq (box23860_26_gram203_run32_eq)

def box23860_26_gram203 : Tree 12 := .close 40 0x62b5b25365b2b261b321532121b0612021b661b5b25365b2b062b2615341b32143214260321042b561b521b5b253215365b26052b26140515341b321321021b661b5b253215365b254b143b132b0b260
private theorem box23860_26_gram203_checked : box23860_26_gram203.checkToFrom row23860Orientation.signs (fun _ => false) box23860_26_gram202_left = true :=
  Tree.checkToFrom_close_eq box23860_26_gram203_run (by decide +kernel)

private def box23860_26_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_26_gram202_right.bind (run row23860Orientation.signs 1 0xb031))).map Grid.toRows)
private def box23860_26_gram204_run0 : Option (Grid 12) := box23860_26_gram204_run0Rows.map Grid.ofRows
private theorem box23860_26_gram204_run0_eq : (box23860_26_gram202_right.bind (run row23860Orientation.signs 1 0xb031)) = box23860_26_gram204_run0 := by decide +kernel

private theorem box23860_26_gram204_run : box23860_26_gram202_right.bind (run row23860Orientation.signs 1 0xb031) = box23860_26_gram204_run0 :=
  box23860_26_gram204_run0_eq

def box23860_26_gram204 : Tree 12 := .close 1 0xb031
private theorem box23860_26_gram204_checked : box23860_26_gram204.checkToFrom row23860Orientation.signs (fun _ => false) box23860_26_gram202_right = true :=
  Tree.checkToFrom_close_eq box23860_26_gram204_run (by decide +kernel)

def box23860_26_gram202 : Tree 12 := .split 11 0xb253b0623210b2532153213032102153b351b0515310 1 11 (179047437052086) box23860_26_gram203 box23860_26_gram204
private theorem box23860_26_gram202_checked : box23860_26_gram202.checkToFrom row23860Orientation.signs (fun _ => false) box23860_26_gram200_right = true :=
  Tree.checkToFrom_split_eq box23860_26_gram202_run box23860_26_gram202_left_eq box23860_26_gram202_right_eq box23860_26_gram203_checked box23860_26_gram204_checked

def box23860_26_gram200 : Tree 12 := .split 2 0x654054b1 0 5 (167881222911051) box23860_26_gram201 box23860_26_gram202
theorem box23860_26_gram200_checked : box23860_26_gram200.checkToFrom row23860Orientation.signs (fun _ => false) box23860_26_gram166_right = true :=
  Tree.checkToFrom_split_eq box23860_26_gram200_run box23860_26_gram200_left_eq box23860_26_gram200_right_eq box23860_26_gram201_checked box23860_26_gram202_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
