module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box29.Bounds

/-! # Gram checks for row 23860 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_29_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_29_gram202_right.bind (run row23860Orientation.signs 4 0x65b2b253b251b341))).map Grid.toRows)
private def box23860_29_gram248_run0 : Option (Grid 12) := box23860_29_gram248_run0Rows.map Grid.ofRows
private theorem box23860_29_gram248_run0_eq : (box23860_29_gram202_right.bind (run row23860Orientation.signs 4 0x65b2b253b251b341)) = box23860_29_gram248_run0 := by decide +kernel

private theorem box23860_29_gram248_run : box23860_29_gram202_right.bind (run row23860Orientation.signs 4 0x65b2b253b251b341) = box23860_29_gram248_run0 :=
  box23860_29_gram248_run0_eq

private def box23860_29_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram248_run0 0 0 0 5 (168470370032490) false).map Grid.toRows)
private def box23860_29_gram248_left : Option (Grid 12) := box23860_29_gram248_leftRows.map Grid.ofRows
private theorem box23860_29_gram248_left_eq : splitChild? row23860Orientation.signs box23860_29_gram248_run0 0 0 0 5 (168470370032490) false = box23860_29_gram248_left := by decide +kernel

private def box23860_29_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram248_run0 0 0 0 5 (168470370032490) true).map Grid.toRows)
private def box23860_29_gram248_right : Option (Grid 12) := box23860_29_gram248_rightRows.map Grid.ofRows
private theorem box23860_29_gram248_right_eq : splitChild? row23860Orientation.signs box23860_29_gram248_run0 0 0 0 5 (168470370032490) true = box23860_29_gram248_right := by decide +kernel

private def box23860_29_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_29_gram248_left.bind (run row23860Orientation.signs 7 0x521021b6b2536152b35121505310))).map Grid.toRows)
private def box23860_29_gram249_run0 : Option (Grid 12) := box23860_29_gram249_run0Rows.map Grid.ofRows
private theorem box23860_29_gram249_run0_eq : (box23860_29_gram248_left.bind (run row23860Orientation.signs 7 0x521021b6b2536152b35121505310)) = box23860_29_gram249_run0 := by decide +kernel

private theorem box23860_29_gram249_run : box23860_29_gram248_left.bind (run row23860Orientation.signs 7 0x521021b6b2536152b35121505310) = box23860_29_gram249_run0 :=
  box23860_29_gram249_run0_eq

def box23860_29_gram249 : Tree 12 := .close 7 0x521021b6b2536152b35121505310
private theorem box23860_29_gram249_checked : box23860_29_gram249.checkToFrom row23860Orientation.signs (fun _ => false) box23860_29_gram248_left = true :=
  Tree.checkToFrom_close_eq box23860_29_gram249_run (by decide +kernel)

private def box23860_29_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_29_gram248_right.bind (run row23860Orientation.signs 4 0xb2532153b3515310))).map Grid.toRows)
private def box23860_29_gram250_run0 : Option (Grid 12) := box23860_29_gram250_run0Rows.map Grid.ofRows
private theorem box23860_29_gram250_run0_eq : (box23860_29_gram248_right.bind (run row23860Orientation.signs 4 0xb2532153b3515310)) = box23860_29_gram250_run0 := by decide +kernel

private theorem box23860_29_gram250_run : box23860_29_gram248_right.bind (run row23860Orientation.signs 4 0xb2532153b3515310) = box23860_29_gram250_run0 :=
  box23860_29_gram250_run0_eq

private def box23860_29_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram250_run0 0 0 1 11 (179093789021578) false).map Grid.toRows)
private def box23860_29_gram250_left : Option (Grid 12) := box23860_29_gram250_leftRows.map Grid.ofRows
private theorem box23860_29_gram250_left_eq : splitChild? row23860Orientation.signs box23860_29_gram250_run0 0 0 1 11 (179093789021578) false = box23860_29_gram250_left := by decide +kernel

private def box23860_29_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_29_gram250_run0 0 0 1 11 (179093789021578) true).map Grid.toRows)
private def box23860_29_gram250_right : Option (Grid 12) := box23860_29_gram250_rightRows.map Grid.ofRows
private theorem box23860_29_gram250_right_eq : splitChild? row23860Orientation.signs box23860_29_gram250_run0 0 0 1 11 (179093789021578) true = box23860_29_gram250_right := by decide +kernel

private def box23860_29_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_29_gram250_left.bind (run row23860Orientation.signs 32 0xb26121b0b1206120b21021b661b5b25365b2b062b261b321532121b0321021b661b5b253215365b2b062b261b0615341b32143214260321061b521b5b253215365b2b2614031b321321042b561b521b5b253215365b26052b261b35143515341321021b661b5b253215365b254b143b13210))).map Grid.toRows)
private def box23860_29_gram251_run0 : Option (Grid 12) := box23860_29_gram251_run0Rows.map Grid.ofRows
private theorem box23860_29_gram251_run0_eq : (box23860_29_gram250_left.bind (run row23860Orientation.signs 32 0xb26121b0b1206120b21021b661b5b25365b2b062b261b321532121b0321021b661b5b253215365b2b062b261b0615341b32143214260321061b521b5b253215365b2b2614031b321321042b561b521b5b253215365b26052b261b35143515341321021b661b5b253215365b254b143b13210)) = box23860_29_gram251_run0 := by decide +kernel

private def box23860_29_gram251_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_29_gram251_run0.bind (run row23860Orientation.signs 25 0xb26121b0b1206120b21021b661b5b25365b2b062b261b321532121b0321021b661b5b253215365b2b062b261b0615341b321))).map Grid.toRows)
private def box23860_29_gram251_run32 : Option (Grid 12) := box23860_29_gram251_run32Rows.map Grid.ofRows
private theorem box23860_29_gram251_run32_eq : (box23860_29_gram251_run0.bind (run row23860Orientation.signs 25 0xb26121b0b1206120b21021b661b5b25365b2b062b261b321532121b0321021b661b5b253215365b2b062b261b0615341b321)) = box23860_29_gram251_run32 := by decide +kernel

private theorem box23860_29_gram251_run : box23860_29_gram250_left.bind (run row23860Orientation.signs 57 0xb26121b0b1206120b21021b661b5b25365b2b062b261b321532121b0321021b661b5b253215365b2b062b261b0615341b32143214260321061b521b5b253215365b2b2614031b321321042b561b521b5b253215365b26052b261b35143515341321021b661b5b253215365b254b143b13210) = box23860_29_gram251_run32 :=
  run_from_eq row23860Orientation.signs 32 25 0xb26121b0b1206120b21021b661b5b25365b2b062b261b321532121b0321021b661b5b253215365b2b062b261b0615341b32143214260321061b521b5b253215365b2b2614031b321321042b561b521b5b253215365b26052b261b35143515341321021b661b5b253215365b254b143b13210 box23860_29_gram251_run0_eq (box23860_29_gram251_run32_eq)

def box23860_29_gram251 : Tree 12 := .close 57 0xb26121b0b1206120b21021b661b5b25365b2b062b261b321532121b0321021b661b5b253215365b2b062b261b0615341b32143214260321061b521b5b253215365b2b2614031b321321042b561b521b5b253215365b26052b261b35143515341321021b661b5b253215365b254b143b13210
private theorem box23860_29_gram251_checked : box23860_29_gram251.checkToFrom row23860Orientation.signs (fun _ => false) box23860_29_gram250_left = true :=
  Tree.checkToFrom_close_eq box23860_29_gram251_run (by decide +kernel)

private def box23860_29_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_29_gram250_right.bind (run row23860Orientation.signs 1 0xb031))).map Grid.toRows)
private def box23860_29_gram252_run0 : Option (Grid 12) := box23860_29_gram252_run0Rows.map Grid.ofRows
private theorem box23860_29_gram252_run0_eq : (box23860_29_gram250_right.bind (run row23860Orientation.signs 1 0xb031)) = box23860_29_gram252_run0 := by decide +kernel

private theorem box23860_29_gram252_run : box23860_29_gram250_right.bind (run row23860Orientation.signs 1 0xb031) = box23860_29_gram252_run0 :=
  box23860_29_gram252_run0_eq

def box23860_29_gram252 : Tree 12 := .close 1 0xb031
private theorem box23860_29_gram252_checked : box23860_29_gram252.checkToFrom row23860Orientation.signs (fun _ => false) box23860_29_gram250_right = true :=
  Tree.checkToFrom_close_eq box23860_29_gram252_run (by decide +kernel)

def box23860_29_gram250 : Tree 12 := .split 4 0xb2532153b3515310 1 11 (179093789021578) box23860_29_gram251 box23860_29_gram252
private theorem box23860_29_gram250_checked : box23860_29_gram250.checkToFrom row23860Orientation.signs (fun _ => false) box23860_29_gram248_right = true :=
  Tree.checkToFrom_split_eq box23860_29_gram250_run box23860_29_gram250_left_eq box23860_29_gram250_right_eq box23860_29_gram251_checked box23860_29_gram252_checked

def box23860_29_gram248 : Tree 12 := .split 4 0x65b2b253b251b341 0 5 (168470370032490) box23860_29_gram249 box23860_29_gram250
theorem box23860_29_gram248_checked : box23860_29_gram248.checkToFrom row23860Orientation.signs (fun _ => false) box23860_29_gram202_right = true :=
  Tree.checkToFrom_split_eq box23860_29_gram248_run box23860_29_gram248_left_eq box23860_29_gram248_right_eq box23860_29_gram249_checked box23860_29_gram250_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
