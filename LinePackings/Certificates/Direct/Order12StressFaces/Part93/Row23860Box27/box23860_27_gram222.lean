module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box27.Bounds

/-! # Gram checks for row 23860 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_27_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram186_right.bind (run row23860Orientation.signs 2 0x654054b1))).map Grid.toRows)
private def box23860_27_gram222_run0 : Option (Grid 12) := box23860_27_gram222_run0Rows.map Grid.ofRows
private theorem box23860_27_gram222_run0_eq : (box23860_27_gram186_right.bind (run row23860Orientation.signs 2 0x654054b1)) = box23860_27_gram222_run0 := by decide +kernel

private theorem box23860_27_gram222_run : box23860_27_gram186_right.bind (run row23860Orientation.signs 2 0x654054b1) = box23860_27_gram222_run0 :=
  box23860_27_gram222_run0_eq

private def box23860_27_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram222_run0 0 0 0 5 (168078407349572) false).map Grid.toRows)
private def box23860_27_gram222_left : Option (Grid 12) := box23860_27_gram222_leftRows.map Grid.ofRows
private theorem box23860_27_gram222_left_eq : splitChild? row23860Orientation.signs box23860_27_gram222_run0 0 0 0 5 (168078407349572) false = box23860_27_gram222_left := by decide +kernel

private def box23860_27_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram222_run0 0 0 0 5 (168078407349572) true).map Grid.toRows)
private def box23860_27_gram222_right : Option (Grid 12) := box23860_27_gram222_rightRows.map Grid.ofRows
private theorem box23860_27_gram222_right_eq : splitChild? row23860Orientation.signs box23860_27_gram222_run0 0 0 0 5 (168078407349572) true = box23860_27_gram222_right := by decide +kernel

private def box23860_27_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram222_left.bind (run row23860Orientation.signs 7 0x521021b6b2536152b35121505310))).map Grid.toRows)
private def box23860_27_gram223_run0 : Option (Grid 12) := box23860_27_gram223_run0Rows.map Grid.ofRows
private theorem box23860_27_gram223_run0_eq : (box23860_27_gram222_left.bind (run row23860Orientation.signs 7 0x521021b6b2536152b35121505310)) = box23860_27_gram223_run0 := by decide +kernel

private theorem box23860_27_gram223_run : box23860_27_gram222_left.bind (run row23860Orientation.signs 7 0x521021b6b2536152b35121505310) = box23860_27_gram223_run0 :=
  box23860_27_gram223_run0_eq

def box23860_27_gram223 : Tree 12 := .close 7 0x521021b6b2536152b35121505310
private theorem box23860_27_gram223_checked : box23860_27_gram223.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram222_left = true :=
  Tree.checkToFrom_close_eq box23860_27_gram223_run (by decide +kernel)

private def box23860_27_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram222_right.bind (run row23860Orientation.signs 8 0xb25321533210213032102153b3515310))).map Grid.toRows)
private def box23860_27_gram224_run0 : Option (Grid 12) := box23860_27_gram224_run0Rows.map Grid.ofRows
private theorem box23860_27_gram224_run0_eq : (box23860_27_gram222_right.bind (run row23860Orientation.signs 8 0xb25321533210213032102153b3515310)) = box23860_27_gram224_run0 := by decide +kernel

private theorem box23860_27_gram224_run : box23860_27_gram222_right.bind (run row23860Orientation.signs 8 0xb25321533210213032102153b3515310) = box23860_27_gram224_run0 :=
  box23860_27_gram224_run0_eq

private def box23860_27_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram224_run0 0 0 1 11 (179443349749321) false).map Grid.toRows)
private def box23860_27_gram224_left : Option (Grid 12) := box23860_27_gram224_leftRows.map Grid.ofRows
private theorem box23860_27_gram224_left_eq : splitChild? row23860Orientation.signs box23860_27_gram224_run0 0 0 1 11 (179443349749321) false = box23860_27_gram224_left := by decide +kernel

private def box23860_27_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_27_gram224_run0 0 0 1 11 (179443349749321) true).map Grid.toRows)
private def box23860_27_gram224_right : Option (Grid 12) := box23860_27_gram224_rightRows.map Grid.ofRows
private theorem box23860_27_gram224_right_eq : splitChild? row23860Orientation.signs box23860_27_gram224_run0 0 0 1 11 (179443349749321) true = box23860_27_gram224_right := by decide +kernel

private def box23860_27_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram224_left.bind (run row23860Orientation.signs 32 0xb152b26161b021b0b1206120b21021b661b5b265b25365b2b0626042b261b06153414231b32143214260321021b661b5b253215365b26042534142314031b32143214260321021b5b25321536052b261b3514351425140515341321021b661b565b254b143b1))).map Grid.toRows)
private def box23860_27_gram225_run0 : Option (Grid 12) := box23860_27_gram225_run0Rows.map Grid.ofRows
private theorem box23860_27_gram225_run0_eq : (box23860_27_gram224_left.bind (run row23860Orientation.signs 32 0xb152b26161b021b0b1206120b21021b661b5b265b25365b2b0626042b261b06153414231b32143214260321021b661b5b253215365b26042534142314031b32143214260321021b5b25321536052b261b3514351425140515341321021b661b565b254b143b1)) = box23860_27_gram225_run0 := by decide +kernel

private def box23860_27_gram225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram225_run0.bind (run row23860Orientation.signs 19 0xb152b26161b021b0b1206120b21021b661b5b265b25365b2b0626042b261b06153414231b321))).map Grid.toRows)
private def box23860_27_gram225_run32 : Option (Grid 12) := box23860_27_gram225_run32Rows.map Grid.ofRows
private theorem box23860_27_gram225_run32_eq : (box23860_27_gram225_run0.bind (run row23860Orientation.signs 19 0xb152b26161b021b0b1206120b21021b661b5b265b25365b2b0626042b261b06153414231b321)) = box23860_27_gram225_run32 := by decide +kernel

private theorem box23860_27_gram225_run : box23860_27_gram224_left.bind (run row23860Orientation.signs 51 0xb152b26161b021b0b1206120b21021b661b5b265b25365b2b0626042b261b06153414231b32143214260321021b661b5b253215365b26042534142314031b32143214260321021b5b25321536052b261b3514351425140515341321021b661b565b254b143b1) = box23860_27_gram225_run32 :=
  run_from_eq row23860Orientation.signs 32 19 0xb152b26161b021b0b1206120b21021b661b5b265b25365b2b0626042b261b06153414231b32143214260321021b661b5b253215365b26042534142314031b32143214260321021b5b25321536052b261b3514351425140515341321021b661b565b254b143b1 box23860_27_gram225_run0_eq (box23860_27_gram225_run32_eq)

def box23860_27_gram225 : Tree 12 := .close 51 0xb152b26161b021b0b1206120b21021b661b5b265b25365b2b0626042b261b06153414231b32143214260321021b661b5b253215365b26042534142314031b32143214260321021b5b25321536052b261b3514351425140515341321021b661b565b254b143b1
private theorem box23860_27_gram225_checked : box23860_27_gram225.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram224_left = true :=
  Tree.checkToFrom_close_eq box23860_27_gram225_run (by decide +kernel)

private def box23860_27_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_27_gram224_right.bind (run row23860Orientation.signs 1 0xb031))).map Grid.toRows)
private def box23860_27_gram226_run0 : Option (Grid 12) := box23860_27_gram226_run0Rows.map Grid.ofRows
private theorem box23860_27_gram226_run0_eq : (box23860_27_gram224_right.bind (run row23860Orientation.signs 1 0xb031)) = box23860_27_gram226_run0 := by decide +kernel

private theorem box23860_27_gram226_run : box23860_27_gram224_right.bind (run row23860Orientation.signs 1 0xb031) = box23860_27_gram226_run0 :=
  box23860_27_gram226_run0_eq

def box23860_27_gram226 : Tree 12 := .close 1 0xb031
private theorem box23860_27_gram226_checked : box23860_27_gram226.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram224_right = true :=
  Tree.checkToFrom_close_eq box23860_27_gram226_run (by decide +kernel)

def box23860_27_gram224 : Tree 12 := .split 8 0xb25321533210213032102153b3515310 1 11 (179443349749321) box23860_27_gram225 box23860_27_gram226
private theorem box23860_27_gram224_checked : box23860_27_gram224.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram222_right = true :=
  Tree.checkToFrom_split_eq box23860_27_gram224_run box23860_27_gram224_left_eq box23860_27_gram224_right_eq box23860_27_gram225_checked box23860_27_gram226_checked

def box23860_27_gram222 : Tree 12 := .split 2 0x654054b1 0 5 (168078407349572) box23860_27_gram223 box23860_27_gram224
theorem box23860_27_gram222_checked : box23860_27_gram222.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram186_right = true :=
  Tree.checkToFrom_split_eq box23860_27_gram222_run box23860_27_gram222_left_eq box23860_27_gram222_right_eq box23860_27_gram223_checked box23860_27_gram224_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
