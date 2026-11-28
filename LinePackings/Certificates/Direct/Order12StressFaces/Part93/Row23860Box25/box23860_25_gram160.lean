module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box25.Bounds

/-! # Gram checks for row 23860 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_25_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_25_gram130_right.bind (run row23860Orientation.signs 2 0x65b2b251))).map Grid.toRows)
private def box23860_25_gram160_run0 : Option (Grid 12) := box23860_25_gram160_run0Rows.map Grid.ofRows
private theorem box23860_25_gram160_run0_eq : (box23860_25_gram130_right.bind (run row23860Orientation.signs 2 0x65b2b251)) = box23860_25_gram160_run0 := by decide +kernel

private theorem box23860_25_gram160_run : box23860_25_gram130_right.bind (run row23860Orientation.signs 2 0x65b2b251) = box23860_25_gram160_run0 :=
  box23860_25_gram160_run0_eq

private def box23860_25_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_25_gram160_run0 0 0 0 5 (167683250327925) false).map Grid.toRows)
private def box23860_25_gram160_left : Option (Grid 12) := box23860_25_gram160_leftRows.map Grid.ofRows
private theorem box23860_25_gram160_left_eq : splitChild? row23860Orientation.signs box23860_25_gram160_run0 0 0 0 5 (167683250327925) false = box23860_25_gram160_left := by decide +kernel

private def box23860_25_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_25_gram160_run0 0 0 0 5 (167683250327925) true).map Grid.toRows)
private def box23860_25_gram160_right : Option (Grid 12) := box23860_25_gram160_rightRows.map Grid.ofRows
private theorem box23860_25_gram160_right_eq : splitChild? row23860Orientation.signs box23860_25_gram160_run0 0 0 0 5 (167683250327925) true = box23860_25_gram160_right := by decide +kernel

private def box23860_25_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_25_gram160_left.bind (run row23860Orientation.signs 7 0x521021b6b2536152b35121505310))).map Grid.toRows)
private def box23860_25_gram161_run0 : Option (Grid 12) := box23860_25_gram161_run0Rows.map Grid.ofRows
private theorem box23860_25_gram161_run0_eq : (box23860_25_gram160_left.bind (run row23860Orientation.signs 7 0x521021b6b2536152b35121505310)) = box23860_25_gram161_run0 := by decide +kernel

private theorem box23860_25_gram161_run : box23860_25_gram160_left.bind (run row23860Orientation.signs 7 0x521021b6b2536152b35121505310) = box23860_25_gram161_run0 :=
  box23860_25_gram161_run0_eq

def box23860_25_gram161 : Tree 12 := .close 7 0x521021b6b2536152b35121505310
private theorem box23860_25_gram161_checked : box23860_25_gram161.checkToFrom row23860Orientation.signs (fun _ => false) box23860_25_gram160_left = true :=
  Tree.checkToFrom_close_eq box23860_25_gram161_run (by decide +kernel)

private def box23860_25_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_25_gram160_right.bind (run row23860Orientation.signs 5 0xb062b253b351b0515310))).map Grid.toRows)
private def box23860_25_gram162_run0 : Option (Grid 12) := box23860_25_gram162_run0Rows.map Grid.ofRows
private theorem box23860_25_gram162_run0_eq : (box23860_25_gram160_right.bind (run row23860Orientation.signs 5 0xb062b253b351b0515310)) = box23860_25_gram162_run0 := by decide +kernel

private theorem box23860_25_gram162_run : box23860_25_gram160_right.bind (run row23860Orientation.signs 5 0xb062b253b351b0515310) = box23860_25_gram162_run0 :=
  box23860_25_gram162_run0_eq

private def box23860_25_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_25_gram162_run0 0 0 0 5 (188136900128282) false).map Grid.toRows)
private def box23860_25_gram162_left : Option (Grid 12) := box23860_25_gram162_leftRows.map Grid.ofRows
private theorem box23860_25_gram162_left_eq : splitChild? row23860Orientation.signs box23860_25_gram162_run0 0 0 0 5 (188136900128282) false = box23860_25_gram162_left := by decide +kernel

private def box23860_25_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_25_gram162_run0 0 0 0 5 (188136900128282) true).map Grid.toRows)
private def box23860_25_gram162_right : Option (Grid 12) := box23860_25_gram162_rightRows.map Grid.ofRows
private theorem box23860_25_gram162_right_eq : splitChild? row23860Orientation.signs box23860_25_gram162_run0 0 0 0 5 (188136900128282) true = box23860_25_gram162_right := by decide +kernel

private def box23860_25_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_25_gram162_left.bind (run row23860Orientation.signs 6 0x62b5b25365b2b35132b05310))).map Grid.toRows)
private def box23860_25_gram163_run0 : Option (Grid 12) := box23860_25_gram163_run0Rows.map Grid.ofRows
private theorem box23860_25_gram163_run0_eq : (box23860_25_gram162_left.bind (run row23860Orientation.signs 6 0x62b5b25365b2b35132b05310)) = box23860_25_gram163_run0 := by decide +kernel

private theorem box23860_25_gram163_run : box23860_25_gram162_left.bind (run row23860Orientation.signs 6 0x62b5b25365b2b35132b05310) = box23860_25_gram163_run0 :=
  box23860_25_gram163_run0_eq

def box23860_25_gram163 : Tree 12 := .close 6 0x62b5b25365b2b35132b05310
private theorem box23860_25_gram163_checked : box23860_25_gram163.checkToFrom row23860Orientation.signs (fun _ => false) box23860_25_gram162_left = true :=
  Tree.checkToFrom_close_eq box23860_25_gram163_run (by decide +kernel)

private def box23860_25_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_25_gram162_right.bind (run row23860Orientation.signs 9 0x10b3b362635232b663b5b25365b2b3515310))).map Grid.toRows)
private def box23860_25_gram164_run0 : Option (Grid 12) := box23860_25_gram164_run0Rows.map Grid.ofRows
private theorem box23860_25_gram164_run0_eq : (box23860_25_gram162_right.bind (run row23860Orientation.signs 9 0x10b3b362635232b663b5b25365b2b3515310)) = box23860_25_gram164_run0 := by decide +kernel

private theorem box23860_25_gram164_run : box23860_25_gram162_right.bind (run row23860Orientation.signs 9 0x10b3b362635232b663b5b25365b2b3515310) = box23860_25_gram164_run0 :=
  box23860_25_gram164_run0_eq

def box23860_25_gram164 : Tree 12 := .close 9 0x10b3b362635232b663b5b25365b2b3515310
private theorem box23860_25_gram164_checked : box23860_25_gram164.checkToFrom row23860Orientation.signs (fun _ => false) box23860_25_gram162_right = true :=
  Tree.checkToFrom_close_eq box23860_25_gram164_run (by decide +kernel)

def box23860_25_gram162 : Tree 12 := .split 5 0xb062b253b351b0515310 0 5 (188136900128282) box23860_25_gram163 box23860_25_gram164
private theorem box23860_25_gram162_checked : box23860_25_gram162.checkToFrom row23860Orientation.signs (fun _ => false) box23860_25_gram160_right = true :=
  Tree.checkToFrom_split_eq box23860_25_gram162_run box23860_25_gram162_left_eq box23860_25_gram162_right_eq box23860_25_gram163_checked box23860_25_gram164_checked

def box23860_25_gram160 : Tree 12 := .split 2 0x65b2b251 0 5 (167683250327925) box23860_25_gram161 box23860_25_gram162
theorem box23860_25_gram160_checked : box23860_25_gram160.checkToFrom row23860Orientation.signs (fun _ => false) box23860_25_gram130_right = true :=
  Tree.checkToFrom_split_eq box23860_25_gram160_run box23860_25_gram160_left_eq box23860_25_gram160_right_eq box23860_25_gram161_checked box23860_25_gram162_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
