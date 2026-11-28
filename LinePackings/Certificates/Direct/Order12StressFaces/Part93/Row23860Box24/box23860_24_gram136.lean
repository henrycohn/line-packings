module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box24.Bounds

/-! # Gram checks for row 23860 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_24_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram108_right.bind (run row23860Orientation.signs 2 0x65b2b251))).map Grid.toRows)
private def box23860_24_gram136_run0 : Option (Grid 12) := box23860_24_gram136_run0Rows.map Grid.ofRows
private theorem box23860_24_gram136_run0_eq : (box23860_24_gram108_right.bind (run row23860Orientation.signs 2 0x65b2b251)) = box23860_24_gram136_run0 := by decide +kernel

private theorem box23860_24_gram136_run : box23860_24_gram108_right.bind (run row23860Orientation.signs 2 0x65b2b251) = box23860_24_gram136_run0 :=
  box23860_24_gram136_run0_eq

private def box23860_24_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram136_run0 0 0 0 5 (167484499685101) false).map Grid.toRows)
private def box23860_24_gram136_left : Option (Grid 12) := box23860_24_gram136_leftRows.map Grid.ofRows
private theorem box23860_24_gram136_left_eq : splitChild? row23860Orientation.signs box23860_24_gram136_run0 0 0 0 5 (167484499685101) false = box23860_24_gram136_left := by decide +kernel

private def box23860_24_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram136_run0 0 0 0 5 (167484499685101) true).map Grid.toRows)
private def box23860_24_gram136_right : Option (Grid 12) := box23860_24_gram136_rightRows.map Grid.ofRows
private theorem box23860_24_gram136_right_eq : splitChild? row23860Orientation.signs box23860_24_gram136_run0 0 0 0 5 (167484499685101) true = box23860_24_gram136_right := by decide +kernel

private def box23860_24_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram136_left.bind (run row23860Orientation.signs 7 0x521021b6b2536152b35121505310))).map Grid.toRows)
private def box23860_24_gram137_run0 : Option (Grid 12) := box23860_24_gram137_run0Rows.map Grid.ofRows
private theorem box23860_24_gram137_run0_eq : (box23860_24_gram136_left.bind (run row23860Orientation.signs 7 0x521021b6b2536152b35121505310)) = box23860_24_gram137_run0 := by decide +kernel

private theorem box23860_24_gram137_run : box23860_24_gram136_left.bind (run row23860Orientation.signs 7 0x521021b6b2536152b35121505310) = box23860_24_gram137_run0 :=
  box23860_24_gram137_run0_eq

def box23860_24_gram137 : Tree 12 := .close 7 0x521021b6b2536152b35121505310
private theorem box23860_24_gram137_checked : box23860_24_gram137.checkToFrom row23860Orientation.signs (fun _ => false) box23860_24_gram136_left = true :=
  Tree.checkToFrom_close_eq box23860_24_gram137_run (by decide +kernel)

private def box23860_24_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram136_right.bind (run row23860Orientation.signs 3 0xb253b3515310))).map Grid.toRows)
private def box23860_24_gram138_run0 : Option (Grid 12) := box23860_24_gram138_run0Rows.map Grid.ofRows
private theorem box23860_24_gram138_run0_eq : (box23860_24_gram136_right.bind (run row23860Orientation.signs 3 0xb253b3515310)) = box23860_24_gram138_run0 := by decide +kernel

private theorem box23860_24_gram138_run : box23860_24_gram136_right.bind (run row23860Orientation.signs 3 0xb253b3515310) = box23860_24_gram138_run0 :=
  box23860_24_gram138_run0_eq

private def box23860_24_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram138_run0 0 0 0 5 (187945165830137) false).map Grid.toRows)
private def box23860_24_gram138_left : Option (Grid 12) := box23860_24_gram138_leftRows.map Grid.ofRows
private theorem box23860_24_gram138_left_eq : splitChild? row23860Orientation.signs box23860_24_gram138_run0 0 0 0 5 (187945165830137) false = box23860_24_gram138_left := by decide +kernel

private def box23860_24_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram138_run0 0 0 0 5 (187945165830137) true).map Grid.toRows)
private def box23860_24_gram138_right : Option (Grid 12) := box23860_24_gram138_rightRows.map Grid.ofRows
private theorem box23860_24_gram138_right_eq : splitChild? row23860Orientation.signs box23860_24_gram138_run0 0 0 0 5 (187945165830137) true = box23860_24_gram138_right := by decide +kernel

private def box23860_24_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram138_left.bind (run row23860Orientation.signs 5 0x62b5b25365b2b3515310))).map Grid.toRows)
private def box23860_24_gram139_run0 : Option (Grid 12) := box23860_24_gram139_run0Rows.map Grid.ofRows
private theorem box23860_24_gram139_run0_eq : (box23860_24_gram138_left.bind (run row23860Orientation.signs 5 0x62b5b25365b2b3515310)) = box23860_24_gram139_run0 := by decide +kernel

private theorem box23860_24_gram139_run : box23860_24_gram138_left.bind (run row23860Orientation.signs 5 0x62b5b25365b2b3515310) = box23860_24_gram139_run0 :=
  box23860_24_gram139_run0_eq

def box23860_24_gram139 : Tree 12 := .close 5 0x62b5b25365b2b3515310
private theorem box23860_24_gram139_checked : box23860_24_gram139.checkToFrom row23860Orientation.signs (fun _ => false) box23860_24_gram138_left = true :=
  Tree.checkToFrom_close_eq box23860_24_gram139_run (by decide +kernel)

private def box23860_24_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram138_right.bind (run row23860Orientation.signs 9 0x10b3b362635232b663b5b25365b2b3515310))).map Grid.toRows)
private def box23860_24_gram140_run0 : Option (Grid 12) := box23860_24_gram140_run0Rows.map Grid.ofRows
private theorem box23860_24_gram140_run0_eq : (box23860_24_gram138_right.bind (run row23860Orientation.signs 9 0x10b3b362635232b663b5b25365b2b3515310)) = box23860_24_gram140_run0 := by decide +kernel

private theorem box23860_24_gram140_run : box23860_24_gram138_right.bind (run row23860Orientation.signs 9 0x10b3b362635232b663b5b25365b2b3515310) = box23860_24_gram140_run0 :=
  box23860_24_gram140_run0_eq

def box23860_24_gram140 : Tree 12 := .close 9 0x10b3b362635232b663b5b25365b2b3515310
private theorem box23860_24_gram140_checked : box23860_24_gram140.checkToFrom row23860Orientation.signs (fun _ => false) box23860_24_gram138_right = true :=
  Tree.checkToFrom_close_eq box23860_24_gram140_run (by decide +kernel)

def box23860_24_gram138 : Tree 12 := .split 3 0xb253b3515310 0 5 (187945165830137) box23860_24_gram139 box23860_24_gram140
private theorem box23860_24_gram138_checked : box23860_24_gram138.checkToFrom row23860Orientation.signs (fun _ => false) box23860_24_gram136_right = true :=
  Tree.checkToFrom_split_eq box23860_24_gram138_run box23860_24_gram138_left_eq box23860_24_gram138_right_eq box23860_24_gram139_checked box23860_24_gram140_checked

def box23860_24_gram136 : Tree 12 := .split 2 0x65b2b251 0 5 (167484499685101) box23860_24_gram137 box23860_24_gram138
theorem box23860_24_gram136_checked : box23860_24_gram136.checkToFrom row23860Orientation.signs (fun _ => false) box23860_24_gram108_right = true :=
  Tree.checkToFrom_split_eq box23860_24_gram136_run box23860_24_gram136_left_eq box23860_24_gram136_right_eq box23860_24_gram137_checked box23860_24_gram138_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
