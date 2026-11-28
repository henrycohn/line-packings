module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box13.Bounds

/-! # Gram checks for row 29512 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29512_13_gram49_run : box29512_13_gram48_left.bind (run row29512Orientation.signs 0 0x0) = box29512_13_gram48_left :=
  run_from_zero row29512Orientation.signs 0 box29512_13_gram48_left

private def box29512_13_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram48_left 0 0 4 8 (-73001715535640) false).map Grid.toRows)
private def box29512_13_gram49_left : Option (Grid 12) := box29512_13_gram49_leftRows.map Grid.ofRows
private theorem box29512_13_gram49_left_eq : splitChild? row29512Orientation.signs box29512_13_gram48_left 0 0 4 8 (-73001715535640) false = box29512_13_gram49_left := by decide +kernel

private def box29512_13_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram48_left 0 0 4 8 (-73001715535640) true).map Grid.toRows)
private def box29512_13_gram49_right : Option (Grid 12) := box29512_13_gram49_rightRows.map Grid.ofRows
private theorem box29512_13_gram49_right_eq : splitChild? row29512Orientation.signs box29512_13_gram48_left 0 0 4 8 (-73001715535640) true = box29512_13_gram49_right := by decide +kernel

private def box29512_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram49_left.bind (run row29512Orientation.signs 2 0x81a48340))).map Grid.toRows)
private def box29512_13_gram50_run0 : Option (Grid 12) := box29512_13_gram50_run0Rows.map Grid.ofRows
private theorem box29512_13_gram50_run0_eq : (box29512_13_gram49_left.bind (run row29512Orientation.signs 2 0x81a48340)) = box29512_13_gram50_run0 := by decide +kernel

private theorem box29512_13_gram50_run : box29512_13_gram49_left.bind (run row29512Orientation.signs 2 0x81a48340) = box29512_13_gram50_run0 :=
  box29512_13_gram50_run0_eq

private def box29512_13_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram50_run0 0 0 0 8 (76002818065444) false).map Grid.toRows)
private def box29512_13_gram50_left : Option (Grid 12) := box29512_13_gram50_leftRows.map Grid.ofRows
private theorem box29512_13_gram50_left_eq : splitChild? row29512Orientation.signs box29512_13_gram50_run0 0 0 0 8 (76002818065444) false = box29512_13_gram50_left := by decide +kernel

private def box29512_13_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram50_run0 0 0 0 8 (76002818065444) true).map Grid.toRows)
private def box29512_13_gram50_right : Option (Grid 12) := box29512_13_gram50_rightRows.map Grid.ofRows
private theorem box29512_13_gram50_right_eq : splitChild? row29512Orientation.signs box29512_13_gram50_run0 0 0 0 8 (76002818065444) true = box29512_13_gram50_right := by decide +kernel

private def box29512_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram50_left.bind (run row29512Orientation.signs 7 0x8371834184708740814081308720))).map Grid.toRows)
private def box29512_13_gram51_run0 : Option (Grid 12) := box29512_13_gram51_run0Rows.map Grid.ofRows
private theorem box29512_13_gram51_run0_eq : (box29512_13_gram50_left.bind (run row29512Orientation.signs 7 0x8371834184708740814081308720)) = box29512_13_gram51_run0 := by decide +kernel

private theorem box29512_13_gram51_run : box29512_13_gram50_left.bind (run row29512Orientation.signs 7 0x8371834184708740814081308720) = box29512_13_gram51_run0 :=
  box29512_13_gram51_run0_eq

def box29512_13_gram51 : Tree 12 := .close 7 0x8371834184708740814081308720
private theorem box29512_13_gram51_checked : box29512_13_gram51.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram50_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram51_run (by decide +kernel)

private def box29512_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram50_right.bind (run row29512Orientation.signs 7 0xa098904394739781814081308720))).map Grid.toRows)
private def box29512_13_gram52_run0 : Option (Grid 12) := box29512_13_gram52_run0Rows.map Grid.ofRows
private theorem box29512_13_gram52_run0_eq : (box29512_13_gram50_right.bind (run row29512Orientation.signs 7 0xa098904394739781814081308720)) = box29512_13_gram52_run0 := by decide +kernel

private theorem box29512_13_gram52_run : box29512_13_gram50_right.bind (run row29512Orientation.signs 7 0xa098904394739781814081308720) = box29512_13_gram52_run0 :=
  box29512_13_gram52_run0_eq

private def box29512_13_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram52_run0 0 0 4 8 (-95661427252296) false).map Grid.toRows)
private def box29512_13_gram52_left : Option (Grid 12) := box29512_13_gram52_leftRows.map Grid.ofRows
private theorem box29512_13_gram52_left_eq : splitChild? row29512Orientation.signs box29512_13_gram52_run0 0 0 4 8 (-95661427252296) false = box29512_13_gram52_left := by decide +kernel

private def box29512_13_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_13_gram52_run0 0 0 4 8 (-95661427252296) true).map Grid.toRows)
private def box29512_13_gram52_right : Option (Grid 12) := box29512_13_gram52_rightRows.map Grid.ofRows
private theorem box29512_13_gram52_right_eq : splitChild? row29512Orientation.signs box29512_13_gram52_run0 0 0 4 8 (-95661427252296) true = box29512_13_gram52_right := by decide +kernel

private def box29512_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram52_left.bind (run row29512Orientation.signs 4 0x40a8a09880a4a084))).map Grid.toRows)
private def box29512_13_gram53_run0 : Option (Grid 12) := box29512_13_gram53_run0Rows.map Grid.ofRows
private theorem box29512_13_gram53_run0_eq : (box29512_13_gram52_left.bind (run row29512Orientation.signs 4 0x40a8a09880a4a084)) = box29512_13_gram53_run0 := by decide +kernel

private theorem box29512_13_gram53_run : box29512_13_gram52_left.bind (run row29512Orientation.signs 4 0x40a8a09880a4a084) = box29512_13_gram53_run0 :=
  box29512_13_gram53_run0_eq

def box29512_13_gram53 : Tree 12 := .close 4 0x40a8a09880a4a084
private theorem box29512_13_gram53_checked : box29512_13_gram53.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram52_left = true :=
  Tree.checkToFrom_close_eq box29512_13_gram53_run (by decide +kernel)

private def box29512_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram52_right.bind (run row29512Orientation.signs 3 0x847242808740))).map Grid.toRows)
private def box29512_13_gram54_run0 : Option (Grid 12) := box29512_13_gram54_run0Rows.map Grid.ofRows
private theorem box29512_13_gram54_run0_eq : (box29512_13_gram52_right.bind (run row29512Orientation.signs 3 0x847242808740)) = box29512_13_gram54_run0 := by decide +kernel

private theorem box29512_13_gram54_run : box29512_13_gram52_right.bind (run row29512Orientation.signs 3 0x847242808740) = box29512_13_gram54_run0 :=
  box29512_13_gram54_run0_eq

def box29512_13_gram54 : Tree 12 := .close 3 0x847242808740
private theorem box29512_13_gram54_checked : box29512_13_gram54.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram52_right = true :=
  Tree.checkToFrom_close_eq box29512_13_gram54_run (by decide +kernel)

def box29512_13_gram52 : Tree 12 := .split 7 0xa098904394739781814081308720 4 8 (-95661427252296) box29512_13_gram53 box29512_13_gram54
private theorem box29512_13_gram52_checked : box29512_13_gram52.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram50_right = true :=
  Tree.checkToFrom_split_eq box29512_13_gram52_run box29512_13_gram52_left_eq box29512_13_gram52_right_eq box29512_13_gram53_checked box29512_13_gram54_checked

def box29512_13_gram50 : Tree 12 := .split 2 0x81a48340 0 8 (76002818065444) box29512_13_gram51 box29512_13_gram52
private theorem box29512_13_gram50_checked : box29512_13_gram50.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram49_left = true :=
  Tree.checkToFrom_split_eq box29512_13_gram50_run box29512_13_gram50_left_eq box29512_13_gram50_right_eq box29512_13_gram51_checked box29512_13_gram52_checked

private def box29512_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_13_gram49_right.bind (run row29512Orientation.signs 14 0x60a46084a074648064b7b48760848672874276b864a84287a7848740))).map Grid.toRows)
private def box29512_13_gram55_run0 : Option (Grid 12) := box29512_13_gram55_run0Rows.map Grid.ofRows
private theorem box29512_13_gram55_run0_eq : (box29512_13_gram49_right.bind (run row29512Orientation.signs 14 0x60a46084a074648064b7b48760848672874276b864a84287a7848740)) = box29512_13_gram55_run0 := by decide +kernel

private theorem box29512_13_gram55_run : box29512_13_gram49_right.bind (run row29512Orientation.signs 14 0x60a46084a074648064b7b48760848672874276b864a84287a7848740) = box29512_13_gram55_run0 :=
  box29512_13_gram55_run0_eq

def box29512_13_gram55 : Tree 12 := .close 14 0x60a46084a074648064b7b48760848672874276b864a84287a7848740
private theorem box29512_13_gram55_checked : box29512_13_gram55.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram49_right = true :=
  Tree.checkToFrom_close_eq box29512_13_gram55_run (by decide +kernel)

def box29512_13_gram49 : Tree 12 := .split 0 0x0 4 8 (-73001715535640) box29512_13_gram50 box29512_13_gram55
theorem box29512_13_gram49_checked : box29512_13_gram49.checkToFrom row29512Orientation.signs (fun _ => false) box29512_13_gram48_left = true :=
  Tree.checkToFrom_split_eq box29512_13_gram49_run box29512_13_gram49_left_eq box29512_13_gram49_right_eq box29512_13_gram50_checked box29512_13_gram55_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
