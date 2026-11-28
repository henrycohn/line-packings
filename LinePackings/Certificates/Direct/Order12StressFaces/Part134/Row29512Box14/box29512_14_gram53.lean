module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box14.Bounds

/-! # Gram checks for row 29512 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29512_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram52_left.bind (run row29512Orientation.signs 1 0x6082))).map Grid.toRows)
private def box29512_14_gram53_run0 : Option (Grid 12) := box29512_14_gram53_run0Rows.map Grid.ofRows
private theorem box29512_14_gram53_run0_eq : (box29512_14_gram52_left.bind (run row29512Orientation.signs 1 0x6082)) = box29512_14_gram53_run0 := by decide +kernel

private theorem box29512_14_gram53_run : box29512_14_gram52_left.bind (run row29512Orientation.signs 1 0x6082) = box29512_14_gram53_run0 :=
  box29512_14_gram53_run0_eq

private def box29512_14_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram53_run0 0 0 4 8 (-73916127129659) false).map Grid.toRows)
private def box29512_14_gram53_left : Option (Grid 12) := box29512_14_gram53_leftRows.map Grid.ofRows
private theorem box29512_14_gram53_left_eq : splitChild? row29512Orientation.signs box29512_14_gram53_run0 0 0 4 8 (-73916127129659) false = box29512_14_gram53_left := by decide +kernel

private def box29512_14_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram53_run0 0 0 4 8 (-73916127129659) true).map Grid.toRows)
private def box29512_14_gram53_right : Option (Grid 12) := box29512_14_gram53_rightRows.map Grid.ofRows
private theorem box29512_14_gram53_right_eq : splitChild? row29512Orientation.signs box29512_14_gram53_run0 0 0 4 8 (-73916127129659) true = box29512_14_gram53_right := by decide +kernel

private def box29512_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram53_left.bind (run row29512Orientation.signs 2 0x81a48340))).map Grid.toRows)
private def box29512_14_gram54_run0 : Option (Grid 12) := box29512_14_gram54_run0Rows.map Grid.ofRows
private theorem box29512_14_gram54_run0_eq : (box29512_14_gram53_left.bind (run row29512Orientation.signs 2 0x81a48340)) = box29512_14_gram54_run0 := by decide +kernel

private theorem box29512_14_gram54_run : box29512_14_gram53_left.bind (run row29512Orientation.signs 2 0x81a48340) = box29512_14_gram54_run0 :=
  box29512_14_gram54_run0_eq

private def box29512_14_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram54_run0 0 0 0 8 (76870494558632) false).map Grid.toRows)
private def box29512_14_gram54_left : Option (Grid 12) := box29512_14_gram54_leftRows.map Grid.ofRows
private theorem box29512_14_gram54_left_eq : splitChild? row29512Orientation.signs box29512_14_gram54_run0 0 0 0 8 (76870494558632) false = box29512_14_gram54_left := by decide +kernel

private def box29512_14_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram54_run0 0 0 0 8 (76870494558632) true).map Grid.toRows)
private def box29512_14_gram54_right : Option (Grid 12) := box29512_14_gram54_rightRows.map Grid.ofRows
private theorem box29512_14_gram54_right_eq : splitChild? row29512Orientation.signs box29512_14_gram54_run0 0 0 0 8 (76870494558632) true = box29512_14_gram54_right := by decide +kernel

private def box29512_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram54_left.bind (run row29512Orientation.signs 7 0x8371834184708740814081308720))).map Grid.toRows)
private def box29512_14_gram55_run0 : Option (Grid 12) := box29512_14_gram55_run0Rows.map Grid.ofRows
private theorem box29512_14_gram55_run0_eq : (box29512_14_gram54_left.bind (run row29512Orientation.signs 7 0x8371834184708740814081308720)) = box29512_14_gram55_run0 := by decide +kernel

private theorem box29512_14_gram55_run : box29512_14_gram54_left.bind (run row29512Orientation.signs 7 0x8371834184708740814081308720) = box29512_14_gram55_run0 :=
  box29512_14_gram55_run0_eq

def box29512_14_gram55 : Tree 12 := .close 7 0x8371834184708740814081308720
private theorem box29512_14_gram55_checked : box29512_14_gram55.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram54_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram55_run (by decide +kernel)

private def box29512_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram54_right.bind (run row29512Orientation.signs 7 0xa098904394739781814081308720))).map Grid.toRows)
private def box29512_14_gram56_run0 : Option (Grid 12) := box29512_14_gram56_run0Rows.map Grid.ofRows
private theorem box29512_14_gram56_run0_eq : (box29512_14_gram54_right.bind (run row29512Orientation.signs 7 0xa098904394739781814081308720)) = box29512_14_gram56_run0 := by decide +kernel

private theorem box29512_14_gram56_run : box29512_14_gram54_right.bind (run row29512Orientation.signs 7 0xa098904394739781814081308720) = box29512_14_gram56_run0 :=
  box29512_14_gram56_run0_eq

private def box29512_14_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram56_run0 0 0 4 8 (-96485009565134) false).map Grid.toRows)
private def box29512_14_gram56_left : Option (Grid 12) := box29512_14_gram56_leftRows.map Grid.ofRows
private theorem box29512_14_gram56_left_eq : splitChild? row29512Orientation.signs box29512_14_gram56_run0 0 0 4 8 (-96485009565134) false = box29512_14_gram56_left := by decide +kernel

private def box29512_14_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram56_run0 0 0 4 8 (-96485009565134) true).map Grid.toRows)
private def box29512_14_gram56_right : Option (Grid 12) := box29512_14_gram56_rightRows.map Grid.ofRows
private theorem box29512_14_gram56_right_eq : splitChild? row29512Orientation.signs box29512_14_gram56_run0 0 0 4 8 (-96485009565134) true = box29512_14_gram56_right := by decide +kernel

private def box29512_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram56_left.bind (run row29512Orientation.signs 5 0x874080a4a08487918140))).map Grid.toRows)
private def box29512_14_gram57_run0 : Option (Grid 12) := box29512_14_gram57_run0Rows.map Grid.ofRows
private theorem box29512_14_gram57_run0_eq : (box29512_14_gram56_left.bind (run row29512Orientation.signs 5 0x874080a4a08487918140)) = box29512_14_gram57_run0 := by decide +kernel

private theorem box29512_14_gram57_run : box29512_14_gram56_left.bind (run row29512Orientation.signs 5 0x874080a4a08487918140) = box29512_14_gram57_run0 :=
  box29512_14_gram57_run0_eq

def box29512_14_gram57 : Tree 12 := .close 5 0x874080a4a08487918140
private theorem box29512_14_gram57_checked : box29512_14_gram57.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram56_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram57_run (by decide +kernel)

private def box29512_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram56_right.bind (run row29512Orientation.signs 3 0x847242808740))).map Grid.toRows)
private def box29512_14_gram58_run0 : Option (Grid 12) := box29512_14_gram58_run0Rows.map Grid.ofRows
private theorem box29512_14_gram58_run0_eq : (box29512_14_gram56_right.bind (run row29512Orientation.signs 3 0x847242808740)) = box29512_14_gram58_run0 := by decide +kernel

private theorem box29512_14_gram58_run : box29512_14_gram56_right.bind (run row29512Orientation.signs 3 0x847242808740) = box29512_14_gram58_run0 :=
  box29512_14_gram58_run0_eq

def box29512_14_gram58 : Tree 12 := .close 3 0x847242808740
private theorem box29512_14_gram58_checked : box29512_14_gram58.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram56_right = true :=
  Tree.checkToFrom_close_eq box29512_14_gram58_run (by decide +kernel)

def box29512_14_gram56 : Tree 12 := .split 7 0xa098904394739781814081308720 4 8 (-96485009565134) box29512_14_gram57 box29512_14_gram58
private theorem box29512_14_gram56_checked : box29512_14_gram56.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram54_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram56_run box29512_14_gram56_left_eq box29512_14_gram56_right_eq box29512_14_gram57_checked box29512_14_gram58_checked

def box29512_14_gram54 : Tree 12 := .split 2 0x81a48340 0 8 (76870494558632) box29512_14_gram55 box29512_14_gram56
private theorem box29512_14_gram54_checked : box29512_14_gram54.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram53_left = true :=
  Tree.checkToFrom_split_eq box29512_14_gram54_run box29512_14_gram54_left_eq box29512_14_gram54_right_eq box29512_14_gram55_checked box29512_14_gram56_checked

private def box29512_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram53_right.bind (run row29512Orientation.signs 13 0x60a46084a074648064a864b7b4878672874276b84287a7848740))).map Grid.toRows)
private def box29512_14_gram59_run0 : Option (Grid 12) := box29512_14_gram59_run0Rows.map Grid.ofRows
private theorem box29512_14_gram59_run0_eq : (box29512_14_gram53_right.bind (run row29512Orientation.signs 13 0x60a46084a074648064a864b7b4878672874276b84287a7848740)) = box29512_14_gram59_run0 := by decide +kernel

private theorem box29512_14_gram59_run : box29512_14_gram53_right.bind (run row29512Orientation.signs 13 0x60a46084a074648064a864b7b4878672874276b84287a7848740) = box29512_14_gram59_run0 :=
  box29512_14_gram59_run0_eq

def box29512_14_gram59 : Tree 12 := .close 13 0x60a46084a074648064a864b7b4878672874276b84287a7848740
private theorem box29512_14_gram59_checked : box29512_14_gram59.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram53_right = true :=
  Tree.checkToFrom_close_eq box29512_14_gram59_run (by decide +kernel)

def box29512_14_gram53 : Tree 12 := .split 1 0x6082 4 8 (-73916127129659) box29512_14_gram54 box29512_14_gram59
theorem box29512_14_gram53_checked : box29512_14_gram53.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram52_left = true :=
  Tree.checkToFrom_split_eq box29512_14_gram53_run box29512_14_gram53_left_eq box29512_14_gram53_right_eq box29512_14_gram54_checked box29512_14_gram59_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
