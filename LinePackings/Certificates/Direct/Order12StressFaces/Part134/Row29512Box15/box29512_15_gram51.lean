module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box15.Bounds

/-! # Gram checks for row 29512 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29512_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram50_left.bind (run row29512Orientation.signs 1 0x6082))).map Grid.toRows)
private def box29512_15_gram51_run0 : Option (Grid 12) := box29512_15_gram51_run0Rows.map Grid.ofRows
private theorem box29512_15_gram51_run0_eq : (box29512_15_gram50_left.bind (run row29512Orientation.signs 1 0x6082)) = box29512_15_gram51_run0 := by decide +kernel

private theorem box29512_15_gram51_run : box29512_15_gram50_left.bind (run row29512Orientation.signs 1 0x6082) = box29512_15_gram51_run0 :=
  box29512_15_gram51_run0_eq

private def box29512_15_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram51_run0 0 0 4 8 (-74831993377562) false).map Grid.toRows)
private def box29512_15_gram51_left : Option (Grid 12) := box29512_15_gram51_leftRows.map Grid.ofRows
private theorem box29512_15_gram51_left_eq : splitChild? row29512Orientation.signs box29512_15_gram51_run0 0 0 4 8 (-74831993377562) false = box29512_15_gram51_left := by decide +kernel

private def box29512_15_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram51_run0 0 0 4 8 (-74831993377562) true).map Grid.toRows)
private def box29512_15_gram51_right : Option (Grid 12) := box29512_15_gram51_rightRows.map Grid.ofRows
private theorem box29512_15_gram51_right_eq : splitChild? row29512Orientation.signs box29512_15_gram51_run0 0 0 4 8 (-74831993377562) true = box29512_15_gram51_right := by decide +kernel

private def box29512_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram51_left.bind (run row29512Orientation.signs 2 0x81a48340))).map Grid.toRows)
private def box29512_15_gram52_run0 : Option (Grid 12) := box29512_15_gram52_run0Rows.map Grid.ofRows
private theorem box29512_15_gram52_run0_eq : (box29512_15_gram51_left.bind (run row29512Orientation.signs 2 0x81a48340)) = box29512_15_gram52_run0 := by decide +kernel

private theorem box29512_15_gram52_run : box29512_15_gram51_left.bind (run row29512Orientation.signs 2 0x81a48340) = box29512_15_gram52_run0 :=
  box29512_15_gram52_run0_eq

private def box29512_15_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram52_run0 0 0 0 8 (77740127095028) false).map Grid.toRows)
private def box29512_15_gram52_left : Option (Grid 12) := box29512_15_gram52_leftRows.map Grid.ofRows
private theorem box29512_15_gram52_left_eq : splitChild? row29512Orientation.signs box29512_15_gram52_run0 0 0 0 8 (77740127095028) false = box29512_15_gram52_left := by decide +kernel

private def box29512_15_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram52_run0 0 0 0 8 (77740127095028) true).map Grid.toRows)
private def box29512_15_gram52_right : Option (Grid 12) := box29512_15_gram52_rightRows.map Grid.ofRows
private theorem box29512_15_gram52_right_eq : splitChild? row29512Orientation.signs box29512_15_gram52_run0 0 0 0 8 (77740127095028) true = box29512_15_gram52_right := by decide +kernel

private def box29512_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram52_left.bind (run row29512Orientation.signs 7 0x8371834184708740814081308720))).map Grid.toRows)
private def box29512_15_gram53_run0 : Option (Grid 12) := box29512_15_gram53_run0Rows.map Grid.ofRows
private theorem box29512_15_gram53_run0_eq : (box29512_15_gram52_left.bind (run row29512Orientation.signs 7 0x8371834184708740814081308720)) = box29512_15_gram53_run0 := by decide +kernel

private theorem box29512_15_gram53_run : box29512_15_gram52_left.bind (run row29512Orientation.signs 7 0x8371834184708740814081308720) = box29512_15_gram53_run0 :=
  box29512_15_gram53_run0_eq

def box29512_15_gram53 : Tree 12 := .close 7 0x8371834184708740814081308720
private theorem box29512_15_gram53_checked : box29512_15_gram53.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram52_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram53_run (by decide +kernel)

private def box29512_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram52_right.bind (run row29512Orientation.signs 5 0xa0989043947397808720))).map Grid.toRows)
private def box29512_15_gram54_run0 : Option (Grid 12) := box29512_15_gram54_run0Rows.map Grid.ofRows
private theorem box29512_15_gram54_run0_eq : (box29512_15_gram52_right.bind (run row29512Orientation.signs 5 0xa0989043947397808720)) = box29512_15_gram54_run0 := by decide +kernel

private theorem box29512_15_gram54_run : box29512_15_gram52_right.bind (run row29512Orientation.signs 5 0xa0989043947397808720) = box29512_15_gram54_run0 :=
  box29512_15_gram54_run0_eq

private def box29512_15_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram54_run0 0 0 4 8 (-97309804089542) false).map Grid.toRows)
private def box29512_15_gram54_left : Option (Grid 12) := box29512_15_gram54_leftRows.map Grid.ofRows
private theorem box29512_15_gram54_left_eq : splitChild? row29512Orientation.signs box29512_15_gram54_run0 0 0 4 8 (-97309804089542) false = box29512_15_gram54_left := by decide +kernel

private def box29512_15_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram54_run0 0 0 4 8 (-97309804089542) true).map Grid.toRows)
private def box29512_15_gram54_right : Option (Grid 12) := box29512_15_gram54_rightRows.map Grid.ofRows
private theorem box29512_15_gram54_right_eq : splitChild? row29512Orientation.signs box29512_15_gram54_run0 0 0 4 8 (-97309804089542) true = box29512_15_gram54_right := by decide +kernel

private def box29512_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram54_left.bind (run row29512Orientation.signs 5 0x84708740872080a4a084))).map Grid.toRows)
private def box29512_15_gram55_run0 : Option (Grid 12) := box29512_15_gram55_run0Rows.map Grid.ofRows
private theorem box29512_15_gram55_run0_eq : (box29512_15_gram54_left.bind (run row29512Orientation.signs 5 0x84708740872080a4a084)) = box29512_15_gram55_run0 := by decide +kernel

private theorem box29512_15_gram55_run : box29512_15_gram54_left.bind (run row29512Orientation.signs 5 0x84708740872080a4a084) = box29512_15_gram55_run0 :=
  box29512_15_gram55_run0_eq

def box29512_15_gram55 : Tree 12 := .close 5 0x84708740872080a4a084
private theorem box29512_15_gram55_checked : box29512_15_gram55.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram54_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram55_run (by decide +kernel)

private def box29512_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram54_right.bind (run row29512Orientation.signs 3 0x847242808740))).map Grid.toRows)
private def box29512_15_gram56_run0 : Option (Grid 12) := box29512_15_gram56_run0Rows.map Grid.ofRows
private theorem box29512_15_gram56_run0_eq : (box29512_15_gram54_right.bind (run row29512Orientation.signs 3 0x847242808740)) = box29512_15_gram56_run0 := by decide +kernel

private theorem box29512_15_gram56_run : box29512_15_gram54_right.bind (run row29512Orientation.signs 3 0x847242808740) = box29512_15_gram56_run0 :=
  box29512_15_gram56_run0_eq

def box29512_15_gram56 : Tree 12 := .close 3 0x847242808740
private theorem box29512_15_gram56_checked : box29512_15_gram56.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram54_right = true :=
  Tree.checkToFrom_close_eq box29512_15_gram56_run (by decide +kernel)

def box29512_15_gram54 : Tree 12 := .split 5 0xa0989043947397808720 4 8 (-97309804089542) box29512_15_gram55 box29512_15_gram56
private theorem box29512_15_gram54_checked : box29512_15_gram54.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram52_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram54_run box29512_15_gram54_left_eq box29512_15_gram54_right_eq box29512_15_gram55_checked box29512_15_gram56_checked

def box29512_15_gram52 : Tree 12 := .split 2 0x81a48340 0 8 (77740127095028) box29512_15_gram53 box29512_15_gram54
private theorem box29512_15_gram52_checked : box29512_15_gram52.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram51_left = true :=
  Tree.checkToFrom_split_eq box29512_15_gram52_run box29512_15_gram52_left_eq box29512_15_gram52_right_eq box29512_15_gram53_checked box29512_15_gram54_checked

private def box29512_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram51_right.bind (run row29512Orientation.signs 17 0x60a46084a074806486728742648064b7b48742878672874276b864a84287a7848740))).map Grid.toRows)
private def box29512_15_gram57_run0 : Option (Grid 12) := box29512_15_gram57_run0Rows.map Grid.ofRows
private theorem box29512_15_gram57_run0_eq : (box29512_15_gram51_right.bind (run row29512Orientation.signs 17 0x60a46084a074806486728742648064b7b48742878672874276b864a84287a7848740)) = box29512_15_gram57_run0 := by decide +kernel

private theorem box29512_15_gram57_run : box29512_15_gram51_right.bind (run row29512Orientation.signs 17 0x60a46084a074806486728742648064b7b48742878672874276b864a84287a7848740) = box29512_15_gram57_run0 :=
  box29512_15_gram57_run0_eq

def box29512_15_gram57 : Tree 12 := .close 17 0x60a46084a074806486728742648064b7b48742878672874276b864a84287a7848740
private theorem box29512_15_gram57_checked : box29512_15_gram57.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram51_right = true :=
  Tree.checkToFrom_close_eq box29512_15_gram57_run (by decide +kernel)

def box29512_15_gram51 : Tree 12 := .split 1 0x6082 4 8 (-74831993377562) box29512_15_gram52 box29512_15_gram57
theorem box29512_15_gram51_checked : box29512_15_gram51.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram50_left = true :=
  Tree.checkToFrom_split_eq box29512_15_gram51_run box29512_15_gram51_left_eq box29512_15_gram51_right_eq box29512_15_gram52_checked box29512_15_gram57_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
