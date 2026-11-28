module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box11.Bounds

/-! # Gram checks for row 21998 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21998_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_11_gram51_left.bind (run row21998Orientation.signs 17 0x21535321321021902153928153212190913032109083215392813251918021808130))).map Grid.toRows)
private def box21998_11_gram52_run0 : Option (Grid 12) := box21998_11_gram52_run0Rows.map Grid.ofRows
private theorem box21998_11_gram52_run0_eq : (box21998_11_gram51_left.bind (run row21998Orientation.signs 17 0x21535321321021902153928153212190913032109083215392813251918021808130)) = box21998_11_gram52_run0 := by decide +kernel

private theorem box21998_11_gram52_run : box21998_11_gram51_left.bind (run row21998Orientation.signs 17 0x21535321321021902153928153212190913032109083215392813251918021808130) = box21998_11_gram52_run0 :=
  box21998_11_gram52_run0_eq

private def box21998_11_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_11_gram52_run0 0 0 2 8 (136151666881623) false).map Grid.toRows)
private def box21998_11_gram52_left : Option (Grid 12) := box21998_11_gram52_leftRows.map Grid.ofRows
private theorem box21998_11_gram52_left_eq : splitChild? row21998Orientation.signs box21998_11_gram52_run0 0 0 2 8 (136151666881623) false = box21998_11_gram52_left := by decide +kernel

private def box21998_11_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_11_gram52_run0 0 0 2 8 (136151666881623) true).map Grid.toRows)
private def box21998_11_gram52_right : Option (Grid 12) := box21998_11_gram52_rightRows.map Grid.ofRows
private theorem box21998_11_gram52_right_eq : splitChild? row21998Orientation.signs box21998_11_gram52_run0 0 0 2 8 (136151666881623) true = box21998_11_gram52_right := by decide +kernel

private theorem box21998_11_gram53_run : box21998_11_gram52_left.bind (run row21998Orientation.signs 0 0x0) = box21998_11_gram52_left :=
  run_from_zero row21998Orientation.signs 0 box21998_11_gram52_left

private def box21998_11_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_11_gram52_left 0 0 0 8 (174734171815654) false).map Grid.toRows)
private def box21998_11_gram53_left : Option (Grid 12) := box21998_11_gram53_leftRows.map Grid.ofRows
private theorem box21998_11_gram53_left_eq : splitChild? row21998Orientation.signs box21998_11_gram52_left 0 0 0 8 (174734171815654) false = box21998_11_gram53_left := by decide +kernel

private def box21998_11_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_11_gram52_left 0 0 0 8 (174734171815654) true).map Grid.toRows)
private def box21998_11_gram53_right : Option (Grid 12) := box21998_11_gram53_rightRows.map Grid.ofRows
private theorem box21998_11_gram53_right_eq : splitChild? row21998Orientation.signs box21998_11_gram52_left 0 0 0 8 (174734171815654) true = box21998_11_gram53_right := by decide +kernel

private def box21998_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_11_gram53_left.bind (run row21998Orientation.signs 5 0x85318521218081308120))).map Grid.toRows)
private def box21998_11_gram54_run0 : Option (Grid 12) := box21998_11_gram54_run0Rows.map Grid.ofRows
private theorem box21998_11_gram54_run0_eq : (box21998_11_gram53_left.bind (run row21998Orientation.signs 5 0x85318521218081308120)) = box21998_11_gram54_run0 := by decide +kernel

private theorem box21998_11_gram54_run : box21998_11_gram53_left.bind (run row21998Orientation.signs 5 0x85318521218081308120) = box21998_11_gram54_run0 :=
  box21998_11_gram54_run0_eq

def box21998_11_gram54 : Tree 12 := .close 5 0x85318521218081308120
private theorem box21998_11_gram54_checked : box21998_11_gram54.checkToFrom row21998Orientation.signs (fun _ => false) box21998_11_gram53_left = true :=
  Tree.checkToFrom_close_eq box21998_11_gram54_run (by decide +kernel)

private def box21998_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_11_gram53_right.bind (run row21998Orientation.signs 11 0x83218120321021858531812021858531852121808130))).map Grid.toRows)
private def box21998_11_gram55_run0 : Option (Grid 12) := box21998_11_gram55_run0Rows.map Grid.ofRows
private theorem box21998_11_gram55_run0_eq : (box21998_11_gram53_right.bind (run row21998Orientation.signs 11 0x83218120321021858531812021858531852121808130)) = box21998_11_gram55_run0 := by decide +kernel

private theorem box21998_11_gram55_run : box21998_11_gram53_right.bind (run row21998Orientation.signs 11 0x83218120321021858531812021858531852121808130) = box21998_11_gram55_run0 :=
  box21998_11_gram55_run0_eq

def box21998_11_gram55 : Tree 12 := .close 11 0x83218120321021858531812021858531852121808130
private theorem box21998_11_gram55_checked : box21998_11_gram55.checkToFrom row21998Orientation.signs (fun _ => false) box21998_11_gram53_right = true :=
  Tree.checkToFrom_close_eq box21998_11_gram55_run (by decide +kernel)

def box21998_11_gram53 : Tree 12 := .split 0 0x0 0 8 (174734171815654) box21998_11_gram54 box21998_11_gram55
private theorem box21998_11_gram53_checked : box21998_11_gram53.checkToFrom row21998Orientation.signs (fun _ => false) box21998_11_gram52_left = true :=
  Tree.checkToFrom_split_eq box21998_11_gram53_run box21998_11_gram53_left_eq box21998_11_gram53_right_eq box21998_11_gram54_checked box21998_11_gram55_checked

private def box21998_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_11_gram52_right.bind (run row21998Orientation.signs 8 0x85325381328132518531852121808120))).map Grid.toRows)
private def box21998_11_gram56_run0 : Option (Grid 12) := box21998_11_gram56_run0Rows.map Grid.ofRows
private theorem box21998_11_gram56_run0_eq : (box21998_11_gram52_right.bind (run row21998Orientation.signs 8 0x85325381328132518531852121808120)) = box21998_11_gram56_run0 := by decide +kernel

private theorem box21998_11_gram56_run : box21998_11_gram52_right.bind (run row21998Orientation.signs 8 0x85325381328132518531852121808120) = box21998_11_gram56_run0 :=
  box21998_11_gram56_run0_eq

def box21998_11_gram56 : Tree 12 := .close 8 0x85325381328132518531852121808120
private theorem box21998_11_gram56_checked : box21998_11_gram56.checkToFrom row21998Orientation.signs (fun _ => false) box21998_11_gram52_right = true :=
  Tree.checkToFrom_close_eq box21998_11_gram56_run (by decide +kernel)

def box21998_11_gram52 : Tree 12 := .split 17 0x21535321321021902153928153212190913032109083215392813251918021808130 2 8 (136151666881623) box21998_11_gram53 box21998_11_gram56
theorem box21998_11_gram52_checked : box21998_11_gram52.checkToFrom row21998Orientation.signs (fun _ => false) box21998_11_gram51_left = true :=
  Tree.checkToFrom_split_eq box21998_11_gram52_run box21998_11_gram52_left_eq box21998_11_gram52_right_eq box21998_11_gram53_checked box21998_11_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
