module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box12.Bounds

/-! # Gram checks for row 30312 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30312_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram0_right.bind (run row30312Orientation.signs 11 0x615265a1657121a661526571615265a16571615265a1))).map Grid.toRows)
private def box30312_12_gram50_run0 : Option (Grid 12) := box30312_12_gram50_run0Rows.map Grid.ofRows
private theorem box30312_12_gram50_run0_eq : (box30312_12_gram0_right.bind (run row30312Orientation.signs 11 0x615265a1657121a661526571615265a16571615265a1)) = box30312_12_gram50_run0 := by decide +kernel

private theorem box30312_12_gram50_run : box30312_12_gram0_right.bind (run row30312Orientation.signs 11 0x615265a1657121a661526571615265a16571615265a1) = box30312_12_gram50_run0 :=
  box30312_12_gram50_run0_eq

private def box30312_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_12_gram50_run0 0 0 5 11 (-107245452784513) false).map Grid.toRows)
private def box30312_12_gram50_left : Option (Grid 12) := box30312_12_gram50_leftRows.map Grid.ofRows
private theorem box30312_12_gram50_left_eq : splitChild? row30312Orientation.signs box30312_12_gram50_run0 0 0 5 11 (-107245452784513) false = box30312_12_gram50_left := by decide +kernel

private def box30312_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_12_gram50_run0 0 0 5 11 (-107245452784513) true).map Grid.toRows)
private def box30312_12_gram50_right : Option (Grid 12) := box30312_12_gram50_rightRows.map Grid.ofRows
private theorem box30312_12_gram50_right_eq : splitChild? row30312Orientation.signs box30312_12_gram50_run0 0 0 5 11 (-107245452784513) true = box30312_12_gram50_right := by decide +kernel

private def box30312_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram50_left.bind (run row30312Orientation.signs 21 0x6152652121a6a1b5a295b195a9756152b5a165a1a76165bab1a9b1a5b195ba75a975615265a16571a761))).map Grid.toRows)
private def box30312_12_gram51_run0 : Option (Grid 12) := box30312_12_gram51_run0Rows.map Grid.ofRows
private theorem box30312_12_gram51_run0_eq : (box30312_12_gram50_left.bind (run row30312Orientation.signs 21 0x6152652121a6a1b5a295b195a9756152b5a165a1a76165bab1a9b1a5b195ba75a975615265a16571a761)) = box30312_12_gram51_run0 := by decide +kernel

private theorem box30312_12_gram51_run : box30312_12_gram50_left.bind (run row30312Orientation.signs 21 0x6152652121a6a1b5a295b195a9756152b5a165a1a76165bab1a9b1a5b195ba75a975615265a16571a761) = box30312_12_gram51_run0 :=
  box30312_12_gram51_run0_eq

def box30312_12_gram51 : Tree 12 := .close 21 0x6152652121a6a1b5a295b195a9756152b5a165a1a76165bab1a9b1a5b195ba75a975615265a16571a761
private theorem box30312_12_gram51_checked : box30312_12_gram51.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram50_left = true :=
  Tree.checkToFrom_close_eq box30312_12_gram51_run (by decide +kernel)

private def box30312_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram50_right.bind (run row30312Orientation.signs 14 0x21a6615265a1657161526571615265a16571615265a1657161526571))).map Grid.toRows)
private def box30312_12_gram52_run0 : Option (Grid 12) := box30312_12_gram52_run0Rows.map Grid.ofRows
private theorem box30312_12_gram52_run0_eq : (box30312_12_gram50_right.bind (run row30312Orientation.signs 14 0x21a6615265a1657161526571615265a16571615265a1657161526571)) = box30312_12_gram52_run0 := by decide +kernel

private theorem box30312_12_gram52_run : box30312_12_gram50_right.bind (run row30312Orientation.signs 14 0x21a6615265a1657161526571615265a16571615265a1657161526571) = box30312_12_gram52_run0 :=
  box30312_12_gram52_run0_eq

private def box30312_12_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_12_gram52_run0 0 0 5 11 (-66916807134486) false).map Grid.toRows)
private def box30312_12_gram52_left : Option (Grid 12) := box30312_12_gram52_leftRows.map Grid.ofRows
private theorem box30312_12_gram52_left_eq : splitChild? row30312Orientation.signs box30312_12_gram52_run0 0 0 5 11 (-66916807134486) false = box30312_12_gram52_left := by decide +kernel

private def box30312_12_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_12_gram52_run0 0 0 5 11 (-66916807134486) true).map Grid.toRows)
private def box30312_12_gram52_right : Option (Grid 12) := box30312_12_gram52_rightRows.map Grid.ofRows
private theorem box30312_12_gram52_right_eq : splitChild? row30312Orientation.signs box30312_12_gram52_run0 0 0 5 11 (-66916807134486) true = box30312_12_gram52_right := by decide +kernel

private theorem box30312_12_gram53_run : box30312_12_gram52_left.bind (run row30312Orientation.signs 0 0x0) = box30312_12_gram52_left :=
  run_from_zero row30312Orientation.signs 0 box30312_12_gram52_left

private def box30312_12_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_12_gram52_left 0 0 5 6 (106457018412767) false).map Grid.toRows)
private def box30312_12_gram53_left : Option (Grid 12) := box30312_12_gram53_leftRows.map Grid.ofRows
private theorem box30312_12_gram53_left_eq : splitChild? row30312Orientation.signs box30312_12_gram52_left 0 0 5 6 (106457018412767) false = box30312_12_gram53_left := by decide +kernel

private def box30312_12_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_12_gram52_left 0 0 5 6 (106457018412767) true).map Grid.toRows)
private def box30312_12_gram53_right : Option (Grid 12) := box30312_12_gram53_rightRows.map Grid.ofRows
private theorem box30312_12_gram53_right_eq : splitChild? row30312Orientation.signs box30312_12_gram52_left 0 0 5 6 (106457018412767) true = box30312_12_gram53_right := by decide +kernel

private def box30312_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram53_left.bind (run row30312Orientation.signs 2 0x61526521))).map Grid.toRows)
private def box30312_12_gram54_run0 : Option (Grid 12) := box30312_12_gram54_run0Rows.map Grid.ofRows
private theorem box30312_12_gram54_run0_eq : (box30312_12_gram53_left.bind (run row30312Orientation.signs 2 0x61526521)) = box30312_12_gram54_run0 := by decide +kernel

private theorem box30312_12_gram54_run : box30312_12_gram53_left.bind (run row30312Orientation.signs 2 0x61526521) = box30312_12_gram54_run0 :=
  box30312_12_gram54_run0_eq

def box30312_12_gram54 : Tree 12 := .close 2 0x61526521
private theorem box30312_12_gram54_checked : box30312_12_gram54.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram53_left = true :=
  Tree.checkToFrom_close_eq box30312_12_gram54_run (by decide +kernel)

private def box30312_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram53_right.bind (run row30312Orientation.signs 2 0x76516521))).map Grid.toRows)
private def box30312_12_gram55_run0 : Option (Grid 12) := box30312_12_gram55_run0Rows.map Grid.ofRows
private theorem box30312_12_gram55_run0_eq : (box30312_12_gram53_right.bind (run row30312Orientation.signs 2 0x76516521)) = box30312_12_gram55_run0 := by decide +kernel

private theorem box30312_12_gram55_run : box30312_12_gram53_right.bind (run row30312Orientation.signs 2 0x76516521) = box30312_12_gram55_run0 :=
  box30312_12_gram55_run0_eq

def box30312_12_gram55 : Tree 12 := .close 2 0x76516521
private theorem box30312_12_gram55_checked : box30312_12_gram55.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram53_right = true :=
  Tree.checkToFrom_close_eq box30312_12_gram55_run (by decide +kernel)

def box30312_12_gram53 : Tree 12 := .split 0 0x0 5 6 (106457018412767) box30312_12_gram54 box30312_12_gram55
private theorem box30312_12_gram53_checked : box30312_12_gram53.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram52_left = true :=
  Tree.checkToFrom_split_eq box30312_12_gram53_run box30312_12_gram53_left_eq box30312_12_gram53_right_eq box30312_12_gram54_checked box30312_12_gram55_checked

private def box30312_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_12_gram52_right.bind (run row30312Orientation.signs 2 0xb59797b5))).map Grid.toRows)
private def box30312_12_gram56_run0 : Option (Grid 12) := box30312_12_gram56_run0Rows.map Grid.ofRows
private theorem box30312_12_gram56_run0_eq : (box30312_12_gram52_right.bind (run row30312Orientation.signs 2 0xb59797b5)) = box30312_12_gram56_run0 := by decide +kernel

private theorem box30312_12_gram56_run : box30312_12_gram52_right.bind (run row30312Orientation.signs 2 0xb59797b5) = box30312_12_gram56_run0 :=
  box30312_12_gram56_run0_eq

def box30312_12_gram56 : Tree 12 := .close 2 0xb59797b5
private theorem box30312_12_gram56_checked : box30312_12_gram56.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram52_right = true :=
  Tree.checkToFrom_close_eq box30312_12_gram56_run (by decide +kernel)

def box30312_12_gram52 : Tree 12 := .split 14 0x21a6615265a1657161526571615265a16571615265a1657161526571 5 11 (-66916807134486) box30312_12_gram53 box30312_12_gram56
private theorem box30312_12_gram52_checked : box30312_12_gram52.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram50_right = true :=
  Tree.checkToFrom_split_eq box30312_12_gram52_run box30312_12_gram52_left_eq box30312_12_gram52_right_eq box30312_12_gram53_checked box30312_12_gram56_checked

def box30312_12_gram50 : Tree 12 := .split 11 0x615265a1657121a661526571615265a16571615265a1 5 11 (-107245452784513) box30312_12_gram51 box30312_12_gram52
theorem box30312_12_gram50_checked : box30312_12_gram50.checkToFrom row30312Orientation.signs (fun _ => false) box30312_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box30312_12_gram50_run box30312_12_gram50_left_eq box30312_12_gram50_right_eq box30312_12_gram51_checked box30312_12_gram52_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
