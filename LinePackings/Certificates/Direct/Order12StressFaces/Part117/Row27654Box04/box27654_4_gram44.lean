module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box04.Bounds

/-! # Gram checks for row 27654 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27654_4_gram44_run : box27654_4_gram0_right.bind (run row27654Orientation.signs 0 0x0) = box27654_4_gram0_right :=
  run_from_zero row27654Orientation.signs 0 box27654_4_gram0_right

private def box27654_4_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram0_right 0 0 1 7 (-89637358280526) false).map Grid.toRows)
private def box27654_4_gram44_left : Option (Grid 12) := box27654_4_gram44_leftRows.map Grid.ofRows
private theorem box27654_4_gram44_left_eq : splitChild? row27654Orientation.signs box27654_4_gram0_right 0 0 1 7 (-89637358280526) false = box27654_4_gram44_left := by decide +kernel

private def box27654_4_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram0_right 0 0 1 7 (-89637358280526) true).map Grid.toRows)
private def box27654_4_gram44_right : Option (Grid 12) := box27654_4_gram44_rightRows.map Grid.ofRows
private theorem box27654_4_gram44_right_eq : splitChild? row27654Orientation.signs box27654_4_gram0_right 0 0 1 7 (-89637358280526) true = box27654_4_gram44_right := by decide +kernel

private theorem box27654_4_gram45_run : box27654_4_gram44_left.bind (run row27654Orientation.signs 0 0x0) = box27654_4_gram44_left :=
  run_from_zero row27654Orientation.signs 0 box27654_4_gram44_left

private def box27654_4_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram44_left 0 0 0 7 (145239488703138) false).map Grid.toRows)
private def box27654_4_gram45_left : Option (Grid 12) := box27654_4_gram45_leftRows.map Grid.ofRows
private theorem box27654_4_gram45_left_eq : splitChild? row27654Orientation.signs box27654_4_gram44_left 0 0 0 7 (145239488703138) false = box27654_4_gram45_left := by decide +kernel

private def box27654_4_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram44_left 0 0 0 7 (145239488703138) true).map Grid.toRows)
private def box27654_4_gram45_right : Option (Grid 12) := box27654_4_gram45_rightRows.map Grid.ofRows
private theorem box27654_4_gram45_right_eq : splitChild? row27654Orientation.signs box27654_4_gram44_left 0 0 0 7 (145239488703138) true = box27654_4_gram45_right := by decide +kernel

private theorem box27654_4_gram46_run : box27654_4_gram45_left.bind (run row27654Orientation.signs 0 0x0) = box27654_4_gram45_left :=
  run_from_zero row27654Orientation.signs 0 box27654_4_gram45_left

private def box27654_4_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram45_left 0 0 1 7 (-115976762608485) false).map Grid.toRows)
private def box27654_4_gram46_left : Option (Grid 12) := box27654_4_gram46_leftRows.map Grid.ofRows
private theorem box27654_4_gram46_left_eq : splitChild? row27654Orientation.signs box27654_4_gram45_left 0 0 1 7 (-115976762608485) false = box27654_4_gram46_left := by decide +kernel

private def box27654_4_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram45_left 0 0 1 7 (-115976762608485) true).map Grid.toRows)
private def box27654_4_gram46_right : Option (Grid 12) := box27654_4_gram46_rightRows.map Grid.ofRows
private theorem box27654_4_gram46_right_eq : splitChild? row27654Orientation.signs box27654_4_gram45_left 0 0 1 7 (-115976762608485) true = box27654_4_gram46_right := by decide +kernel

private def box27654_4_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram46_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_4_gram47_run0 : Option (Grid 12) := box27654_4_gram47_run0Rows.map Grid.ofRows
private theorem box27654_4_gram47_run0_eq : (box27654_4_gram46_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_4_gram47_run0 := by decide +kernel

private theorem box27654_4_gram47_run : box27654_4_gram46_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_4_gram47_run0 :=
  box27654_4_gram47_run0_eq

def box27654_4_gram47 : Tree 12 := .close 1 0x7210
private theorem box27654_4_gram47_checked : box27654_4_gram47.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram46_left = true :=
  Tree.checkToFrom_close_eq box27654_4_gram47_run (by decide +kernel)

private def box27654_4_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram46_right.bind (run row27654Orientation.signs 4 0x5341435054715071))).map Grid.toRows)
private def box27654_4_gram48_run0 : Option (Grid 12) := box27654_4_gram48_run0Rows.map Grid.ofRows
private theorem box27654_4_gram48_run0_eq : (box27654_4_gram46_right.bind (run row27654Orientation.signs 4 0x5341435054715071)) = box27654_4_gram48_run0 := by decide +kernel

private theorem box27654_4_gram48_run : box27654_4_gram46_right.bind (run row27654Orientation.signs 4 0x5341435054715071) = box27654_4_gram48_run0 :=
  box27654_4_gram48_run0_eq

private def box27654_4_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram48_run0 0 0 0 7 (128822151481017) false).map Grid.toRows)
private def box27654_4_gram48_left : Option (Grid 12) := box27654_4_gram48_leftRows.map Grid.ofRows
private theorem box27654_4_gram48_left_eq : splitChild? row27654Orientation.signs box27654_4_gram48_run0 0 0 0 7 (128822151481017) false = box27654_4_gram48_left := by decide +kernel

private def box27654_4_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram48_run0 0 0 0 7 (128822151481017) true).map Grid.toRows)
private def box27654_4_gram48_right : Option (Grid 12) := box27654_4_gram48_rightRows.map Grid.ofRows
private theorem box27654_4_gram48_right_eq : splitChild? row27654Orientation.signs box27654_4_gram48_run0 0 0 0 7 (128822151481017) true = box27654_4_gram48_right := by decide +kernel

private def box27654_4_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram48_left.bind (run row27654Orientation.signs 11 0xb532b281b175b352b532b28787213270b17021707310))).map Grid.toRows)
private def box27654_4_gram49_run0 : Option (Grid 12) := box27654_4_gram49_run0Rows.map Grid.ofRows
private theorem box27654_4_gram49_run0_eq : (box27654_4_gram48_left.bind (run row27654Orientation.signs 11 0xb532b281b175b352b532b28787213270b17021707310)) = box27654_4_gram49_run0 := by decide +kernel

private theorem box27654_4_gram49_run : box27654_4_gram48_left.bind (run row27654Orientation.signs 11 0xb532b281b175b352b532b28787213270b17021707310) = box27654_4_gram49_run0 :=
  box27654_4_gram49_run0_eq

private def box27654_4_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram49_run0 0 0 1 7 (-102807060444506) false).map Grid.toRows)
private def box27654_4_gram49_left : Option (Grid 12) := box27654_4_gram49_leftRows.map Grid.ofRows
private theorem box27654_4_gram49_left_eq : splitChild? row27654Orientation.signs box27654_4_gram49_run0 0 0 1 7 (-102807060444506) false = box27654_4_gram49_left := by decide +kernel

private def box27654_4_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram49_run0 0 0 1 7 (-102807060444506) true).map Grid.toRows)
private def box27654_4_gram49_right : Option (Grid 12) := box27654_4_gram49_rightRows.map Grid.ofRows
private theorem box27654_4_gram49_right_eq : splitChild? row27654Orientation.signs box27654_4_gram49_run0 0 0 1 7 (-102807060444506) true = box27654_4_gram49_right := by decide +kernel

private def box27654_4_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram49_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_4_gram50_run0 : Option (Grid 12) := box27654_4_gram50_run0Rows.map Grid.ofRows
private theorem box27654_4_gram50_run0_eq : (box27654_4_gram49_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_4_gram50_run0 := by decide +kernel

private theorem box27654_4_gram50_run : box27654_4_gram49_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_4_gram50_run0 :=
  box27654_4_gram50_run0_eq

def box27654_4_gram50 : Tree 12 := .close 1 0x7210
private theorem box27654_4_gram50_checked : box27654_4_gram50.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram49_left = true :=
  Tree.checkToFrom_close_eq box27654_4_gram50_run (by decide +kernel)

private def box27654_4_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram49_right.bind (run row27654Orientation.signs 32 0xa095a071a741a490a950954050a990a5a475a175a7b4a0b49053b072a152a052b281a4909540a495a295b175a0b492539053b072b532b281a451534132509540b17554715071))).map Grid.toRows)
private def box27654_4_gram51_run0 : Option (Grid 12) := box27654_4_gram51_run0Rows.map Grid.ofRows
private theorem box27654_4_gram51_run0_eq : (box27654_4_gram49_right.bind (run row27654Orientation.signs 32 0xa095a071a741a490a950954050a990a5a475a175a7b4a0b49053b072a152a052b281a4909540a495a295b175a0b492539053b072b532b281a451534132509540b17554715071)) = box27654_4_gram51_run0 := by decide +kernel

private def box27654_4_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram51_run0.bind (run row27654Orientation.signs 3 0xa095a071a741))).map Grid.toRows)
private def box27654_4_gram51_run32 : Option (Grid 12) := box27654_4_gram51_run32Rows.map Grid.ofRows
private theorem box27654_4_gram51_run32_eq : (box27654_4_gram51_run0.bind (run row27654Orientation.signs 3 0xa095a071a741)) = box27654_4_gram51_run32 := by decide +kernel

private theorem box27654_4_gram51_run : box27654_4_gram49_right.bind (run row27654Orientation.signs 35 0xa095a071a741a490a950954050a990a5a475a175a7b4a0b49053b072a152a052b281a4909540a495a295b175a0b492539053b072b532b281a451534132509540b17554715071) = box27654_4_gram51_run32 :=
  run_from_eq row27654Orientation.signs 32 3 0xa095a071a741a490a950954050a990a5a475a175a7b4a0b49053b072a152a052b281a4909540a495a295b175a0b492539053b072b532b281a451534132509540b17554715071 box27654_4_gram51_run0_eq (box27654_4_gram51_run32_eq)

def box27654_4_gram51 : Tree 12 := .close 35 0xa095a071a741a490a950954050a990a5a475a175a7b4a0b49053b072a152a052b281a4909540a495a295b175a0b492539053b072b532b281a451534132509540b17554715071
private theorem box27654_4_gram51_checked : box27654_4_gram51.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram49_right = true :=
  Tree.checkToFrom_close_eq box27654_4_gram51_run (by decide +kernel)

def box27654_4_gram49 : Tree 12 := .split 11 0xb532b281b175b352b532b28787213270b17021707310 1 7 (-102807060444506) box27654_4_gram50 box27654_4_gram51
private theorem box27654_4_gram49_checked : box27654_4_gram49.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram48_left = true :=
  Tree.checkToFrom_split_eq box27654_4_gram49_run box27654_4_gram49_left_eq box27654_4_gram49_right_eq box27654_4_gram50_checked box27654_4_gram51_checked

private def box27654_4_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram48_right.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_4_gram52_run0 : Option (Grid 12) := box27654_4_gram52_run0Rows.map Grid.ofRows
private theorem box27654_4_gram52_run0_eq : (box27654_4_gram48_right.bind (run row27654Orientation.signs 1 0x7210)) = box27654_4_gram52_run0 := by decide +kernel

private theorem box27654_4_gram52_run : box27654_4_gram48_right.bind (run row27654Orientation.signs 1 0x7210) = box27654_4_gram52_run0 :=
  box27654_4_gram52_run0_eq

def box27654_4_gram52 : Tree 12 := .close 1 0x7210
private theorem box27654_4_gram52_checked : box27654_4_gram52.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram48_right = true :=
  Tree.checkToFrom_close_eq box27654_4_gram52_run (by decide +kernel)

def box27654_4_gram48 : Tree 12 := .split 4 0x5341435054715071 0 7 (128822151481017) box27654_4_gram49 box27654_4_gram52
private theorem box27654_4_gram48_checked : box27654_4_gram48.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram46_right = true :=
  Tree.checkToFrom_split_eq box27654_4_gram48_run box27654_4_gram48_left_eq box27654_4_gram48_right_eq box27654_4_gram49_checked box27654_4_gram52_checked

def box27654_4_gram46 : Tree 12 := .split 0 0x0 1 7 (-115976762608485) box27654_4_gram47 box27654_4_gram48
private theorem box27654_4_gram46_checked : box27654_4_gram46.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram45_left = true :=
  Tree.checkToFrom_split_eq box27654_4_gram46_run box27654_4_gram46_left_eq box27654_4_gram46_right_eq box27654_4_gram47_checked box27654_4_gram48_checked

private def box27654_4_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram45_right.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_4_gram53_run0 : Option (Grid 12) := box27654_4_gram53_run0Rows.map Grid.ofRows
private theorem box27654_4_gram53_run0_eq : (box27654_4_gram45_right.bind (run row27654Orientation.signs 1 0x7210)) = box27654_4_gram53_run0 := by decide +kernel

private theorem box27654_4_gram53_run : box27654_4_gram45_right.bind (run row27654Orientation.signs 1 0x7210) = box27654_4_gram53_run0 :=
  box27654_4_gram53_run0_eq

def box27654_4_gram53 : Tree 12 := .close 1 0x7210
private theorem box27654_4_gram53_checked : box27654_4_gram53.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram45_right = true :=
  Tree.checkToFrom_close_eq box27654_4_gram53_run (by decide +kernel)

def box27654_4_gram45 : Tree 12 := .split 0 0x0 0 7 (145239488703138) box27654_4_gram46 box27654_4_gram53
private theorem box27654_4_gram45_checked : box27654_4_gram45.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram44_left = true :=
  Tree.checkToFrom_split_eq box27654_4_gram45_run box27654_4_gram45_left_eq box27654_4_gram45_right_eq box27654_4_gram46_checked box27654_4_gram53_checked

private theorem box27654_4_gram54_run : box27654_4_gram44_right.bind (run row27654Orientation.signs 0 0x0) = box27654_4_gram44_right :=
  run_from_zero row27654Orientation.signs 0 box27654_4_gram44_right

private def box27654_4_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram44_right 0 0 0 7 (159019938466036) false).map Grid.toRows)
private def box27654_4_gram54_left : Option (Grid 12) := box27654_4_gram54_leftRows.map Grid.ofRows
private theorem box27654_4_gram54_left_eq : splitChild? row27654Orientation.signs box27654_4_gram44_right 0 0 0 7 (159019938466036) false = box27654_4_gram54_left := by decide +kernel

private def box27654_4_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram44_right 0 0 0 7 (159019938466036) true).map Grid.toRows)
private def box27654_4_gram54_right : Option (Grid 12) := box27654_4_gram54_rightRows.map Grid.ofRows
private theorem box27654_4_gram54_right_eq : splitChild? row27654Orientation.signs box27654_4_gram44_right 0 0 0 7 (159019938466036) true = box27654_4_gram54_right := by decide +kernel

private theorem box27654_4_gram55_run : box27654_4_gram54_left.bind (run row27654Orientation.signs 0 0x0) = box27654_4_gram54_left :=
  run_from_zero row27654Orientation.signs 0 box27654_4_gram54_left

private def box27654_4_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram54_left 0 0 1 7 (-53771149104218) false).map Grid.toRows)
private def box27654_4_gram55_left : Option (Grid 12) := box27654_4_gram55_leftRows.map Grid.ofRows
private theorem box27654_4_gram55_left_eq : splitChild? row27654Orientation.signs box27654_4_gram54_left 0 0 1 7 (-53771149104218) false = box27654_4_gram55_left := by decide +kernel

private def box27654_4_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram54_left 0 0 1 7 (-53771149104218) true).map Grid.toRows)
private def box27654_4_gram55_right : Option (Grid 12) := box27654_4_gram55_rightRows.map Grid.ofRows
private theorem box27654_4_gram55_right_eq : splitChild? row27654Orientation.signs box27654_4_gram54_left 0 0 1 7 (-53771149104218) true = box27654_4_gram55_right := by decide +kernel

private theorem box27654_4_gram56_run : box27654_4_gram55_left.bind (run row27654Orientation.signs 0 0x0) = box27654_4_gram55_left :=
  run_from_zero row27654Orientation.signs 0 box27654_4_gram55_left

private def box27654_4_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram55_left 0 0 0 7 (135712376362466) false).map Grid.toRows)
private def box27654_4_gram56_left : Option (Grid 12) := box27654_4_gram56_leftRows.map Grid.ofRows
private theorem box27654_4_gram56_left_eq : splitChild? row27654Orientation.signs box27654_4_gram55_left 0 0 0 7 (135712376362466) false = box27654_4_gram56_left := by decide +kernel

private def box27654_4_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram55_left 0 0 0 7 (135712376362466) true).map Grid.toRows)
private def box27654_4_gram56_right : Option (Grid 12) := box27654_4_gram56_rightRows.map Grid.ofRows
private theorem box27654_4_gram56_right_eq : splitChild? row27654Orientation.signs box27654_4_gram55_left 0 0 0 7 (135712376362466) true = box27654_4_gram56_right := by decide +kernel

private theorem box27654_4_gram57_run : box27654_4_gram56_left.bind (run row27654Orientation.signs 0 0x0) = box27654_4_gram56_left :=
  run_from_zero row27654Orientation.signs 0 box27654_4_gram56_left

private def box27654_4_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram56_left 0 0 1 7 (-71704253692372) false).map Grid.toRows)
private def box27654_4_gram57_left : Option (Grid 12) := box27654_4_gram57_leftRows.map Grid.ofRows
private theorem box27654_4_gram57_left_eq : splitChild? row27654Orientation.signs box27654_4_gram56_left 0 0 1 7 (-71704253692372) false = box27654_4_gram57_left := by decide +kernel

private def box27654_4_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram56_left 0 0 1 7 (-71704253692372) true).map Grid.toRows)
private def box27654_4_gram57_right : Option (Grid 12) := box27654_4_gram57_rightRows.map Grid.ofRows
private theorem box27654_4_gram57_right_eq : splitChild? row27654Orientation.signs box27654_4_gram56_left 0 0 1 7 (-71704253692372) true = box27654_4_gram57_right := by decide +kernel

private def box27654_4_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram57_left.bind (run row27654Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27654_4_gram58_run0 : Option (Grid 12) := box27654_4_gram58_run0Rows.map Grid.ofRows
private theorem box27654_4_gram58_run0_eq : (box27654_4_gram57_left.bind (run row27654Orientation.signs 1 0x5471)) = box27654_4_gram58_run0 := by decide +kernel

private theorem box27654_4_gram58_run : box27654_4_gram57_left.bind (run row27654Orientation.signs 1 0x5471) = box27654_4_gram58_run0 :=
  box27654_4_gram58_run0_eq

private def box27654_4_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram58_run0 0 0 0 7 (124058595310681) false).map Grid.toRows)
private def box27654_4_gram58_left : Option (Grid 12) := box27654_4_gram58_leftRows.map Grid.ofRows
private theorem box27654_4_gram58_left_eq : splitChild? row27654Orientation.signs box27654_4_gram58_run0 0 0 0 7 (124058595310681) false = box27654_4_gram58_left := by decide +kernel

private def box27654_4_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram58_run0 0 0 0 7 (124058595310681) true).map Grid.toRows)
private def box27654_4_gram58_right : Option (Grid 12) := box27654_4_gram58_rightRows.map Grid.ofRows
private theorem box27654_4_gram58_right_eq : splitChild? row27654Orientation.signs box27654_4_gram58_run0 0 0 0 7 (124058595310681) true = box27654_4_gram58_right := by decide +kernel

private theorem box27654_4_gram59_run : box27654_4_gram58_left.bind (run row27654Orientation.signs 0 0x0) = box27654_4_gram58_left :=
  run_from_zero row27654Orientation.signs 0 box27654_4_gram58_left

private def box27654_4_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram58_left 0 0 1 7 (-80670805986449) false).map Grid.toRows)
private def box27654_4_gram59_left : Option (Grid 12) := box27654_4_gram59_leftRows.map Grid.ofRows
private theorem box27654_4_gram59_left_eq : splitChild? row27654Orientation.signs box27654_4_gram58_left 0 0 1 7 (-80670805986449) false = box27654_4_gram59_left := by decide +kernel

private def box27654_4_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram58_left 0 0 1 7 (-80670805986449) true).map Grid.toRows)
private def box27654_4_gram59_right : Option (Grid 12) := box27654_4_gram59_rightRows.map Grid.ofRows
private theorem box27654_4_gram59_right_eq : splitChild? row27654Orientation.signs box27654_4_gram58_left 0 0 1 7 (-80670805986449) true = box27654_4_gram59_right := by decide +kernel

private def box27654_4_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram59_left.bind (run row27654Orientation.signs 32 0xb983b382b352b590b2703250b940b930b310b0a950a9a095b175b98390539852b352a052b53285baa2959253a8b2b07132709540a295b1759053b3529832b53273415341435032509540b287547150718721b17021707310))).map Grid.toRows)
private def box27654_4_gram60_run0 : Option (Grid 12) := box27654_4_gram60_run0Rows.map Grid.ofRows
private theorem box27654_4_gram60_run0_eq : (box27654_4_gram59_left.bind (run row27654Orientation.signs 32 0xb983b382b352b590b2703250b940b930b310b0a950a9a095b175b98390539852b352a052b53285baa2959253a8b2b07132709540a295b1759053b3529832b53273415341435032509540b287547150718721b17021707310)) = box27654_4_gram60_run0 := by decide +kernel

private def box27654_4_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram60_run0.bind (run row27654Orientation.signs 12 0xb983b382b352b590b2703250b940b930b310b0a950a9a095))).map Grid.toRows)
private def box27654_4_gram60_run32 : Option (Grid 12) := box27654_4_gram60_run32Rows.map Grid.ofRows
private theorem box27654_4_gram60_run32_eq : (box27654_4_gram60_run0.bind (run row27654Orientation.signs 12 0xb983b382b352b590b2703250b940b930b310b0a950a9a095)) = box27654_4_gram60_run32 := by decide +kernel

private theorem box27654_4_gram60_run : box27654_4_gram59_left.bind (run row27654Orientation.signs 44 0xb983b382b352b590b2703250b940b930b310b0a950a9a095b175b98390539852b352a052b53285baa2959253a8b2b07132709540a295b1759053b3529832b53273415341435032509540b287547150718721b17021707310) = box27654_4_gram60_run32 :=
  run_from_eq row27654Orientation.signs 32 12 0xb983b382b352b590b2703250b940b930b310b0a950a9a095b175b98390539852b352a052b53285baa2959253a8b2b07132709540a295b1759053b3529832b53273415341435032509540b287547150718721b17021707310 box27654_4_gram60_run0_eq (box27654_4_gram60_run32_eq)

def box27654_4_gram60 : Tree 12 := .close 44 0xb983b382b352b590b2703250b940b930b310b0a950a9a095b175b98390539852b352a052b53285baa2959253a8b2b07132709540a295b1759053b3529832b53273415341435032509540b287547150718721b17021707310
private theorem box27654_4_gram60_checked : box27654_4_gram60.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram59_left = true :=
  Tree.checkToFrom_close_eq box27654_4_gram60_run (by decide +kernel)

private def box27654_4_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram59_right.bind (run row27654Orientation.signs 5 0x73414350b17454715071))).map Grid.toRows)
private def box27654_4_gram61_run0 : Option (Grid 12) := box27654_4_gram61_run0Rows.map Grid.ofRows
private theorem box27654_4_gram61_run0_eq : (box27654_4_gram59_right.bind (run row27654Orientation.signs 5 0x73414350b17454715071)) = box27654_4_gram61_run0 := by decide +kernel

private theorem box27654_4_gram61_run : box27654_4_gram59_right.bind (run row27654Orientation.signs 5 0x73414350b17454715071) = box27654_4_gram61_run0 :=
  box27654_4_gram61_run0_eq

private def box27654_4_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram61_run0 0 0 0 7 (118231704784788) false).map Grid.toRows)
private def box27654_4_gram61_left : Option (Grid 12) := box27654_4_gram61_leftRows.map Grid.ofRows
private theorem box27654_4_gram61_left_eq : splitChild? row27654Orientation.signs box27654_4_gram61_run0 0 0 0 7 (118231704784788) false = box27654_4_gram61_left := by decide +kernel

private def box27654_4_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram61_run0 0 0 0 7 (118231704784788) true).map Grid.toRows)
private def box27654_4_gram61_right : Option (Grid 12) := box27654_4_gram61_rightRows.map Grid.ofRows
private theorem box27654_4_gram61_right_eq : splitChild? row27654Orientation.signs box27654_4_gram61_run0 0 0 0 7 (118231704784788) true = box27654_4_gram61_right := by decide +kernel

private theorem box27654_4_gram62_run : box27654_4_gram61_left.bind (run row27654Orientation.signs 0 0x0) = box27654_4_gram61_left :=
  run_from_zero row27654Orientation.signs 0 box27654_4_gram61_left

private def box27654_4_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram61_left 0 0 1 7 (-76187529839411) false).map Grid.toRows)
private def box27654_4_gram62_left : Option (Grid 12) := box27654_4_gram62_leftRows.map Grid.ofRows
private theorem box27654_4_gram62_left_eq : splitChild? row27654Orientation.signs box27654_4_gram61_left 0 0 1 7 (-76187529839411) false = box27654_4_gram62_left := by decide +kernel

private def box27654_4_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram61_left 0 0 1 7 (-76187529839411) true).map Grid.toRows)
private def box27654_4_gram62_right : Option (Grid 12) := box27654_4_gram62_rightRows.map Grid.ofRows
private theorem box27654_4_gram62_right_eq : splitChild? row27654Orientation.signs box27654_4_gram61_left 0 0 1 7 (-76187529839411) true = box27654_4_gram62_right := by decide +kernel

private def box27654_4_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram62_left.bind (run row27654Orientation.signs 29 0xa095a0b4b0848493b072a052805285328432b2819871437150717341534142502150974095409140431050744071974187213270b17021707310))).map Grid.toRows)
private def box27654_4_gram63_run0 : Option (Grid 12) := box27654_4_gram63_run0Rows.map Grid.ofRows
private theorem box27654_4_gram63_run0_eq : (box27654_4_gram62_left.bind (run row27654Orientation.signs 29 0xa095a0b4b0848493b072a052805285328432b2819871437150717341534142502150974095409140431050744071974187213270b17021707310)) = box27654_4_gram63_run0 := by decide +kernel

private theorem box27654_4_gram63_run : box27654_4_gram62_left.bind (run row27654Orientation.signs 29 0xa095a0b4b0848493b072a052805285328432b2819871437150717341534142502150974095409140431050744071974187213270b17021707310) = box27654_4_gram63_run0 :=
  box27654_4_gram63_run0_eq

def box27654_4_gram63 : Tree 12 := .close 29 0xa095a0b4b0848493b072a052805285328432b2819871437150717341534142502150974095409140431050744071974187213270b17021707310
private theorem box27654_4_gram63_checked : box27654_4_gram63.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram62_left = true :=
  Tree.checkToFrom_close_eq box27654_4_gram63_run (by decide +kernel)

private def box27654_4_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram62_right.bind (run row27654Orientation.signs 14 0x80b4b0748493b0739832843280324371407192703270974097307310))).map Grid.toRows)
private def box27654_4_gram64_run0 : Option (Grid 12) := box27654_4_gram64_run0Rows.map Grid.ofRows
private theorem box27654_4_gram64_run0_eq : (box27654_4_gram62_right.bind (run row27654Orientation.signs 14 0x80b4b0748493b0739832843280324371407192703270974097307310)) = box27654_4_gram64_run0 := by decide +kernel

private theorem box27654_4_gram64_run : box27654_4_gram62_right.bind (run row27654Orientation.signs 14 0x80b4b0748493b0739832843280324371407192703270974097307310) = box27654_4_gram64_run0 :=
  box27654_4_gram64_run0_eq

def box27654_4_gram64 : Tree 12 := .close 14 0x80b4b0748493b0739832843280324371407192703270974097307310
private theorem box27654_4_gram64_checked : box27654_4_gram64.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram62_right = true :=
  Tree.checkToFrom_close_eq box27654_4_gram64_run (by decide +kernel)

def box27654_4_gram62 : Tree 12 := .split 0 0x0 1 7 (-76187529839411) box27654_4_gram63 box27654_4_gram64
private theorem box27654_4_gram62_checked : box27654_4_gram62.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram61_left = true :=
  Tree.checkToFrom_split_eq box27654_4_gram62_run box27654_4_gram62_left_eq box27654_4_gram62_right_eq box27654_4_gram63_checked box27654_4_gram64_checked

private def box27654_4_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram61_right.bind (run row27654Orientation.signs 30 0xb9839852b352a052954085ba9053a8b2a2959253b53253413270435095409053b3527341534143509540b287b281b071507187213270b17021707310))).map Grid.toRows)
private def box27654_4_gram65_run0 : Option (Grid 12) := box27654_4_gram65_run0Rows.map Grid.ofRows
private theorem box27654_4_gram65_run0_eq : (box27654_4_gram61_right.bind (run row27654Orientation.signs 30 0xb9839852b352a052954085ba9053a8b2a2959253b53253413270435095409053b3527341534143509540b287b281b071507187213270b17021707310)) = box27654_4_gram65_run0 := by decide +kernel

private theorem box27654_4_gram65_run : box27654_4_gram61_right.bind (run row27654Orientation.signs 30 0xb9839852b352a052954085ba9053a8b2a2959253b53253413270435095409053b3527341534143509540b287b281b071507187213270b17021707310) = box27654_4_gram65_run0 :=
  box27654_4_gram65_run0_eq

private def box27654_4_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram65_run0 0 0 1 7 (-76187529839411) false).map Grid.toRows)
private def box27654_4_gram65_left : Option (Grid 12) := box27654_4_gram65_leftRows.map Grid.ofRows
private theorem box27654_4_gram65_left_eq : splitChild? row27654Orientation.signs box27654_4_gram65_run0 0 0 1 7 (-76187529839411) false = box27654_4_gram65_left := by decide +kernel

private def box27654_4_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram65_run0 0 0 1 7 (-76187529839411) true).map Grid.toRows)
private def box27654_4_gram65_right : Option (Grid 12) := box27654_4_gram65_rightRows.map Grid.ofRows
private theorem box27654_4_gram65_right_eq : splitChild? row27654Orientation.signs box27654_4_gram65_run0 0 0 1 7 (-76187529839411) true = box27654_4_gram65_right := by decide +kernel

private def box27654_4_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram65_left.bind (run row27654Orientation.signs 16 0xb094b9839053b382b352b541b9a0b2703270b170b0a9a095b071507173417310))).map Grid.toRows)
private def box27654_4_gram66_run0 : Option (Grid 12) := box27654_4_gram66_run0Rows.map Grid.ofRows
private theorem box27654_4_gram66_run0_eq : (box27654_4_gram65_left.bind (run row27654Orientation.signs 16 0xb094b9839053b382b352b541b9a0b2703270b170b0a9a095b071507173417310)) = box27654_4_gram66_run0 := by decide +kernel

private theorem box27654_4_gram66_run : box27654_4_gram65_left.bind (run row27654Orientation.signs 16 0xb094b9839053b382b352b541b9a0b2703270b170b0a9a095b071507173417310) = box27654_4_gram66_run0 :=
  box27654_4_gram66_run0_eq

def box27654_4_gram66 : Tree 12 := .close 16 0xb094b9839053b382b352b541b9a0b2703270b170b0a9a095b071507173417310
private theorem box27654_4_gram66_checked : box27654_4_gram66.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram65_left = true :=
  Tree.checkToFrom_close_eq box27654_4_gram66_run (by decide +kernel)

private def box27654_4_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram65_right.bind (run row27654Orientation.signs 24 0xb094b983b9539053b3829852b352b281b5715341b2703270b1709250b5409540b0a9a095b17490535471437150717341))).map Grid.toRows)
private def box27654_4_gram67_run0 : Option (Grid 12) := box27654_4_gram67_run0Rows.map Grid.ofRows
private theorem box27654_4_gram67_run0_eq : (box27654_4_gram65_right.bind (run row27654Orientation.signs 24 0xb094b983b9539053b3829852b352b281b5715341b2703270b1709250b5409540b0a9a095b17490535471437150717341)) = box27654_4_gram67_run0 := by decide +kernel

private theorem box27654_4_gram67_run : box27654_4_gram65_right.bind (run row27654Orientation.signs 24 0xb094b983b9539053b3829852b352b281b5715341b2703270b1709250b5409540b0a9a095b17490535471437150717341) = box27654_4_gram67_run0 :=
  box27654_4_gram67_run0_eq

def box27654_4_gram67 : Tree 12 := .close 24 0xb094b983b9539053b3829852b352b281b5715341b2703270b1709250b5409540b0a9a095b17490535471437150717341
private theorem box27654_4_gram67_checked : box27654_4_gram67.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram65_right = true :=
  Tree.checkToFrom_close_eq box27654_4_gram67_run (by decide +kernel)

def box27654_4_gram65 : Tree 12 := .split 30 0xb9839852b352a052954085ba9053a8b2a2959253b53253413270435095409053b3527341534143509540b287b281b071507187213270b17021707310 1 7 (-76187529839411) box27654_4_gram66 box27654_4_gram67
private theorem box27654_4_gram65_checked : box27654_4_gram65.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram61_right = true :=
  Tree.checkToFrom_split_eq box27654_4_gram65_run box27654_4_gram65_left_eq box27654_4_gram65_right_eq box27654_4_gram66_checked box27654_4_gram67_checked

def box27654_4_gram61 : Tree 12 := .split 5 0x73414350b17454715071 0 7 (118231704784788) box27654_4_gram62 box27654_4_gram65
private theorem box27654_4_gram61_checked : box27654_4_gram61.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram59_right = true :=
  Tree.checkToFrom_split_eq box27654_4_gram61_run box27654_4_gram61_left_eq box27654_4_gram61_right_eq box27654_4_gram62_checked box27654_4_gram65_checked

def box27654_4_gram59 : Tree 12 := .split 0 0x0 1 7 (-80670805986449) box27654_4_gram60 box27654_4_gram61
private theorem box27654_4_gram59_checked : box27654_4_gram59.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram58_left = true :=
  Tree.checkToFrom_split_eq box27654_4_gram59_run box27654_4_gram59_left_eq box27654_4_gram59_right_eq box27654_4_gram60_checked box27654_4_gram61_checked

private def box27654_4_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram58_right.bind (run row27654Orientation.signs 8 0x43509540b2875071b170217073207310))).map Grid.toRows)
private def box27654_4_gram68_run0 : Option (Grid 12) := box27654_4_gram68_run0Rows.map Grid.ofRows
private theorem box27654_4_gram68_run0_eq : (box27654_4_gram58_right.bind (run row27654Orientation.signs 8 0x43509540b2875071b170217073207310)) = box27654_4_gram68_run0 := by decide +kernel

private theorem box27654_4_gram68_run : box27654_4_gram58_right.bind (run row27654Orientation.signs 8 0x43509540b2875071b170217073207310) = box27654_4_gram68_run0 :=
  box27654_4_gram68_run0_eq

private def box27654_4_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram68_run0 0 0 1 7 (-80670805986449) false).map Grid.toRows)
private def box27654_4_gram68_left : Option (Grid 12) := box27654_4_gram68_leftRows.map Grid.ofRows
private theorem box27654_4_gram68_left_eq : splitChild? row27654Orientation.signs box27654_4_gram68_run0 0 0 1 7 (-80670805986449) false = box27654_4_gram68_left := by decide +kernel

private def box27654_4_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram68_run0 0 0 1 7 (-80670805986449) true).map Grid.toRows)
private def box27654_4_gram68_right : Option (Grid 12) := box27654_4_gram68_rightRows.map Grid.ofRows
private theorem box27654_4_gram68_right_eq : splitChild? row27654Orientation.signs box27654_4_gram68_run0 0 0 1 7 (-80670805986449) true = box27654_4_gram68_right := by decide +kernel

private def box27654_4_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram68_left.bind (run row27654Orientation.signs 20 0xa095a0b49053b072b281a45153419540b1759053a152b53254714371507140713270b17021707310))).map Grid.toRows)
private def box27654_4_gram69_run0 : Option (Grid 12) := box27654_4_gram69_run0Rows.map Grid.ofRows
private theorem box27654_4_gram69_run0_eq : (box27654_4_gram68_left.bind (run row27654Orientation.signs 20 0xa095a0b49053b072b281a45153419540b1759053a152b53254714371507140713270b17021707310)) = box27654_4_gram69_run0 := by decide +kernel

private theorem box27654_4_gram69_run : box27654_4_gram68_left.bind (run row27654Orientation.signs 20 0xa095a0b49053b072b281a45153419540b1759053a152b53254714371507140713270b17021707310) = box27654_4_gram69_run0 :=
  box27654_4_gram69_run0_eq

def box27654_4_gram69 : Tree 12 := .close 20 0xa095a0b49053b072b281a45153419540b1759053a152b53254714371507140713270b17021707310
private theorem box27654_4_gram69_checked : box27654_4_gram69.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram68_left = true :=
  Tree.checkToFrom_close_eq box27654_4_gram69_run (by decide +kernel)

private def box27654_4_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram68_right.bind (run row27654Orientation.signs 32 0x985385b2b281b571854198b084b0b270b170b940b540b930b310b0a9a095b9839852b352a052b53285329540a2959053b07284328032b28153419250425032509540b174547143715071))).map Grid.toRows)
private def box27654_4_gram70_run0 : Option (Grid 12) := box27654_4_gram70_run0Rows.map Grid.ofRows
private theorem box27654_4_gram70_run0_eq : (box27654_4_gram68_right.bind (run row27654Orientation.signs 32 0x985385b2b281b571854198b084b0b270b170b940b540b930b310b0a9a095b9839852b352a052b53285329540a2959053b07284328032b28153419250425032509540b174547143715071)) = box27654_4_gram70_run0 := by decide +kernel

private def box27654_4_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram70_run0.bind (run row27654Orientation.signs 5 0x985385b2b281b5718541))).map Grid.toRows)
private def box27654_4_gram70_run32 : Option (Grid 12) := box27654_4_gram70_run32Rows.map Grid.ofRows
private theorem box27654_4_gram70_run32_eq : (box27654_4_gram70_run0.bind (run row27654Orientation.signs 5 0x985385b2b281b5718541)) = box27654_4_gram70_run32 := by decide +kernel

private theorem box27654_4_gram70_run : box27654_4_gram68_right.bind (run row27654Orientation.signs 37 0x985385b2b281b571854198b084b0b270b170b940b540b930b310b0a9a095b9839852b352a052b53285329540a2959053b07284328032b28153419250425032509540b174547143715071) = box27654_4_gram70_run32 :=
  run_from_eq row27654Orientation.signs 32 5 0x985385b2b281b571854198b084b0b270b170b940b540b930b310b0a9a095b9839852b352a052b53285329540a2959053b07284328032b28153419250425032509540b174547143715071 box27654_4_gram70_run0_eq (box27654_4_gram70_run32_eq)

def box27654_4_gram70 : Tree 12 := .close 37 0x985385b2b281b571854198b084b0b270b170b940b540b930b310b0a9a095b9839852b352a052b53285329540a2959053b07284328032b28153419250425032509540b174547143715071
private theorem box27654_4_gram70_checked : box27654_4_gram70.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram68_right = true :=
  Tree.checkToFrom_close_eq box27654_4_gram70_run (by decide +kernel)

def box27654_4_gram68 : Tree 12 := .split 8 0x43509540b2875071b170217073207310 1 7 (-80670805986449) box27654_4_gram69 box27654_4_gram70
private theorem box27654_4_gram68_checked : box27654_4_gram68.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram58_right = true :=
  Tree.checkToFrom_split_eq box27654_4_gram68_run box27654_4_gram68_left_eq box27654_4_gram68_right_eq box27654_4_gram69_checked box27654_4_gram70_checked

def box27654_4_gram58 : Tree 12 := .split 1 0x5471 0 7 (124058595310681) box27654_4_gram59 box27654_4_gram68
private theorem box27654_4_gram58_checked : box27654_4_gram58.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram57_left = true :=
  Tree.checkToFrom_split_eq box27654_4_gram58_run box27654_4_gram58_left_eq box27654_4_gram58_right_eq box27654_4_gram59_checked box27654_4_gram68_checked

private def box27654_4_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram57_right.bind (run row27654Orientation.signs 3 0xb17454717351))).map Grid.toRows)
private def box27654_4_gram71_run0 : Option (Grid 12) := box27654_4_gram71_run0Rows.map Grid.ofRows
private theorem box27654_4_gram71_run0_eq : (box27654_4_gram57_right.bind (run row27654Orientation.signs 3 0xb17454717351)) = box27654_4_gram71_run0 := by decide +kernel

private theorem box27654_4_gram71_run : box27654_4_gram57_right.bind (run row27654Orientation.signs 3 0xb17454717351) = box27654_4_gram71_run0 :=
  box27654_4_gram71_run0_eq

private def box27654_4_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram71_run0 0 0 0 7 (124058595310681) false).map Grid.toRows)
private def box27654_4_gram71_left : Option (Grid 12) := box27654_4_gram71_leftRows.map Grid.ofRows
private theorem box27654_4_gram71_left_eq : splitChild? row27654Orientation.signs box27654_4_gram71_run0 0 0 0 7 (124058595310681) false = box27654_4_gram71_left := by decide +kernel

private def box27654_4_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram71_run0 0 0 0 7 (124058595310681) true).map Grid.toRows)
private def box27654_4_gram71_right : Option (Grid 12) := box27654_4_gram71_rightRows.map Grid.ofRows
private theorem box27654_4_gram71_right_eq : splitChild? row27654Orientation.signs box27654_4_gram71_run0 0 0 0 7 (124058595310681) true = box27654_4_gram71_right := by decide +kernel

private theorem box27654_4_gram72_run : box27654_4_gram71_left.bind (run row27654Orientation.signs 0 0x0) = box27654_4_gram71_left :=
  run_from_zero row27654Orientation.signs 0 box27654_4_gram71_left

private def box27654_4_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram71_left 0 0 1 7 (-62737701398295) false).map Grid.toRows)
private def box27654_4_gram72_left : Option (Grid 12) := box27654_4_gram72_leftRows.map Grid.ofRows
private theorem box27654_4_gram72_left_eq : splitChild? row27654Orientation.signs box27654_4_gram71_left 0 0 1 7 (-62737701398295) false = box27654_4_gram72_left := by decide +kernel

private def box27654_4_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram71_left 0 0 1 7 (-62737701398295) true).map Grid.toRows)
private def box27654_4_gram72_right : Option (Grid 12) := box27654_4_gram72_rightRows.map Grid.ofRows
private theorem box27654_4_gram72_right_eq : splitChild? row27654Orientation.signs box27654_4_gram71_left 0 0 1 7 (-62737701398295) true = box27654_4_gram72_right := by decide +kernel

private def box27654_4_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram72_left.bind (run row27654Orientation.signs 2 0x43505071))).map Grid.toRows)
private def box27654_4_gram73_run0 : Option (Grid 12) := box27654_4_gram73_run0Rows.map Grid.ofRows
private theorem box27654_4_gram73_run0_eq : (box27654_4_gram72_left.bind (run row27654Orientation.signs 2 0x43505071)) = box27654_4_gram73_run0 := by decide +kernel

private theorem box27654_4_gram73_run : box27654_4_gram72_left.bind (run row27654Orientation.signs 2 0x43505071) = box27654_4_gram73_run0 :=
  box27654_4_gram73_run0_eq

private def box27654_4_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram73_run0 0 0 0 7 (118231704784788) false).map Grid.toRows)
private def box27654_4_gram73_left : Option (Grid 12) := box27654_4_gram73_leftRows.map Grid.ofRows
private theorem box27654_4_gram73_left_eq : splitChild? row27654Orientation.signs box27654_4_gram73_run0 0 0 0 7 (118231704784788) false = box27654_4_gram73_left := by decide +kernel

private def box27654_4_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram73_run0 0 0 0 7 (118231704784788) true).map Grid.toRows)
private def box27654_4_gram73_right : Option (Grid 12) := box27654_4_gram73_rightRows.map Grid.ofRows
private theorem box27654_4_gram73_right_eq : splitChild? row27654Orientation.signs box27654_4_gram73_run0 0 0 0 7 (118231704784788) true = box27654_4_gram73_right := by decide +kernel

private def box27654_4_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram73_left.bind (run row27654Orientation.signs 13 0x80b4b0748493b073983284328032437140719270327097307310))).map Grid.toRows)
private def box27654_4_gram74_run0 : Option (Grid 12) := box27654_4_gram74_run0Rows.map Grid.ofRows
private theorem box27654_4_gram74_run0_eq : (box27654_4_gram73_left.bind (run row27654Orientation.signs 13 0x80b4b0748493b073983284328032437140719270327097307310)) = box27654_4_gram74_run0 := by decide +kernel

private theorem box27654_4_gram74_run : box27654_4_gram73_left.bind (run row27654Orientation.signs 13 0x80b4b0748493b073983284328032437140719270327097307310) = box27654_4_gram74_run0 :=
  box27654_4_gram74_run0_eq

def box27654_4_gram74 : Tree 12 := .close 13 0x80b4b0748493b073983284328032437140719270327097307310
private theorem box27654_4_gram74_checked : box27654_4_gram74.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram73_left = true :=
  Tree.checkToFrom_close_eq box27654_4_gram74_run (by decide +kernel)

private def box27654_4_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram73_right.bind (run row27654Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27654_4_gram75_run0 : Option (Grid 12) := box27654_4_gram75_run0Rows.map Grid.ofRows
private theorem box27654_4_gram75_run0_eq : (box27654_4_gram73_right.bind (run row27654Orientation.signs 1 0x7320)) = box27654_4_gram75_run0 := by decide +kernel

private theorem box27654_4_gram75_run : box27654_4_gram73_right.bind (run row27654Orientation.signs 1 0x7320) = box27654_4_gram75_run0 :=
  box27654_4_gram75_run0_eq

private def box27654_4_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram75_run0 0 0 1 7 (-67220977545334) false).map Grid.toRows)
private def box27654_4_gram75_left : Option (Grid 12) := box27654_4_gram75_leftRows.map Grid.ofRows
private theorem box27654_4_gram75_left_eq : splitChild? row27654Orientation.signs box27654_4_gram75_run0 0 0 1 7 (-67220977545334) false = box27654_4_gram75_left := by decide +kernel

private def box27654_4_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram75_run0 0 0 1 7 (-67220977545334) true).map Grid.toRows)
private def box27654_4_gram75_right : Option (Grid 12) := box27654_4_gram75_rightRows.map Grid.ofRows
private theorem box27654_4_gram75_right_eq : splitChild? row27654Orientation.signs box27654_4_gram75_run0 0 0 1 7 (-67220977545334) true = box27654_4_gram75_right := by decide +kernel

private def box27654_4_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram75_left.bind (run row27654Orientation.signs 21 0xa095a0b4b08484939852a052843280214270217043509250425032502150954043105074b07150714071))).map Grid.toRows)
private def box27654_4_gram76_run0 : Option (Grid 12) := box27654_4_gram76_run0Rows.map Grid.ofRows
private theorem box27654_4_gram76_run0_eq : (box27654_4_gram75_left.bind (run row27654Orientation.signs 21 0xa095a0b4b08484939852a052843280214270217043509250425032502150954043105074b07150714071)) = box27654_4_gram76_run0 := by decide +kernel

private theorem box27654_4_gram76_run : box27654_4_gram75_left.bind (run row27654Orientation.signs 21 0xa095a0b4b08484939852a052843280214270217043509250425032502150954043105074b07150714071) = box27654_4_gram76_run0 :=
  box27654_4_gram76_run0_eq

def box27654_4_gram76 : Tree 12 := .close 21 0xa095a0b4b08484939852a052843280214270217043509250425032502150954043105074b07150714071
private theorem box27654_4_gram76_checked : box27654_4_gram76.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram75_left = true :=
  Tree.checkToFrom_close_eq box27654_4_gram76_run (by decide +kernel)

private def box27654_4_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram75_right.bind (run row27654Orientation.signs 13 0x80b4b0748493b073983284328032437140719270327097307310))).map Grid.toRows)
private def box27654_4_gram77_run0 : Option (Grid 12) := box27654_4_gram77_run0Rows.map Grid.ofRows
private theorem box27654_4_gram77_run0_eq : (box27654_4_gram75_right.bind (run row27654Orientation.signs 13 0x80b4b0748493b073983284328032437140719270327097307310)) = box27654_4_gram77_run0 := by decide +kernel

private theorem box27654_4_gram77_run : box27654_4_gram75_right.bind (run row27654Orientation.signs 13 0x80b4b0748493b073983284328032437140719270327097307310) = box27654_4_gram77_run0 :=
  box27654_4_gram77_run0_eq

def box27654_4_gram77 : Tree 12 := .close 13 0x80b4b0748493b073983284328032437140719270327097307310
private theorem box27654_4_gram77_checked : box27654_4_gram77.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram75_right = true :=
  Tree.checkToFrom_close_eq box27654_4_gram77_run (by decide +kernel)

def box27654_4_gram75 : Tree 12 := .split 1 0x7320 1 7 (-67220977545334) box27654_4_gram76 box27654_4_gram77
private theorem box27654_4_gram75_checked : box27654_4_gram75.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram73_right = true :=
  Tree.checkToFrom_split_eq box27654_4_gram75_run box27654_4_gram75_left_eq box27654_4_gram75_right_eq box27654_4_gram76_checked box27654_4_gram77_checked

def box27654_4_gram73 : Tree 12 := .split 2 0x43505071 0 7 (118231704784788) box27654_4_gram74 box27654_4_gram75
private theorem box27654_4_gram73_checked : box27654_4_gram73.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram72_left = true :=
  Tree.checkToFrom_split_eq box27654_4_gram73_run box27654_4_gram73_left_eq box27654_4_gram73_right_eq box27654_4_gram74_checked box27654_4_gram75_checked

private def box27654_4_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram72_right.bind (run row27654Orientation.signs 2 0x71545471))).map Grid.toRows)
private def box27654_4_gram78_run0 : Option (Grid 12) := box27654_4_gram78_run0Rows.map Grid.ofRows
private theorem box27654_4_gram78_run0_eq : (box27654_4_gram72_right.bind (run row27654Orientation.signs 2 0x71545471)) = box27654_4_gram78_run0 := by decide +kernel

private theorem box27654_4_gram78_run : box27654_4_gram72_right.bind (run row27654Orientation.signs 2 0x71545471) = box27654_4_gram78_run0 :=
  box27654_4_gram78_run0_eq

def box27654_4_gram78 : Tree 12 := .close 2 0x71545471
private theorem box27654_4_gram78_checked : box27654_4_gram78.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram72_right = true :=
  Tree.checkToFrom_close_eq box27654_4_gram78_run (by decide +kernel)

def box27654_4_gram72 : Tree 12 := .split 0 0x0 1 7 (-62737701398295) box27654_4_gram73 box27654_4_gram78
private theorem box27654_4_gram72_checked : box27654_4_gram72.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram71_left = true :=
  Tree.checkToFrom_split_eq box27654_4_gram72_run box27654_4_gram72_left_eq box27654_4_gram72_right_eq box27654_4_gram73_checked box27654_4_gram78_checked

private def box27654_4_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram71_right.bind (run row27654Orientation.signs 3 0x9540b0745071))).map Grid.toRows)
private def box27654_4_gram79_run0 : Option (Grid 12) := box27654_4_gram79_run0Rows.map Grid.ofRows
private theorem box27654_4_gram79_run0_eq : (box27654_4_gram71_right.bind (run row27654Orientation.signs 3 0x9540b0745071)) = box27654_4_gram79_run0 := by decide +kernel

private theorem box27654_4_gram79_run : box27654_4_gram71_right.bind (run row27654Orientation.signs 3 0x9540b0745071) = box27654_4_gram79_run0 :=
  box27654_4_gram79_run0_eq

private def box27654_4_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram79_run0 0 0 1 7 (-62737701398295) false).map Grid.toRows)
private def box27654_4_gram79_left : Option (Grid 12) := box27654_4_gram79_leftRows.map Grid.ofRows
private theorem box27654_4_gram79_left_eq : splitChild? row27654Orientation.signs box27654_4_gram79_run0 0 0 1 7 (-62737701398295) false = box27654_4_gram79_left := by decide +kernel

private def box27654_4_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram79_run0 0 0 1 7 (-62737701398295) true).map Grid.toRows)
private def box27654_4_gram79_right : Option (Grid 12) := box27654_4_gram79_rightRows.map Grid.ofRows
private theorem box27654_4_gram79_right_eq : splitChild? row27654Orientation.signs box27654_4_gram79_run0 0 0 1 7 (-62737701398295) true = box27654_4_gram79_right := by decide +kernel

private def box27654_4_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram79_left.bind (run row27654Orientation.signs 32 0x90b4b0a4b983b3829852b352b281b571a45121b0b9a0a490b270b170a150b540b0a9a095a475b983925390539852a05295402130a29592539053b35285323250b5409540b287905354715071))).map Grid.toRows)
private def box27654_4_gram80_run0 : Option (Grid 12) := box27654_4_gram80_run0Rows.map Grid.ofRows
private theorem box27654_4_gram80_run0_eq : (box27654_4_gram79_left.bind (run row27654Orientation.signs 32 0x90b4b0a4b983b3829852b352b281b571a45121b0b9a0a490b270b170a150b540b0a9a095a475b983925390539852a05295402130a29592539053b35285323250b5409540b287905354715071)) = box27654_4_gram80_run0 := by decide +kernel

private def box27654_4_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram80_run0.bind (run row27654Orientation.signs 6 0x90b4b0a4b983b3829852b352))).map Grid.toRows)
private def box27654_4_gram80_run32 : Option (Grid 12) := box27654_4_gram80_run32Rows.map Grid.ofRows
private theorem box27654_4_gram80_run32_eq : (box27654_4_gram80_run0.bind (run row27654Orientation.signs 6 0x90b4b0a4b983b3829852b352)) = box27654_4_gram80_run32 := by decide +kernel

private theorem box27654_4_gram80_run : box27654_4_gram79_left.bind (run row27654Orientation.signs 38 0x90b4b0a4b983b3829852b352b281b571a45121b0b9a0a490b270b170a150b540b0a9a095a475b983925390539852a05295402130a29592539053b35285323250b5409540b287905354715071) = box27654_4_gram80_run32 :=
  run_from_eq row27654Orientation.signs 32 6 0x90b4b0a4b983b3829852b352b281b571a45121b0b9a0a490b270b170a150b540b0a9a095a475b983925390539852a05295402130a29592539053b35285323250b5409540b287905354715071 box27654_4_gram80_run0_eq (box27654_4_gram80_run32_eq)

def box27654_4_gram80 : Tree 12 := .close 38 0x90b4b0a4b983b3829852b352b281b571a45121b0b9a0a490b270b170a150b540b0a9a095a475b983925390539852a05295402130a29592539053b35285323250b5409540b287905354715071
private theorem box27654_4_gram80_checked : box27654_4_gram80.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram79_left = true :=
  Tree.checkToFrom_close_eq box27654_4_gram80_run (by decide +kernel)

private def box27654_4_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram79_right.bind (run row27654Orientation.signs 2 0x71545471))).map Grid.toRows)
private def box27654_4_gram81_run0 : Option (Grid 12) := box27654_4_gram81_run0Rows.map Grid.ofRows
private theorem box27654_4_gram81_run0_eq : (box27654_4_gram79_right.bind (run row27654Orientation.signs 2 0x71545471)) = box27654_4_gram81_run0 := by decide +kernel

private theorem box27654_4_gram81_run : box27654_4_gram79_right.bind (run row27654Orientation.signs 2 0x71545471) = box27654_4_gram81_run0 :=
  box27654_4_gram81_run0_eq

def box27654_4_gram81 : Tree 12 := .close 2 0x71545471
private theorem box27654_4_gram81_checked : box27654_4_gram81.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram79_right = true :=
  Tree.checkToFrom_close_eq box27654_4_gram81_run (by decide +kernel)

def box27654_4_gram79 : Tree 12 := .split 3 0x9540b0745071 1 7 (-62737701398295) box27654_4_gram80 box27654_4_gram81
private theorem box27654_4_gram79_checked : box27654_4_gram79.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram71_right = true :=
  Tree.checkToFrom_split_eq box27654_4_gram79_run box27654_4_gram79_left_eq box27654_4_gram79_right_eq box27654_4_gram80_checked box27654_4_gram81_checked

def box27654_4_gram71 : Tree 12 := .split 3 0xb17454717351 0 7 (124058595310681) box27654_4_gram72 box27654_4_gram79
private theorem box27654_4_gram71_checked : box27654_4_gram71.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram57_right = true :=
  Tree.checkToFrom_split_eq box27654_4_gram71_run box27654_4_gram71_left_eq box27654_4_gram71_right_eq box27654_4_gram72_checked box27654_4_gram79_checked

def box27654_4_gram57 : Tree 12 := .split 0 0x0 1 7 (-71704253692372) box27654_4_gram58 box27654_4_gram71
private theorem box27654_4_gram57_checked : box27654_4_gram57.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram56_left = true :=
  Tree.checkToFrom_split_eq box27654_4_gram57_run box27654_4_gram57_left_eq box27654_4_gram57_right_eq box27654_4_gram58_checked box27654_4_gram71_checked

private def box27654_4_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram56_right.bind (run row27654Orientation.signs 1 0xb074))).map Grid.toRows)
private def box27654_4_gram82_run0 : Option (Grid 12) := box27654_4_gram82_run0Rows.map Grid.ofRows
private theorem box27654_4_gram82_run0_eq : (box27654_4_gram56_right.bind (run row27654Orientation.signs 1 0xb074)) = box27654_4_gram82_run0 := by decide +kernel

private theorem box27654_4_gram82_run : box27654_4_gram56_right.bind (run row27654Orientation.signs 1 0xb074) = box27654_4_gram82_run0 :=
  box27654_4_gram82_run0_eq

private def box27654_4_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram82_run0 0 0 1 7 (-71704253692372) false).map Grid.toRows)
private def box27654_4_gram82_left : Option (Grid 12) := box27654_4_gram82_leftRows.map Grid.ofRows
private theorem box27654_4_gram82_left_eq : splitChild? row27654Orientation.signs box27654_4_gram82_run0 0 0 1 7 (-71704253692372) false = box27654_4_gram82_left := by decide +kernel

private def box27654_4_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_4_gram82_run0 0 0 1 7 (-71704253692372) true).map Grid.toRows)
private def box27654_4_gram82_right : Option (Grid 12) := box27654_4_gram82_rightRows.map Grid.ofRows
private theorem box27654_4_gram82_right_eq : splitChild? row27654Orientation.signs box27654_4_gram82_run0 0 0 1 7 (-71704253692372) true = box27654_4_gram82_right := by decide +kernel

private def box27654_4_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram82_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_4_gram83_run0 : Option (Grid 12) := box27654_4_gram83_run0Rows.map Grid.ofRows
private theorem box27654_4_gram83_run0_eq : (box27654_4_gram82_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_4_gram83_run0 := by decide +kernel

private theorem box27654_4_gram83_run : box27654_4_gram82_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_4_gram83_run0 :=
  box27654_4_gram83_run0_eq

def box27654_4_gram83 : Tree 12 := .close 1 0x7210
private theorem box27654_4_gram83_checked : box27654_4_gram83.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram82_left = true :=
  Tree.checkToFrom_close_eq box27654_4_gram83_run (by decide +kernel)

private def box27654_4_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram82_right.bind (run row27654Orientation.signs 10 0x10baa0959053a0529540a2959053954054715071))).map Grid.toRows)
private def box27654_4_gram84_run0 : Option (Grid 12) := box27654_4_gram84_run0Rows.map Grid.ofRows
private theorem box27654_4_gram84_run0_eq : (box27654_4_gram82_right.bind (run row27654Orientation.signs 10 0x10baa0959053a0529540a2959053954054715071)) = box27654_4_gram84_run0 := by decide +kernel

private theorem box27654_4_gram84_run : box27654_4_gram82_right.bind (run row27654Orientation.signs 10 0x10baa0959053a0529540a2959053954054715071) = box27654_4_gram84_run0 :=
  box27654_4_gram84_run0_eq

def box27654_4_gram84 : Tree 12 := .close 10 0x10baa0959053a0529540a2959053954054715071
private theorem box27654_4_gram84_checked : box27654_4_gram84.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram82_right = true :=
  Tree.checkToFrom_close_eq box27654_4_gram84_run (by decide +kernel)

def box27654_4_gram82 : Tree 12 := .split 1 0xb074 1 7 (-71704253692372) box27654_4_gram83 box27654_4_gram84
private theorem box27654_4_gram82_checked : box27654_4_gram82.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram56_right = true :=
  Tree.checkToFrom_split_eq box27654_4_gram82_run box27654_4_gram82_left_eq box27654_4_gram82_right_eq box27654_4_gram83_checked box27654_4_gram84_checked

def box27654_4_gram56 : Tree 12 := .split 0 0x0 0 7 (135712376362466) box27654_4_gram57 box27654_4_gram82
private theorem box27654_4_gram56_checked : box27654_4_gram56.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram55_left = true :=
  Tree.checkToFrom_split_eq box27654_4_gram56_run box27654_4_gram56_left_eq box27654_4_gram56_right_eq box27654_4_gram57_checked box27654_4_gram82_checked

private def box27654_4_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram55_right.bind (run row27654Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27654_4_gram85_run0 : Option (Grid 12) := box27654_4_gram85_run0Rows.map Grid.ofRows
private theorem box27654_4_gram85_run0_eq : (box27654_4_gram55_right.bind (run row27654Orientation.signs 1 0x5471)) = box27654_4_gram85_run0 := by decide +kernel

private theorem box27654_4_gram85_run : box27654_4_gram55_right.bind (run row27654Orientation.signs 1 0x5471) = box27654_4_gram85_run0 :=
  box27654_4_gram85_run0_eq

def box27654_4_gram85 : Tree 12 := .close 1 0x5471
private theorem box27654_4_gram85_checked : box27654_4_gram85.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram55_right = true :=
  Tree.checkToFrom_close_eq box27654_4_gram85_run (by decide +kernel)

def box27654_4_gram55 : Tree 12 := .split 0 0x0 1 7 (-53771149104218) box27654_4_gram56 box27654_4_gram85
private theorem box27654_4_gram55_checked : box27654_4_gram55.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram54_left = true :=
  Tree.checkToFrom_split_eq box27654_4_gram55_run box27654_4_gram55_left_eq box27654_4_gram55_right_eq box27654_4_gram56_checked box27654_4_gram85_checked

private def box27654_4_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_4_gram54_right.bind (run row27654Orientation.signs 1 0x5470))).map Grid.toRows)
private def box27654_4_gram86_run0 : Option (Grid 12) := box27654_4_gram86_run0Rows.map Grid.ofRows
private theorem box27654_4_gram86_run0_eq : (box27654_4_gram54_right.bind (run row27654Orientation.signs 1 0x5470)) = box27654_4_gram86_run0 := by decide +kernel

private theorem box27654_4_gram86_run : box27654_4_gram54_right.bind (run row27654Orientation.signs 1 0x5470) = box27654_4_gram86_run0 :=
  box27654_4_gram86_run0_eq

def box27654_4_gram86 : Tree 12 := .close 1 0x5470
private theorem box27654_4_gram86_checked : box27654_4_gram86.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram54_right = true :=
  Tree.checkToFrom_close_eq box27654_4_gram86_run (by decide +kernel)

def box27654_4_gram54 : Tree 12 := .split 0 0x0 0 7 (159019938466036) box27654_4_gram55 box27654_4_gram86
private theorem box27654_4_gram54_checked : box27654_4_gram54.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram44_right = true :=
  Tree.checkToFrom_split_eq box27654_4_gram54_run box27654_4_gram54_left_eq box27654_4_gram54_right_eq box27654_4_gram55_checked box27654_4_gram86_checked

def box27654_4_gram44 : Tree 12 := .split 0 0x0 1 7 (-89637358280526) box27654_4_gram45 box27654_4_gram54
theorem box27654_4_gram44_checked : box27654_4_gram44.checkToFrom row27654Orientation.signs (fun _ => false) box27654_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27654_4_gram44_run box27654_4_gram44_left_eq box27654_4_gram44_right_eq box27654_4_gram45_checked box27654_4_gram54_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
