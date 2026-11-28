module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

/-! # Gram checks for row 27686 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_6_gram307_run : box27686_6_gram306_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram306_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram306_left

private def box27686_6_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram306_left 0 0 3 7 (60163015743189) false).map Grid.toRows)
private def box27686_6_gram307_left : Option (Grid 12) := box27686_6_gram307_leftRows.map Grid.ofRows
private theorem box27686_6_gram307_left_eq : splitChild? row27686Orientation.signs box27686_6_gram306_left 0 0 3 7 (60163015743189) false = box27686_6_gram307_left := by decide +kernel

private def box27686_6_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram306_left 0 0 3 7 (60163015743189) true).map Grid.toRows)
private def box27686_6_gram307_right : Option (Grid 12) := box27686_6_gram307_rightRows.map Grid.ofRows
private theorem box27686_6_gram307_right_eq : splitChild? row27686Orientation.signs box27686_6_gram306_left 0 0 3 7 (60163015743189) true = box27686_6_gram307_right := by decide +kernel

private theorem box27686_6_gram308_run : box27686_6_gram307_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram307_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram307_left

private def box27686_6_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram307_left 0 0 1 10 (63891426070676) false).map Grid.toRows)
private def box27686_6_gram308_left : Option (Grid 12) := box27686_6_gram308_leftRows.map Grid.ofRows
private theorem box27686_6_gram308_left_eq : splitChild? row27686Orientation.signs box27686_6_gram307_left 0 0 1 10 (63891426070676) false = box27686_6_gram308_left := by decide +kernel

private def box27686_6_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram307_left 0 0 1 10 (63891426070676) true).map Grid.toRows)
private def box27686_6_gram308_right : Option (Grid 12) := box27686_6_gram308_rightRows.map Grid.ofRows
private theorem box27686_6_gram308_right_eq : splitChild? row27686Orientation.signs box27686_6_gram307_left 0 0 1 10 (63891426070676) true = box27686_6_gram308_right := by decide +kernel

private theorem box27686_6_gram309_run : box27686_6_gram308_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram308_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram308_left

private def box27686_6_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram308_left 0 0 1 7 (-156819686716958) false).map Grid.toRows)
private def box27686_6_gram309_left : Option (Grid 12) := box27686_6_gram309_leftRows.map Grid.ofRows
private theorem box27686_6_gram309_left_eq : splitChild? row27686Orientation.signs box27686_6_gram308_left 0 0 1 7 (-156819686716958) false = box27686_6_gram309_left := by decide +kernel

private def box27686_6_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram308_left 0 0 1 7 (-156819686716958) true).map Grid.toRows)
private def box27686_6_gram309_right : Option (Grid 12) := box27686_6_gram309_rightRows.map Grid.ofRows
private theorem box27686_6_gram309_right_eq : splitChild? row27686Orientation.signs box27686_6_gram308_left 0 0 1 7 (-156819686716958) true = box27686_6_gram309_right := by decide +kernel

private def box27686_6_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram309_left.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_6_gram310_run0 : Option (Grid 12) := box27686_6_gram310_run0Rows.map Grid.ofRows
private theorem box27686_6_gram310_run0_eq : (box27686_6_gram309_left.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_6_gram310_run0 := by decide +kernel

private theorem box27686_6_gram310_run : box27686_6_gram309_left.bind (run row27686Orientation.signs 2 0x31203271) = box27686_6_gram310_run0 :=
  box27686_6_gram310_run0_eq

def box27686_6_gram310 : Tree 12 := .close 2 0x31203271
private theorem box27686_6_gram310_checked : box27686_6_gram310.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram309_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram310_run (by decide +kernel)

private theorem box27686_6_gram311_run : box27686_6_gram309_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram309_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram309_right

private def box27686_6_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram309_right 0 0 3 7 (36010033564924) false).map Grid.toRows)
private def box27686_6_gram311_left : Option (Grid 12) := box27686_6_gram311_leftRows.map Grid.ofRows
private theorem box27686_6_gram311_left_eq : splitChild? row27686Orientation.signs box27686_6_gram309_right 0 0 3 7 (36010033564924) false = box27686_6_gram311_left := by decide +kernel

private def box27686_6_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram309_right 0 0 3 7 (36010033564924) true).map Grid.toRows)
private def box27686_6_gram311_right : Option (Grid 12) := box27686_6_gram311_rightRows.map Grid.ofRows
private theorem box27686_6_gram311_right_eq : splitChild? row27686Orientation.signs box27686_6_gram309_right 0 0 3 7 (36010033564924) true = box27686_6_gram311_right := by decide +kernel

private def box27686_6_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram311_left.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_6_gram312_run0 : Option (Grid 12) := box27686_6_gram312_run0Rows.map Grid.ofRows
private theorem box27686_6_gram312_run0_eq : (box27686_6_gram311_left.bind (run row27686Orientation.signs 1 0x9173)) = box27686_6_gram312_run0 := by decide +kernel

private theorem box27686_6_gram312_run : box27686_6_gram311_left.bind (run row27686Orientation.signs 1 0x9173) = box27686_6_gram312_run0 :=
  box27686_6_gram312_run0_eq

private def box27686_6_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram312_run0 0 0 1 10 (40359845613659) false).map Grid.toRows)
private def box27686_6_gram312_left : Option (Grid 12) := box27686_6_gram312_leftRows.map Grid.ofRows
private theorem box27686_6_gram312_left_eq : splitChild? row27686Orientation.signs box27686_6_gram312_run0 0 0 1 10 (40359845613659) false = box27686_6_gram312_left := by decide +kernel

private def box27686_6_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram312_run0 0 0 1 10 (40359845613659) true).map Grid.toRows)
private def box27686_6_gram312_right : Option (Grid 12) := box27686_6_gram312_rightRows.map Grid.ofRows
private theorem box27686_6_gram312_right_eq : splitChild? row27686Orientation.signs box27686_6_gram312_run0 0 0 1 10 (40359845613659) true = box27686_6_gram312_right := by decide +kernel

private def box27686_6_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram312_left.bind (run row27686Orientation.signs 4 0xa34185a154a1a471))).map Grid.toRows)
private def box27686_6_gram313_run0 : Option (Grid 12) := box27686_6_gram313_run0Rows.map Grid.ofRows
private theorem box27686_6_gram313_run0_eq : (box27686_6_gram312_left.bind (run row27686Orientation.signs 4 0xa34185a154a1a471)) = box27686_6_gram313_run0 := by decide +kernel

private theorem box27686_6_gram313_run : box27686_6_gram312_left.bind (run row27686Orientation.signs 4 0xa34185a154a1a471) = box27686_6_gram313_run0 :=
  box27686_6_gram313_run0_eq

private def box27686_6_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram313_run0 0 0 1 7 (-133887136850834) false).map Grid.toRows)
private def box27686_6_gram313_left : Option (Grid 12) := box27686_6_gram313_leftRows.map Grid.ofRows
private theorem box27686_6_gram313_left_eq : splitChild? row27686Orientation.signs box27686_6_gram313_run0 0 0 1 7 (-133887136850834) false = box27686_6_gram313_left := by decide +kernel

private def box27686_6_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram313_run0 0 0 1 7 (-133887136850834) true).map Grid.toRows)
private def box27686_6_gram313_right : Option (Grid 12) := box27686_6_gram313_rightRows.map Grid.ofRows
private theorem box27686_6_gram313_right_eq : splitChild? row27686Orientation.signs box27686_6_gram313_run0 0 0 1 7 (-133887136850834) true = box27686_6_gram313_right := by decide +kernel

private def box27686_6_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram313_left.bind (run row27686Orientation.signs 11 0x987387a198718741974084a184a59174a47154717031))).map Grid.toRows)
private def box27686_6_gram314_run0 : Option (Grid 12) := box27686_6_gram314_run0Rows.map Grid.ofRows
private theorem box27686_6_gram314_run0_eq : (box27686_6_gram313_left.bind (run row27686Orientation.signs 11 0x987387a198718741974084a184a59174a47154717031)) = box27686_6_gram314_run0 := by decide +kernel

private theorem box27686_6_gram314_run : box27686_6_gram313_left.bind (run row27686Orientation.signs 11 0x987387a198718741974084a184a59174a47154717031) = box27686_6_gram314_run0 :=
  box27686_6_gram314_run0_eq

def box27686_6_gram314 : Tree 12 := .close 11 0x987387a198718741974084a184a59174a47154717031
private theorem box27686_6_gram314_checked : box27686_6_gram314.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram313_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram314_run (by decide +kernel)

private def box27686_6_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram313_right.bind (run row27686Orientation.signs 1 0x9741))).map Grid.toRows)
private def box27686_6_gram315_run0 : Option (Grid 12) := box27686_6_gram315_run0Rows.map Grid.ofRows
private theorem box27686_6_gram315_run0_eq : (box27686_6_gram313_right.bind (run row27686Orientation.signs 1 0x9741)) = box27686_6_gram315_run0 := by decide +kernel

private theorem box27686_6_gram315_run : box27686_6_gram313_right.bind (run row27686Orientation.signs 1 0x9741) = box27686_6_gram315_run0 :=
  box27686_6_gram315_run0_eq

private def box27686_6_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram315_run0 0 0 3 7 (23933542475792) false).map Grid.toRows)
private def box27686_6_gram315_left : Option (Grid 12) := box27686_6_gram315_leftRows.map Grid.ofRows
private theorem box27686_6_gram315_left_eq : splitChild? row27686Orientation.signs box27686_6_gram315_run0 0 0 3 7 (23933542475792) false = box27686_6_gram315_left := by decide +kernel

private def box27686_6_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram315_run0 0 0 3 7 (23933542475792) true).map Grid.toRows)
private def box27686_6_gram315_right : Option (Grid 12) := box27686_6_gram315_rightRows.map Grid.ofRows
private theorem box27686_6_gram315_right_eq : splitChild? row27686Orientation.signs box27686_6_gram315_run0 0 0 3 7 (23933542475792) true = box27686_6_gram315_right := by decide +kernel

private def box27686_6_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram315_left.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a34143714370a3717031))).map Grid.toRows)
private def box27686_6_gram316_run0 : Option (Grid 12) := box27686_6_gram316_run0Rows.map Grid.ofRows
private theorem box27686_6_gram316_run0_eq : (box27686_6_gram315_left.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a34143714370a3717031)) = box27686_6_gram316_run0 := by decide +kernel

private theorem box27686_6_gram316_run : box27686_6_gram315_left.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a34143714370a3717031) = box27686_6_gram316_run0 :=
  box27686_6_gram316_run0_eq

def box27686_6_gram316 : Tree 12 := .close 10 0x987387a19871974087a3a34143714370a3717031
private theorem box27686_6_gram316_checked : box27686_6_gram316.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram315_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram316_run (by decide +kernel)

private def box27686_6_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram315_right.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031))).map Grid.toRows)
private def box27686_6_gram317_run0 : Option (Grid 12) := box27686_6_gram317_run0Rows.map Grid.ofRows
private theorem box27686_6_gram317_run0_eq : (box27686_6_gram315_right.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031)) = box27686_6_gram317_run0 := by decide +kernel

private theorem box27686_6_gram317_run : box27686_6_gram315_right.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031) = box27686_6_gram317_run0 :=
  box27686_6_gram317_run0_eq

def box27686_6_gram317 : Tree 12 := .close 8 0x90839873807387a1974087a3a3717031
private theorem box27686_6_gram317_checked : box27686_6_gram317.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram315_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram317_run (by decide +kernel)

def box27686_6_gram315 : Tree 12 := .split 1 0x9741 3 7 (23933542475792) box27686_6_gram316 box27686_6_gram317
private theorem box27686_6_gram315_checked : box27686_6_gram315.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram313_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram315_run box27686_6_gram315_left_eq box27686_6_gram315_right_eq box27686_6_gram316_checked box27686_6_gram317_checked

def box27686_6_gram313 : Tree 12 := .split 4 0xa34185a154a1a471 1 7 (-133887136850834) box27686_6_gram314 box27686_6_gram315
private theorem box27686_6_gram313_checked : box27686_6_gram313.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram312_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram313_run box27686_6_gram313_left_eq box27686_6_gram313_right_eq box27686_6_gram314_checked box27686_6_gram315_checked

private theorem box27686_6_gram318_run : box27686_6_gram312_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram312_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram312_right

private def box27686_6_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram312_right 0 0 1 7 (-133887136850834) false).map Grid.toRows)
private def box27686_6_gram318_left : Option (Grid 12) := box27686_6_gram318_leftRows.map Grid.ofRows
private theorem box27686_6_gram318_left_eq : splitChild? row27686Orientation.signs box27686_6_gram312_right 0 0 1 7 (-133887136850834) false = box27686_6_gram318_left := by decide +kernel

private def box27686_6_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram312_right 0 0 1 7 (-133887136850834) true).map Grid.toRows)
private def box27686_6_gram318_right : Option (Grid 12) := box27686_6_gram318_rightRows.map Grid.ofRows
private theorem box27686_6_gram318_right_eq : splitChild? row27686Orientation.signs box27686_6_gram312_right 0 0 1 7 (-133887136850834) true = box27686_6_gram318_right := by decide +kernel

private def box27686_6_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram318_left.bind (run row27686Orientation.signs 13 0x987387a19871974087a39073a3414370974091749173a4717031))).map Grid.toRows)
private def box27686_6_gram319_run0 : Option (Grid 12) := box27686_6_gram319_run0Rows.map Grid.ofRows
private theorem box27686_6_gram319_run0_eq : (box27686_6_gram318_left.bind (run row27686Orientation.signs 13 0x987387a19871974087a39073a3414370974091749173a4717031)) = box27686_6_gram319_run0 := by decide +kernel

private theorem box27686_6_gram319_run : box27686_6_gram318_left.bind (run row27686Orientation.signs 13 0x987387a19871974087a39073a3414370974091749173a4717031) = box27686_6_gram319_run0 :=
  box27686_6_gram319_run0_eq

def box27686_6_gram319 : Tree 12 := .close 13 0x987387a19871974087a39073a3414370974091749173a4717031
private theorem box27686_6_gram319_checked : box27686_6_gram319.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram318_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram319_run (by decide +kernel)

private def box27686_6_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram318_right.bind (run row27686Orientation.signs 13 0x987387a1987187a3a341917343714351974054a1a47197417031))).map Grid.toRows)
private def box27686_6_gram320_run0 : Option (Grid 12) := box27686_6_gram320_run0Rows.map Grid.ofRows
private theorem box27686_6_gram320_run0_eq : (box27686_6_gram318_right.bind (run row27686Orientation.signs 13 0x987387a1987187a3a341917343714351974054a1a47197417031)) = box27686_6_gram320_run0 := by decide +kernel

private theorem box27686_6_gram320_run : box27686_6_gram318_right.bind (run row27686Orientation.signs 13 0x987387a1987187a3a341917343714351974054a1a47197417031) = box27686_6_gram320_run0 :=
  box27686_6_gram320_run0_eq

def box27686_6_gram320 : Tree 12 := .close 13 0x987387a1987187a3a341917343714351974054a1a47197417031
private theorem box27686_6_gram320_checked : box27686_6_gram320.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram318_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram320_run (by decide +kernel)

def box27686_6_gram318 : Tree 12 := .split 0 0x0 1 7 (-133887136850834) box27686_6_gram319 box27686_6_gram320
private theorem box27686_6_gram318_checked : box27686_6_gram318.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram312_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram318_run box27686_6_gram318_left_eq box27686_6_gram318_right_eq box27686_6_gram319_checked box27686_6_gram320_checked

def box27686_6_gram312 : Tree 12 := .split 1 0x9173 1 10 (40359845613659) box27686_6_gram313 box27686_6_gram318
private theorem box27686_6_gram312_checked : box27686_6_gram312.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram311_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram312_run box27686_6_gram312_left_eq box27686_6_gram312_right_eq box27686_6_gram313_checked box27686_6_gram318_checked

private def box27686_6_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram311_right.bind (run row27686Orientation.signs 11 0x32102130321021303210213032109741213091733271))).map Grid.toRows)
private def box27686_6_gram321_run0 : Option (Grid 12) := box27686_6_gram321_run0Rows.map Grid.ofRows
private theorem box27686_6_gram321_run0_eq : (box27686_6_gram311_right.bind (run row27686Orientation.signs 11 0x32102130321021303210213032109741213091733271)) = box27686_6_gram321_run0 := by decide +kernel

private theorem box27686_6_gram321_run : box27686_6_gram311_right.bind (run row27686Orientation.signs 11 0x32102130321021303210213032109741213091733271) = box27686_6_gram321_run0 :=
  box27686_6_gram321_run0_eq

private def box27686_6_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram321_run0 0 0 1 10 (40359845613659) false).map Grid.toRows)
private def box27686_6_gram321_left : Option (Grid 12) := box27686_6_gram321_leftRows.map Grid.ofRows
private theorem box27686_6_gram321_left_eq : splitChild? row27686Orientation.signs box27686_6_gram321_run0 0 0 1 10 (40359845613659) false = box27686_6_gram321_left := by decide +kernel

private def box27686_6_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram321_run0 0 0 1 10 (40359845613659) true).map Grid.toRows)
private def box27686_6_gram321_right : Option (Grid 12) := box27686_6_gram321_rightRows.map Grid.ofRows
private theorem box27686_6_gram321_right_eq : splitChild? row27686Orientation.signs box27686_6_gram321_run0 0 0 1 10 (40359845613659) true = box27686_6_gram321_right := by decide +kernel

private theorem box27686_6_gram322_run : box27686_6_gram321_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram321_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram321_left

private def box27686_6_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram321_left 0 0 1 7 (-133887136850834) false).map Grid.toRows)
private def box27686_6_gram322_left : Option (Grid 12) := box27686_6_gram322_leftRows.map Grid.ofRows
private theorem box27686_6_gram322_left_eq : splitChild? row27686Orientation.signs box27686_6_gram321_left 0 0 1 7 (-133887136850834) false = box27686_6_gram322_left := by decide +kernel

private def box27686_6_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram321_left 0 0 1 7 (-133887136850834) true).map Grid.toRows)
private def box27686_6_gram322_right : Option (Grid 12) := box27686_6_gram322_rightRows.map Grid.ofRows
private theorem box27686_6_gram322_right_eq : splitChild? row27686Orientation.signs box27686_6_gram321_left 0 0 1 7 (-133887136850834) true = box27686_6_gram322_right := by decide +kernel

private def box27686_6_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram322_left.bind (run row27686Orientation.signs 7 0x82a1a25182a782732173a2718731))).map Grid.toRows)
private def box27686_6_gram323_run0 : Option (Grid 12) := box27686_6_gram323_run0Rows.map Grid.ofRows
private theorem box27686_6_gram323_run0_eq : (box27686_6_gram322_left.bind (run row27686Orientation.signs 7 0x82a1a25182a782732173a2718731)) = box27686_6_gram323_run0 := by decide +kernel

private theorem box27686_6_gram323_run : box27686_6_gram322_left.bind (run row27686Orientation.signs 7 0x82a1a25182a782732173a2718731) = box27686_6_gram323_run0 :=
  box27686_6_gram323_run0_eq

def box27686_6_gram323 : Tree 12 := .close 7 0x82a1a25182a782732173a2718731
private theorem box27686_6_gram323_checked : box27686_6_gram323.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram322_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram323_run (by decide +kernel)

private def box27686_6_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram322_right.bind (run row27686Orientation.signs 2 0xa4714371))).map Grid.toRows)
private def box27686_6_gram324_run0 : Option (Grid 12) := box27686_6_gram324_run0Rows.map Grid.ofRows
private theorem box27686_6_gram324_run0_eq : (box27686_6_gram322_right.bind (run row27686Orientation.signs 2 0xa4714371)) = box27686_6_gram324_run0 := by decide +kernel

private theorem box27686_6_gram324_run : box27686_6_gram322_right.bind (run row27686Orientation.signs 2 0xa4714371) = box27686_6_gram324_run0 :=
  box27686_6_gram324_run0_eq

private def box27686_6_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram324_run0 0 0 3 7 (48086524654056) false).map Grid.toRows)
private def box27686_6_gram324_left : Option (Grid 12) := box27686_6_gram324_leftRows.map Grid.ofRows
private theorem box27686_6_gram324_left_eq : splitChild? row27686Orientation.signs box27686_6_gram324_run0 0 0 3 7 (48086524654056) false = box27686_6_gram324_left := by decide +kernel

private def box27686_6_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram324_run0 0 0 3 7 (48086524654056) true).map Grid.toRows)
private def box27686_6_gram324_right : Option (Grid 12) := box27686_6_gram324_rightRows.map Grid.ofRows
private theorem box27686_6_gram324_right_eq : splitChild? row27686Orientation.signs box27686_6_gram324_run0 0 0 3 7 (48086524654056) true = box27686_6_gram324_right := by decide +kernel

private def box27686_6_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram324_left.bind (run row27686Orientation.signs 9 0x90839873807387a1974087a3a371a3417031))).map Grid.toRows)
private def box27686_6_gram325_run0 : Option (Grid 12) := box27686_6_gram325_run0Rows.map Grid.ofRows
private theorem box27686_6_gram325_run0_eq : (box27686_6_gram324_left.bind (run row27686Orientation.signs 9 0x90839873807387a1974087a3a371a3417031)) = box27686_6_gram325_run0 := by decide +kernel

private theorem box27686_6_gram325_run : box27686_6_gram324_left.bind (run row27686Orientation.signs 9 0x90839873807387a1974087a3a371a3417031) = box27686_6_gram325_run0 :=
  box27686_6_gram325_run0_eq

def box27686_6_gram325 : Tree 12 := .close 9 0x90839873807387a1974087a3a371a3417031
private theorem box27686_6_gram325_checked : box27686_6_gram325.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram324_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram325_run (by decide +kernel)

private def box27686_6_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram324_right.bind (run row27686Orientation.signs 15 0x987387a19871872187908073873282a1a271a25197402130827332717031))).map Grid.toRows)
private def box27686_6_gram326_run0 : Option (Grid 12) := box27686_6_gram326_run0Rows.map Grid.ofRows
private theorem box27686_6_gram326_run0_eq : (box27686_6_gram324_right.bind (run row27686Orientation.signs 15 0x987387a19871872187908073873282a1a271a25197402130827332717031)) = box27686_6_gram326_run0 := by decide +kernel

private theorem box27686_6_gram326_run : box27686_6_gram324_right.bind (run row27686Orientation.signs 15 0x987387a19871872187908073873282a1a271a25197402130827332717031) = box27686_6_gram326_run0 :=
  box27686_6_gram326_run0_eq

def box27686_6_gram326 : Tree 12 := .close 15 0x987387a19871872187908073873282a1a271a25197402130827332717031
private theorem box27686_6_gram326_checked : box27686_6_gram326.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram324_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram326_run (by decide +kernel)

def box27686_6_gram324 : Tree 12 := .split 2 0xa4714371 3 7 (48086524654056) box27686_6_gram325 box27686_6_gram326
private theorem box27686_6_gram324_checked : box27686_6_gram324.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram322_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram324_run box27686_6_gram324_left_eq box27686_6_gram324_right_eq box27686_6_gram325_checked box27686_6_gram326_checked

def box27686_6_gram322 : Tree 12 := .split 0 0x0 1 7 (-133887136850834) box27686_6_gram323 box27686_6_gram324
private theorem box27686_6_gram322_checked : box27686_6_gram322.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram321_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram322_run box27686_6_gram322_left_eq box27686_6_gram322_right_eq box27686_6_gram323_checked box27686_6_gram324_checked

private theorem box27686_6_gram327_run : box27686_6_gram321_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram321_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram321_right

private def box27686_6_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram321_right 0 0 1 7 (-133887136850834) false).map Grid.toRows)
private def box27686_6_gram327_left : Option (Grid 12) := box27686_6_gram327_leftRows.map Grid.ofRows
private theorem box27686_6_gram327_left_eq : splitChild? row27686Orientation.signs box27686_6_gram321_right 0 0 1 7 (-133887136850834) false = box27686_6_gram327_left := by decide +kernel

private def box27686_6_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram321_right 0 0 1 7 (-133887136850834) true).map Grid.toRows)
private def box27686_6_gram327_right : Option (Grid 12) := box27686_6_gram327_rightRows.map Grid.ofRows
private theorem box27686_6_gram327_right_eq : splitChild? row27686Orientation.signs box27686_6_gram321_right 0 0 1 7 (-133887136850834) true = box27686_6_gram327_right := by decide +kernel

private def box27686_6_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram327_left.bind (run row27686Orientation.signs 12 0xa194a983a941a341987043709740917491738073a4717031))).map Grid.toRows)
private def box27686_6_gram328_run0 : Option (Grid 12) := box27686_6_gram328_run0Rows.map Grid.ofRows
private theorem box27686_6_gram328_run0_eq : (box27686_6_gram327_left.bind (run row27686Orientation.signs 12 0xa194a983a941a341987043709740917491738073a4717031)) = box27686_6_gram328_run0 := by decide +kernel

private theorem box27686_6_gram328_run : box27686_6_gram327_left.bind (run row27686Orientation.signs 12 0xa194a983a941a341987043709740917491738073a4717031) = box27686_6_gram328_run0 :=
  box27686_6_gram328_run0_eq

def box27686_6_gram328 : Tree 12 := .close 12 0xa194a983a941a341987043709740917491738073a4717031
private theorem box27686_6_gram328_checked : box27686_6_gram328.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram327_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram328_run (by decide +kernel)

private def box27686_6_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram327_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471))).map Grid.toRows)
private def box27686_6_gram329_run0 : Option (Grid 12) := box27686_6_gram329_run0Rows.map Grid.ofRows
private theorem box27686_6_gram329_run0_eq : (box27686_6_gram327_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471)) = box27686_6_gram329_run0 := by decide +kernel

private theorem box27686_6_gram329_run : box27686_6_gram327_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471) = box27686_6_gram329_run0 :=
  box27686_6_gram329_run0_eq

private def box27686_6_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram329_run0 0 0 3 7 (48086524654056) false).map Grid.toRows)
private def box27686_6_gram329_left : Option (Grid 12) := box27686_6_gram329_leftRows.map Grid.ofRows
private theorem box27686_6_gram329_left_eq : splitChild? row27686Orientation.signs box27686_6_gram329_run0 0 0 3 7 (48086524654056) false = box27686_6_gram329_left := by decide +kernel

private def box27686_6_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram329_run0 0 0 3 7 (48086524654056) true).map Grid.toRows)
private def box27686_6_gram329_right : Option (Grid 12) := box27686_6_gram329_rightRows.map Grid.ofRows
private theorem box27686_6_gram329_right_eq : splitChild? row27686Orientation.signs box27686_6_gram329_run0 0 0 3 7 (48086524654056) true = box27686_6_gram329_right := by decide +kernel

private def box27686_6_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram329_left.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031))).map Grid.toRows)
private def box27686_6_gram330_run0 : Option (Grid 12) := box27686_6_gram330_run0Rows.map Grid.ofRows
private theorem box27686_6_gram330_run0_eq : (box27686_6_gram329_left.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031)) = box27686_6_gram330_run0 := by decide +kernel

private theorem box27686_6_gram330_run : box27686_6_gram329_left.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031) = box27686_6_gram330_run0 :=
  box27686_6_gram330_run0_eq

def box27686_6_gram330 : Tree 12 := .close 8 0x90839873807387a1974087a3a3717031
private theorem box27686_6_gram330_checked : box27686_6_gram330.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram329_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram330_run (by decide +kernel)

private def box27686_6_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram329_right.bind (run row27686Orientation.signs 31 0x847287a184a18490987082a784938073873282a1a271427187909870213032108273807342a1974082302130321087a3a2732173a3714371327187317031))).map Grid.toRows)
private def box27686_6_gram331_run0 : Option (Grid 12) := box27686_6_gram331_run0Rows.map Grid.ofRows
private theorem box27686_6_gram331_run0_eq : (box27686_6_gram329_right.bind (run row27686Orientation.signs 31 0x847287a184a18490987082a784938073873282a1a271427187909870213032108273807342a1974082302130321087a3a2732173a3714371327187317031)) = box27686_6_gram331_run0 := by decide +kernel

private theorem box27686_6_gram331_run : box27686_6_gram329_right.bind (run row27686Orientation.signs 31 0x847287a184a18490987082a784938073873282a1a271427187909870213032108273807342a1974082302130321087a3a2732173a3714371327187317031) = box27686_6_gram331_run0 :=
  box27686_6_gram331_run0_eq

def box27686_6_gram331 : Tree 12 := .close 31 0x847287a184a18490987082a784938073873282a1a271427187909870213032108273807342a1974082302130321087a3a2732173a3714371327187317031
private theorem box27686_6_gram331_checked : box27686_6_gram331.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram329_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram331_run (by decide +kernel)

def box27686_6_gram329 : Tree 12 := .split 4 0xa341435154a1a471 3 7 (48086524654056) box27686_6_gram330 box27686_6_gram331
private theorem box27686_6_gram329_checked : box27686_6_gram329.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram327_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram329_run box27686_6_gram329_left_eq box27686_6_gram329_right_eq box27686_6_gram330_checked box27686_6_gram331_checked

def box27686_6_gram327 : Tree 12 := .split 0 0x0 1 7 (-133887136850834) box27686_6_gram328 box27686_6_gram329
private theorem box27686_6_gram327_checked : box27686_6_gram327.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram321_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram327_run box27686_6_gram327_left_eq box27686_6_gram327_right_eq box27686_6_gram328_checked box27686_6_gram329_checked

def box27686_6_gram321 : Tree 12 := .split 11 0x32102130321021303210213032109741213091733271 1 10 (40359845613659) box27686_6_gram322 box27686_6_gram327
private theorem box27686_6_gram321_checked : box27686_6_gram321.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram311_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram321_run box27686_6_gram321_left_eq box27686_6_gram321_right_eq box27686_6_gram322_checked box27686_6_gram327_checked

def box27686_6_gram311 : Tree 12 := .split 0 0x0 3 7 (36010033564924) box27686_6_gram312 box27686_6_gram321
private theorem box27686_6_gram311_checked : box27686_6_gram311.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram309_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram311_run box27686_6_gram311_left_eq box27686_6_gram311_right_eq box27686_6_gram312_checked box27686_6_gram321_checked

def box27686_6_gram309 : Tree 12 := .split 0 0x0 1 7 (-156819686716958) box27686_6_gram310 box27686_6_gram311
private theorem box27686_6_gram309_checked : box27686_6_gram309.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram308_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram309_run box27686_6_gram309_left_eq box27686_6_gram309_right_eq box27686_6_gram310_checked box27686_6_gram311_checked

private theorem box27686_6_gram332_run : box27686_6_gram308_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram308_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram308_right

private def box27686_6_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram308_right 0 0 1 7 (-156819686716958) false).map Grid.toRows)
private def box27686_6_gram332_left : Option (Grid 12) := box27686_6_gram332_leftRows.map Grid.ofRows
private theorem box27686_6_gram332_left_eq : splitChild? row27686Orientation.signs box27686_6_gram308_right 0 0 1 7 (-156819686716958) false = box27686_6_gram332_left := by decide +kernel

private def box27686_6_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram308_right 0 0 1 7 (-156819686716958) true).map Grid.toRows)
private def box27686_6_gram332_right : Option (Grid 12) := box27686_6_gram332_rightRows.map Grid.ofRows
private theorem box27686_6_gram332_right_eq : splitChild? row27686Orientation.signs box27686_6_gram308_right 0 0 1 7 (-156819686716958) true = box27686_6_gram332_right := by decide +kernel

private def box27686_6_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram332_left.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_6_gram333_run0 : Option (Grid 12) := box27686_6_gram333_run0Rows.map Grid.ofRows
private theorem box27686_6_gram333_run0_eq : (box27686_6_gram332_left.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_6_gram333_run0 := by decide +kernel

private theorem box27686_6_gram333_run : box27686_6_gram332_left.bind (run row27686Orientation.signs 2 0x31203271) = box27686_6_gram333_run0 :=
  box27686_6_gram333_run0_eq

def box27686_6_gram333 : Tree 12 := .close 2 0x31203271
private theorem box27686_6_gram333_checked : box27686_6_gram333.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram332_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram333_run (by decide +kernel)

private def box27686_6_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram332_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_6_gram334_run0 : Option (Grid 12) := box27686_6_gram334_run0Rows.map Grid.ofRows
private theorem box27686_6_gram334_run0_eq : (box27686_6_gram332_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_6_gram334_run0 := by decide +kernel

private theorem box27686_6_gram334_run : box27686_6_gram332_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_6_gram334_run0 :=
  box27686_6_gram334_run0_eq

private def box27686_6_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram334_run0 0 0 3 7 (36010033564924) false).map Grid.toRows)
private def box27686_6_gram334_left : Option (Grid 12) := box27686_6_gram334_leftRows.map Grid.ofRows
private theorem box27686_6_gram334_left_eq : splitChild? row27686Orientation.signs box27686_6_gram334_run0 0 0 3 7 (36010033564924) false = box27686_6_gram334_left := by decide +kernel

private def box27686_6_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram334_run0 0 0 3 7 (36010033564924) true).map Grid.toRows)
private def box27686_6_gram334_right : Option (Grid 12) := box27686_6_gram334_rightRows.map Grid.ofRows
private theorem box27686_6_gram334_right_eq : splitChild? row27686Orientation.signs box27686_6_gram334_run0 0 0 3 7 (36010033564924) true = box27686_6_gram334_right := by decide +kernel

private def box27686_6_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram334_left.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_6_gram335_run0 : Option (Grid 12) := box27686_6_gram335_run0Rows.map Grid.ofRows
private theorem box27686_6_gram335_run0_eq : (box27686_6_gram334_left.bind (run row27686Orientation.signs 1 0x9173)) = box27686_6_gram335_run0 := by decide +kernel

private theorem box27686_6_gram335_run : box27686_6_gram334_left.bind (run row27686Orientation.signs 1 0x9173) = box27686_6_gram335_run0 :=
  box27686_6_gram335_run0_eq

private def box27686_6_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram335_run0 0 0 1 10 (87423006527693) false).map Grid.toRows)
private def box27686_6_gram335_left : Option (Grid 12) := box27686_6_gram335_leftRows.map Grid.ofRows
private theorem box27686_6_gram335_left_eq : splitChild? row27686Orientation.signs box27686_6_gram335_run0 0 0 1 10 (87423006527693) false = box27686_6_gram335_left := by decide +kernel

private def box27686_6_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram335_run0 0 0 1 10 (87423006527693) true).map Grid.toRows)
private def box27686_6_gram335_right : Option (Grid 12) := box27686_6_gram335_rightRows.map Grid.ofRows
private theorem box27686_6_gram335_right_eq : splitChild? row27686Orientation.signs box27686_6_gram335_run0 0 0 1 10 (87423006527693) true = box27686_6_gram335_right := by decide +kernel

private def box27686_6_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram335_left.bind (run row27686Orientation.signs 2 0x435154a1))).map Grid.toRows)
private def box27686_6_gram336_run0 : Option (Grid 12) := box27686_6_gram336_run0Rows.map Grid.ofRows
private theorem box27686_6_gram336_run0_eq : (box27686_6_gram335_left.bind (run row27686Orientation.signs 2 0x435154a1)) = box27686_6_gram336_run0 := by decide +kernel

private theorem box27686_6_gram336_run : box27686_6_gram335_left.bind (run row27686Orientation.signs 2 0x435154a1) = box27686_6_gram336_run0 :=
  box27686_6_gram336_run0_eq

private def box27686_6_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram336_run0 0 0 1 7 (-133887136850834) false).map Grid.toRows)
private def box27686_6_gram336_left : Option (Grid 12) := box27686_6_gram336_leftRows.map Grid.ofRows
private theorem box27686_6_gram336_left_eq : splitChild? row27686Orientation.signs box27686_6_gram336_run0 0 0 1 7 (-133887136850834) false = box27686_6_gram336_left := by decide +kernel

private def box27686_6_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram336_run0 0 0 1 7 (-133887136850834) true).map Grid.toRows)
private def box27686_6_gram336_right : Option (Grid 12) := box27686_6_gram336_rightRows.map Grid.ofRows
private theorem box27686_6_gram336_right_eq : splitChild? row27686Orientation.signs box27686_6_gram336_run0 0 0 1 7 (-133887136850834) true = box27686_6_gram336_right := by decide +kernel

private def box27686_6_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram336_left.bind (run row27686Orientation.signs 11 0x987387a19870974087a3a3414371435154a1a4717031))).map Grid.toRows)
private def box27686_6_gram337_run0 : Option (Grid 12) := box27686_6_gram337_run0Rows.map Grid.ofRows
private theorem box27686_6_gram337_run0_eq : (box27686_6_gram336_left.bind (run row27686Orientation.signs 11 0x987387a19870974087a3a3414371435154a1a4717031)) = box27686_6_gram337_run0 := by decide +kernel

private theorem box27686_6_gram337_run : box27686_6_gram336_left.bind (run row27686Orientation.signs 11 0x987387a19870974087a3a3414371435154a1a4717031) = box27686_6_gram337_run0 :=
  box27686_6_gram337_run0_eq

def box27686_6_gram337 : Tree 12 := .close 11 0x987387a19870974087a3a3414371435154a1a4717031
private theorem box27686_6_gram337_checked : box27686_6_gram337.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram336_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram337_run (by decide +kernel)

private def box27686_6_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram336_right.bind (run row27686Orientation.signs 11 0x987387a1987187a39173a3419740a471437197417031))).map Grid.toRows)
private def box27686_6_gram338_run0 : Option (Grid 12) := box27686_6_gram338_run0Rows.map Grid.ofRows
private theorem box27686_6_gram338_run0_eq : (box27686_6_gram336_right.bind (run row27686Orientation.signs 11 0x987387a1987187a39173a3419740a471437197417031)) = box27686_6_gram338_run0 := by decide +kernel

private theorem box27686_6_gram338_run : box27686_6_gram336_right.bind (run row27686Orientation.signs 11 0x987387a1987187a39173a3419740a471437197417031) = box27686_6_gram338_run0 :=
  box27686_6_gram338_run0_eq

def box27686_6_gram338 : Tree 12 := .close 11 0x987387a1987187a39173a3419740a471437197417031
private theorem box27686_6_gram338_checked : box27686_6_gram338.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram336_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram338_run (by decide +kernel)

def box27686_6_gram336 : Tree 12 := .split 2 0x435154a1 1 7 (-133887136850834) box27686_6_gram337 box27686_6_gram338
private theorem box27686_6_gram336_checked : box27686_6_gram336.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram335_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram336_run box27686_6_gram336_left_eq box27686_6_gram336_right_eq box27686_6_gram337_checked box27686_6_gram338_checked

private def box27686_6_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram335_right.bind (run row27686Orientation.signs 3 0x435154a1a941))).map Grid.toRows)
private def box27686_6_gram339_run0 : Option (Grid 12) := box27686_6_gram339_run0Rows.map Grid.ofRows
private theorem box27686_6_gram339_run0_eq : (box27686_6_gram335_right.bind (run row27686Orientation.signs 3 0x435154a1a941)) = box27686_6_gram339_run0 := by decide +kernel

private theorem box27686_6_gram339_run : box27686_6_gram335_right.bind (run row27686Orientation.signs 3 0x435154a1a941) = box27686_6_gram339_run0 :=
  box27686_6_gram339_run0_eq

private def box27686_6_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram339_run0 0 0 1 7 (-133887136850834) false).map Grid.toRows)
private def box27686_6_gram339_left : Option (Grid 12) := box27686_6_gram339_leftRows.map Grid.ofRows
private theorem box27686_6_gram339_left_eq : splitChild? row27686Orientation.signs box27686_6_gram339_run0 0 0 1 7 (-133887136850834) false = box27686_6_gram339_left := by decide +kernel

private def box27686_6_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram339_run0 0 0 1 7 (-133887136850834) true).map Grid.toRows)
private def box27686_6_gram339_right : Option (Grid 12) := box27686_6_gram339_rightRows.map Grid.ofRows
private theorem box27686_6_gram339_right_eq : splitChild? row27686Orientation.signs box27686_6_gram339_run0 0 0 1 7 (-133887136850834) true = box27686_6_gram339_right := by decide +kernel

private def box27686_6_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram339_left.bind (run row27686Orientation.signs 20 0xa094a983a341a490a98398708073974087a3a0739073a051a34140319740507375a1a47143717031))).map Grid.toRows)
private def box27686_6_gram340_run0 : Option (Grid 12) := box27686_6_gram340_run0Rows.map Grid.ofRows
private theorem box27686_6_gram340_run0_eq : (box27686_6_gram339_left.bind (run row27686Orientation.signs 20 0xa094a983a341a490a98398708073974087a3a0739073a051a34140319740507375a1a47143717031)) = box27686_6_gram340_run0 := by decide +kernel

private theorem box27686_6_gram340_run : box27686_6_gram339_left.bind (run row27686Orientation.signs 20 0xa094a983a341a490a98398708073974087a3a0739073a051a34140319740507375a1a47143717031) = box27686_6_gram340_run0 :=
  box27686_6_gram340_run0_eq

def box27686_6_gram340 : Tree 12 := .close 20 0xa094a983a341a490a98398708073974087a3a0739073a051a34140319740507375a1a47143717031
private theorem box27686_6_gram340_checked : box27686_6_gram340.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram339_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram340_run (by decide +kernel)

private def box27686_6_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram339_right.bind (run row27686Orientation.signs 21 0x90a8a094a983807387a19871a940974087a39173a051a341a04140319740507375a1a471437197417031))).map Grid.toRows)
private def box27686_6_gram341_run0 : Option (Grid 12) := box27686_6_gram341_run0Rows.map Grid.ofRows
private theorem box27686_6_gram341_run0_eq : (box27686_6_gram339_right.bind (run row27686Orientation.signs 21 0x90a8a094a983807387a19871a940974087a39173a051a341a04140319740507375a1a471437197417031)) = box27686_6_gram341_run0 := by decide +kernel

private theorem box27686_6_gram341_run : box27686_6_gram339_right.bind (run row27686Orientation.signs 21 0x90a8a094a983807387a19871a940974087a39173a051a341a04140319740507375a1a471437197417031) = box27686_6_gram341_run0 :=
  box27686_6_gram341_run0_eq

def box27686_6_gram341 : Tree 12 := .close 21 0x90a8a094a983807387a19871a940974087a39173a051a341a04140319740507375a1a471437197417031
private theorem box27686_6_gram341_checked : box27686_6_gram341.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram339_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram341_run (by decide +kernel)

def box27686_6_gram339 : Tree 12 := .split 3 0x435154a1a941 1 7 (-133887136850834) box27686_6_gram340 box27686_6_gram341
private theorem box27686_6_gram339_checked : box27686_6_gram339.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram335_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram339_run box27686_6_gram339_left_eq box27686_6_gram339_right_eq box27686_6_gram340_checked box27686_6_gram341_checked

def box27686_6_gram335 : Tree 12 := .split 1 0x9173 1 10 (87423006527693) box27686_6_gram336 box27686_6_gram339
private theorem box27686_6_gram335_checked : box27686_6_gram335.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram334_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram335_run box27686_6_gram335_left_eq box27686_6_gram335_right_eq box27686_6_gram336_checked box27686_6_gram339_checked

private def box27686_6_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram334_right.bind (run row27686Orientation.signs 5 0x32109741917321737031))).map Grid.toRows)
private def box27686_6_gram342_run0 : Option (Grid 12) := box27686_6_gram342_run0Rows.map Grid.ofRows
private theorem box27686_6_gram342_run0_eq : (box27686_6_gram334_right.bind (run row27686Orientation.signs 5 0x32109741917321737031)) = box27686_6_gram342_run0 := by decide +kernel

private theorem box27686_6_gram342_run : box27686_6_gram334_right.bind (run row27686Orientation.signs 5 0x32109741917321737031) = box27686_6_gram342_run0 :=
  box27686_6_gram342_run0_eq

private def box27686_6_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram342_run0 0 0 1 10 (87423006527693) false).map Grid.toRows)
private def box27686_6_gram342_left : Option (Grid 12) := box27686_6_gram342_leftRows.map Grid.ofRows
private theorem box27686_6_gram342_left_eq : splitChild? row27686Orientation.signs box27686_6_gram342_run0 0 0 1 10 (87423006527693) false = box27686_6_gram342_left := by decide +kernel

private def box27686_6_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram342_run0 0 0 1 10 (87423006527693) true).map Grid.toRows)
private def box27686_6_gram342_right : Option (Grid 12) := box27686_6_gram342_rightRows.map Grid.ofRows
private theorem box27686_6_gram342_right_eq : splitChild? row27686Orientation.signs box27686_6_gram342_run0 0 0 1 10 (87423006527693) true = box27686_6_gram342_right := by decide +kernel

private def box27686_6_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram342_left.bind (run row27686Orientation.signs 4 0xa341435154a1a471))).map Grid.toRows)
private def box27686_6_gram343_run0 : Option (Grid 12) := box27686_6_gram343_run0Rows.map Grid.ofRows
private theorem box27686_6_gram343_run0_eq : (box27686_6_gram342_left.bind (run row27686Orientation.signs 4 0xa341435154a1a471)) = box27686_6_gram343_run0 := by decide +kernel

private theorem box27686_6_gram343_run : box27686_6_gram342_left.bind (run row27686Orientation.signs 4 0xa341435154a1a471) = box27686_6_gram343_run0 :=
  box27686_6_gram343_run0_eq

private def box27686_6_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram343_run0 0 0 1 7 (-133887136850834) false).map Grid.toRows)
private def box27686_6_gram343_left : Option (Grid 12) := box27686_6_gram343_leftRows.map Grid.ofRows
private theorem box27686_6_gram343_left_eq : splitChild? row27686Orientation.signs box27686_6_gram343_run0 0 0 1 7 (-133887136850834) false = box27686_6_gram343_left := by decide +kernel

private def box27686_6_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram343_run0 0 0 1 7 (-133887136850834) true).map Grid.toRows)
private def box27686_6_gram343_right : Option (Grid 12) := box27686_6_gram343_rightRows.map Grid.ofRows
private theorem box27686_6_gram343_right_eq : splitChild? row27686Orientation.signs box27686_6_gram343_run0 0 0 1 7 (-133887136850834) true = box27686_6_gram343_right := by decide +kernel

private def box27686_6_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram343_left.bind (run row27686Orientation.signs 21 0xa094a983a073a051a941a3414031a3219870974021303210a27321738073507375a1a471437132717031))).map Grid.toRows)
private def box27686_6_gram344_run0 : Option (Grid 12) := box27686_6_gram344_run0Rows.map Grid.ofRows
private theorem box27686_6_gram344_run0_eq : (box27686_6_gram343_left.bind (run row27686Orientation.signs 21 0xa094a983a073a051a941a3414031a3219870974021303210a27321738073507375a1a471437132717031)) = box27686_6_gram344_run0 := by decide +kernel

private theorem box27686_6_gram344_run : box27686_6_gram343_left.bind (run row27686Orientation.signs 21 0xa094a983a073a051a941a3414031a3219870974021303210a27321738073507375a1a471437132717031) = box27686_6_gram344_run0 :=
  box27686_6_gram344_run0_eq

def box27686_6_gram344 : Tree 12 := .close 21 0xa094a983a073a051a941a3414031a3219870974021303210a27321738073507375a1a471437132717031
private theorem box27686_6_gram344_checked : box27686_6_gram344.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram343_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram344_run (by decide +kernel)

private def box27686_6_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram343_right.bind (run row27686Orientation.signs 10 0x90839873807387a1974087a3a3414031a4714371))).map Grid.toRows)
private def box27686_6_gram345_run0 : Option (Grid 12) := box27686_6_gram345_run0Rows.map Grid.ofRows
private theorem box27686_6_gram345_run0_eq : (box27686_6_gram343_right.bind (run row27686Orientation.signs 10 0x90839873807387a1974087a3a3414031a4714371)) = box27686_6_gram345_run0 := by decide +kernel

private theorem box27686_6_gram345_run : box27686_6_gram343_right.bind (run row27686Orientation.signs 10 0x90839873807387a1974087a3a3414031a4714371) = box27686_6_gram345_run0 :=
  box27686_6_gram345_run0_eq

def box27686_6_gram345 : Tree 12 := .close 10 0x90839873807387a1974087a3a3414031a4714371
private theorem box27686_6_gram345_checked : box27686_6_gram345.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram343_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram345_run (by decide +kernel)

def box27686_6_gram343 : Tree 12 := .split 4 0xa341435154a1a471 1 7 (-133887136850834) box27686_6_gram344 box27686_6_gram345
private theorem box27686_6_gram343_checked : box27686_6_gram343.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram342_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram343_run box27686_6_gram343_left_eq box27686_6_gram343_right_eq box27686_6_gram344_checked box27686_6_gram345_checked

private def box27686_6_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram342_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a941))).map Grid.toRows)
private def box27686_6_gram346_run0 : Option (Grid 12) := box27686_6_gram346_run0Rows.map Grid.ofRows
private theorem box27686_6_gram346_run0_eq : (box27686_6_gram342_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a941)) = box27686_6_gram346_run0 := by decide +kernel

private theorem box27686_6_gram346_run : box27686_6_gram342_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a941) = box27686_6_gram346_run0 :=
  box27686_6_gram346_run0_eq

private def box27686_6_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram346_run0 0 0 1 7 (-133887136850834) false).map Grid.toRows)
private def box27686_6_gram346_left : Option (Grid 12) := box27686_6_gram346_leftRows.map Grid.ofRows
private theorem box27686_6_gram346_left_eq : splitChild? row27686Orientation.signs box27686_6_gram346_run0 0 0 1 7 (-133887136850834) false = box27686_6_gram346_left := by decide +kernel

private def box27686_6_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram346_run0 0 0 1 7 (-133887136850834) true).map Grid.toRows)
private def box27686_6_gram346_right : Option (Grid 12) := box27686_6_gram346_rightRows.map Grid.ofRows
private theorem box27686_6_gram346_right_eq : splitChild? row27686Orientation.signs box27686_6_gram346_run0 0 0 1 7 (-133887136850834) true = box27686_6_gram346_right := by decide +kernel

private def box27686_6_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram346_left.bind (run row27686Orientation.signs 15 0xa9839871a34187a09870a370a940974091749173a0738073a47143717031))).map Grid.toRows)
private def box27686_6_gram347_run0 : Option (Grid 12) := box27686_6_gram347_run0Rows.map Grid.ofRows
private theorem box27686_6_gram347_run0_eq : (box27686_6_gram346_left.bind (run row27686Orientation.signs 15 0xa9839871a34187a09870a370a940974091749173a0738073a47143717031)) = box27686_6_gram347_run0 := by decide +kernel

private theorem box27686_6_gram347_run : box27686_6_gram346_left.bind (run row27686Orientation.signs 15 0xa9839871a34187a09870a370a940974091749173a0738073a47143717031) = box27686_6_gram347_run0 :=
  box27686_6_gram347_run0_eq

def box27686_6_gram347 : Tree 12 := .close 15 0xa9839871a34187a09870a370a940974091749173a0738073a47143717031
private theorem box27686_6_gram347_checked : box27686_6_gram347.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram346_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram347_run (by decide +kernel)

private def box27686_6_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram346_right.bind (run row27686Orientation.signs 10 0x87a3a34140314351a051507375a154a1a4714371))).map Grid.toRows)
private def box27686_6_gram348_run0 : Option (Grid 12) := box27686_6_gram348_run0Rows.map Grid.ofRows
private theorem box27686_6_gram348_run0_eq : (box27686_6_gram346_right.bind (run row27686Orientation.signs 10 0x87a3a34140314351a051507375a154a1a4714371)) = box27686_6_gram348_run0 := by decide +kernel

private theorem box27686_6_gram348_run : box27686_6_gram346_right.bind (run row27686Orientation.signs 10 0x87a3a34140314351a051507375a154a1a4714371) = box27686_6_gram348_run0 :=
  box27686_6_gram348_run0_eq

private def box27686_6_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram348_run0 0 0 3 7 (48086524654056) false).map Grid.toRows)
private def box27686_6_gram348_left : Option (Grid 12) := box27686_6_gram348_leftRows.map Grid.ofRows
private theorem box27686_6_gram348_left_eq : splitChild? row27686Orientation.signs box27686_6_gram348_run0 0 0 3 7 (48086524654056) false = box27686_6_gram348_left := by decide +kernel

private def box27686_6_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram348_run0 0 0 3 7 (48086524654056) true).map Grid.toRows)
private def box27686_6_gram348_right : Option (Grid 12) := box27686_6_gram348_rightRows.map Grid.ofRows
private theorem box27686_6_gram348_right_eq : splitChild? row27686Orientation.signs box27686_6_gram348_run0 0 0 3 7 (48086524654056) true = box27686_6_gram348_right := by decide +kernel

private def box27686_6_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram348_left.bind (run row27686Orientation.signs 8 0x987387a19870974087a38073a3717031))).map Grid.toRows)
private def box27686_6_gram349_run0 : Option (Grid 12) := box27686_6_gram349_run0Rows.map Grid.ofRows
private theorem box27686_6_gram349_run0_eq : (box27686_6_gram348_left.bind (run row27686Orientation.signs 8 0x987387a19870974087a38073a3717031)) = box27686_6_gram349_run0 := by decide +kernel

private theorem box27686_6_gram349_run : box27686_6_gram348_left.bind (run row27686Orientation.signs 8 0x987387a19870974087a38073a3717031) = box27686_6_gram349_run0 :=
  box27686_6_gram349_run0_eq

def box27686_6_gram349 : Tree 12 := .close 8 0x987387a19870974087a38073a3717031
private theorem box27686_6_gram349_checked : box27686_6_gram349.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram348_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram349_run (by decide +kernel)

private def box27686_6_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram348_right.bind (run row27686Orientation.signs 10 0x987387a1987187a097409173a073807387317031))).map Grid.toRows)
private def box27686_6_gram350_run0 : Option (Grid 12) := box27686_6_gram350_run0Rows.map Grid.ofRows
private theorem box27686_6_gram350_run0_eq : (box27686_6_gram348_right.bind (run row27686Orientation.signs 10 0x987387a1987187a097409173a073807387317031)) = box27686_6_gram350_run0 := by decide +kernel

private theorem box27686_6_gram350_run : box27686_6_gram348_right.bind (run row27686Orientation.signs 10 0x987387a1987187a097409173a073807387317031) = box27686_6_gram350_run0 :=
  box27686_6_gram350_run0_eq

def box27686_6_gram350 : Tree 12 := .close 10 0x987387a1987187a097409173a073807387317031
private theorem box27686_6_gram350_checked : box27686_6_gram350.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram348_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram350_run (by decide +kernel)

def box27686_6_gram348 : Tree 12 := .split 10 0x87a3a34140314351a051507375a154a1a4714371 3 7 (48086524654056) box27686_6_gram349 box27686_6_gram350
private theorem box27686_6_gram348_checked : box27686_6_gram348.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram346_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram348_run box27686_6_gram348_left_eq box27686_6_gram348_right_eq box27686_6_gram349_checked box27686_6_gram350_checked

def box27686_6_gram346 : Tree 12 := .split 5 0xa051a341507375a1a941 1 7 (-133887136850834) box27686_6_gram347 box27686_6_gram348
private theorem box27686_6_gram346_checked : box27686_6_gram346.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram342_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram346_run box27686_6_gram346_left_eq box27686_6_gram346_right_eq box27686_6_gram347_checked box27686_6_gram348_checked

def box27686_6_gram342 : Tree 12 := .split 5 0x32109741917321737031 1 10 (87423006527693) box27686_6_gram343 box27686_6_gram346
private theorem box27686_6_gram342_checked : box27686_6_gram342.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram334_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram342_run box27686_6_gram342_left_eq box27686_6_gram342_right_eq box27686_6_gram343_checked box27686_6_gram346_checked

def box27686_6_gram334 : Tree 12 := .split 1 0xa471 3 7 (36010033564924) box27686_6_gram335 box27686_6_gram342
private theorem box27686_6_gram334_checked : box27686_6_gram334.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram332_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram334_run box27686_6_gram334_left_eq box27686_6_gram334_right_eq box27686_6_gram335_checked box27686_6_gram342_checked

def box27686_6_gram332 : Tree 12 := .split 0 0x0 1 7 (-156819686716958) box27686_6_gram333 box27686_6_gram334
private theorem box27686_6_gram332_checked : box27686_6_gram332.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram308_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram332_run box27686_6_gram332_left_eq box27686_6_gram332_right_eq box27686_6_gram333_checked box27686_6_gram334_checked

def box27686_6_gram308 : Tree 12 := .split 0 0x0 1 10 (63891426070676) box27686_6_gram309 box27686_6_gram332
private theorem box27686_6_gram308_checked : box27686_6_gram308.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram307_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram308_run box27686_6_gram308_left_eq box27686_6_gram308_right_eq box27686_6_gram309_checked box27686_6_gram332_checked

private def box27686_6_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram307_right.bind (run row27686Orientation.signs 32 0x5021213032107132873192317031732121303210827391738073974021303210a27371327032974170317321213032109173713221303210923082302130321021733271))).map Grid.toRows)
private def box27686_6_gram351_run0 : Option (Grid 12) := box27686_6_gram351_run0Rows.map Grid.ofRows
private theorem box27686_6_gram351_run0_eq : (box27686_6_gram307_right.bind (run row27686Orientation.signs 32 0x5021213032107132873192317031732121303210827391738073974021303210a27371327032974170317321213032109173713221303210923082302130321021733271)) = box27686_6_gram351_run0 := by decide +kernel

private def box27686_6_gram351_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram351_run0.bind (run row27686Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box27686_6_gram351_run32 : Option (Grid 12) := box27686_6_gram351_run32Rows.map Grid.ofRows
private theorem box27686_6_gram351_run32_eq : (box27686_6_gram351_run0.bind (run row27686Orientation.signs 2 0x50212130)) = box27686_6_gram351_run32 := by decide +kernel

private theorem box27686_6_gram351_run : box27686_6_gram307_right.bind (run row27686Orientation.signs 34 0x5021213032107132873192317031732121303210827391738073974021303210a27371327032974170317321213032109173713221303210923082302130321021733271) = box27686_6_gram351_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x5021213032107132873192317031732121303210827391738073974021303210a27371327032974170317321213032109173713221303210923082302130321021733271 box27686_6_gram351_run0_eq (box27686_6_gram351_run32_eq)

private def box27686_6_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram351_run32 0 0 1 10 (63891426070676) false).map Grid.toRows)
private def box27686_6_gram351_left : Option (Grid 12) := box27686_6_gram351_leftRows.map Grid.ofRows
private theorem box27686_6_gram351_left_eq : splitChild? row27686Orientation.signs box27686_6_gram351_run32 0 0 1 10 (63891426070676) false = box27686_6_gram351_left := by decide +kernel

private def box27686_6_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram351_run32 0 0 1 10 (63891426070676) true).map Grid.toRows)
private def box27686_6_gram351_right : Option (Grid 12) := box27686_6_gram351_rightRows.map Grid.ofRows
private theorem box27686_6_gram351_right_eq : splitChild? row27686Orientation.signs box27686_6_gram351_run32 0 0 1 10 (63891426070676) true = box27686_6_gram351_right := by decide +kernel

private def box27686_6_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram351_left.bind (run row27686Orientation.signs 3 0x73a8a372a281))).map Grid.toRows)
private def box27686_6_gram352_run0 : Option (Grid 12) := box27686_6_gram352_run0Rows.map Grid.ofRows
private theorem box27686_6_gram352_run0_eq : (box27686_6_gram351_left.bind (run row27686Orientation.signs 3 0x73a8a372a281)) = box27686_6_gram352_run0 := by decide +kernel

private theorem box27686_6_gram352_run : box27686_6_gram351_left.bind (run row27686Orientation.signs 3 0x73a8a372a281) = box27686_6_gram352_run0 :=
  box27686_6_gram352_run0_eq

def box27686_6_gram352 : Tree 12 := .close 3 0x73a8a372a281
private theorem box27686_6_gram352_checked : box27686_6_gram352.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram351_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram352_run (by decide +kernel)

private def box27686_6_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram351_right.bind (run row27686Orientation.signs 8 0x40314351547175a1a4714371a2719830))).map Grid.toRows)
private def box27686_6_gram353_run0 : Option (Grid 12) := box27686_6_gram353_run0Rows.map Grid.ofRows
private theorem box27686_6_gram353_run0_eq : (box27686_6_gram351_right.bind (run row27686Orientation.signs 8 0x40314351547175a1a4714371a2719830)) = box27686_6_gram353_run0 := by decide +kernel

private theorem box27686_6_gram353_run : box27686_6_gram351_right.bind (run row27686Orientation.signs 8 0x40314351547175a1a4714371a2719830) = box27686_6_gram353_run0 :=
  box27686_6_gram353_run0_eq

private def box27686_6_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram353_run0 0 0 1 10 (87423006527693) false).map Grid.toRows)
private def box27686_6_gram353_left : Option (Grid 12) := box27686_6_gram353_leftRows.map Grid.ofRows
private theorem box27686_6_gram353_left_eq : splitChild? row27686Orientation.signs box27686_6_gram353_run0 0 0 1 10 (87423006527693) false = box27686_6_gram353_left := by decide +kernel

private def box27686_6_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram353_run0 0 0 1 10 (87423006527693) true).map Grid.toRows)
private def box27686_6_gram353_right : Option (Grid 12) := box27686_6_gram353_rightRows.map Grid.ofRows
private theorem box27686_6_gram353_right_eq : splitChild? row27686Orientation.signs box27686_6_gram353_run0 0 0 1 10 (87423006527693) true = box27686_6_gram353_right := by decide +kernel

private def box27686_6_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram353_left.bind (run row27686Orientation.signs 12 0xa09790a4a094a983a073983282a1a281a471a051a941a321))).map Grid.toRows)
private def box27686_6_gram354_run0 : Option (Grid 12) := box27686_6_gram354_run0Rows.map Grid.ofRows
private theorem box27686_6_gram354_run0_eq : (box27686_6_gram353_left.bind (run row27686Orientation.signs 12 0xa09790a4a094a983a073983282a1a281a471a051a941a321)) = box27686_6_gram354_run0 := by decide +kernel

private theorem box27686_6_gram354_run : box27686_6_gram353_left.bind (run row27686Orientation.signs 12 0xa09790a4a094a983a073983282a1a281a471a051a941a321) = box27686_6_gram354_run0 :=
  box27686_6_gram354_run0_eq

def box27686_6_gram354 : Tree 12 := .close 12 0xa09790a4a094a983a073983282a1a281a471a051a941a321
private theorem box27686_6_gram354_checked : box27686_6_gram354.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram353_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram354_run (by decide +kernel)

private def box27686_6_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram353_right.bind (run row27686Orientation.signs 11 0xa094a98398a0987087a3a983a073a051a941a341a321))).map Grid.toRows)
private def box27686_6_gram355_run0 : Option (Grid 12) := box27686_6_gram355_run0Rows.map Grid.ofRows
private theorem box27686_6_gram355_run0_eq : (box27686_6_gram353_right.bind (run row27686Orientation.signs 11 0xa094a98398a0987087a3a983a073a051a941a341a321)) = box27686_6_gram355_run0 := by decide +kernel

private theorem box27686_6_gram355_run : box27686_6_gram353_right.bind (run row27686Orientation.signs 11 0xa094a98398a0987087a3a983a073a051a941a341a321) = box27686_6_gram355_run0 :=
  box27686_6_gram355_run0_eq

def box27686_6_gram355 : Tree 12 := .close 11 0xa094a98398a0987087a3a983a073a051a941a341a321
private theorem box27686_6_gram355_checked : box27686_6_gram355.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram353_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram355_run (by decide +kernel)

def box27686_6_gram353 : Tree 12 := .split 8 0x40314351547175a1a4714371a2719830 1 10 (87423006527693) box27686_6_gram354 box27686_6_gram355
private theorem box27686_6_gram353_checked : box27686_6_gram353.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram351_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram353_run box27686_6_gram353_left_eq box27686_6_gram353_right_eq box27686_6_gram354_checked box27686_6_gram355_checked

def box27686_6_gram351 : Tree 12 := .split 34 0x5021213032107132873192317031732121303210827391738073974021303210a27371327032974170317321213032109173713221303210923082302130321021733271 1 10 (63891426070676) box27686_6_gram352 box27686_6_gram353
private theorem box27686_6_gram351_checked : box27686_6_gram351.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram307_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram351_run box27686_6_gram351_left_eq box27686_6_gram351_right_eq box27686_6_gram352_checked box27686_6_gram353_checked

def box27686_6_gram307 : Tree 12 := .split 0 0x0 3 7 (60163015743189) box27686_6_gram308 box27686_6_gram351
theorem box27686_6_gram307_checked : box27686_6_gram307.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram306_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram307_run box27686_6_gram307_left_eq box27686_6_gram307_right_eq box27686_6_gram308_checked box27686_6_gram351_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
