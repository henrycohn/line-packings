module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box11.Bounds

/-! # Gram checks for row 27034 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_11_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram382_left.bind (run row27034Orientation.signs 1 0x6320))).map Grid.toRows)
private def box27034_11_gram383_run0 : Option (Grid 12) := box27034_11_gram383_run0Rows.map Grid.ofRows
private theorem box27034_11_gram383_run0_eq : (box27034_11_gram382_left.bind (run row27034Orientation.signs 1 0x6320)) = box27034_11_gram383_run0 := by decide +kernel

private theorem box27034_11_gram383_run : box27034_11_gram382_left.bind (run row27034Orientation.signs 1 0x6320) = box27034_11_gram383_run0 :=
  box27034_11_gram383_run0_eq

private def box27034_11_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram383_run0 0 0 4 6 (-116858542213403) false).map Grid.toRows)
private def box27034_11_gram383_left : Option (Grid 12) := box27034_11_gram383_leftRows.map Grid.ofRows
private theorem box27034_11_gram383_left_eq : splitChild? row27034Orientation.signs box27034_11_gram383_run0 0 0 4 6 (-116858542213403) false = box27034_11_gram383_left := by decide +kernel

private def box27034_11_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram383_run0 0 0 4 6 (-116858542213403) true).map Grid.toRows)
private def box27034_11_gram383_right : Option (Grid 12) := box27034_11_gram383_rightRows.map Grid.ofRows
private theorem box27034_11_gram383_right_eq : splitChild? row27034Orientation.signs box27034_11_gram383_run0 0 0 4 6 (-116858542213403) true = box27034_11_gram383_right := by decide +kernel

private theorem box27034_11_gram384_run : box27034_11_gram383_left.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram383_left :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram383_left

private def box27034_11_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram383_left 0 0 0 11 (161436592998150) false).map Grid.toRows)
private def box27034_11_gram384_left : Option (Grid 12) := box27034_11_gram384_leftRows.map Grid.ofRows
private theorem box27034_11_gram384_left_eq : splitChild? row27034Orientation.signs box27034_11_gram383_left 0 0 0 11 (161436592998150) false = box27034_11_gram384_left := by decide +kernel

private def box27034_11_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram383_left 0 0 0 11 (161436592998150) true).map Grid.toRows)
private def box27034_11_gram384_right : Option (Grid 12) := box27034_11_gram384_rightRows.map Grid.ofRows
private theorem box27034_11_gram384_right_eq : splitChild? row27034Orientation.signs box27034_11_gram383_left 0 0 0 11 (161436592998150) true = box27034_11_gram384_right := by decide +kernel

private theorem box27034_11_gram385_run : box27034_11_gram384_left.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram384_left :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram384_left

private def box27034_11_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram384_left 0 0 0 6 (71177256309250) false).map Grid.toRows)
private def box27034_11_gram385_left : Option (Grid 12) := box27034_11_gram385_leftRows.map Grid.ofRows
private theorem box27034_11_gram385_left_eq : splitChild? row27034Orientation.signs box27034_11_gram384_left 0 0 0 6 (71177256309250) false = box27034_11_gram385_left := by decide +kernel

private def box27034_11_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram384_left 0 0 0 6 (71177256309250) true).map Grid.toRows)
private def box27034_11_gram385_right : Option (Grid 12) := box27034_11_gram385_rightRows.map Grid.ofRows
private theorem box27034_11_gram385_right_eq : splitChild? row27034Orientation.signs box27034_11_gram384_left 0 0 0 6 (71177256309250) true = box27034_11_gram385_right := by decide +kernel

private theorem box27034_11_gram386_run : box27034_11_gram385_left.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram385_left :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram385_left

private def box27034_11_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram385_left 0 0 4 6 (-162539828117555) false).map Grid.toRows)
private def box27034_11_gram386_left : Option (Grid 12) := box27034_11_gram386_leftRows.map Grid.ofRows
private theorem box27034_11_gram386_left_eq : splitChild? row27034Orientation.signs box27034_11_gram385_left 0 0 4 6 (-162539828117555) false = box27034_11_gram386_left := by decide +kernel

private def box27034_11_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram385_left 0 0 4 6 (-162539828117555) true).map Grid.toRows)
private def box27034_11_gram386_right : Option (Grid 12) := box27034_11_gram386_rightRows.map Grid.ofRows
private theorem box27034_11_gram386_right_eq : splitChild? row27034Orientation.signs box27034_11_gram385_left 0 0 4 6 (-162539828117555) true = box27034_11_gram386_right := by decide +kernel

private def box27034_11_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram386_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_11_gram387_run0 : Option (Grid 12) := box27034_11_gram387_run0Rows.map Grid.ofRows
private theorem box27034_11_gram387_run0_eq : (box27034_11_gram386_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_11_gram387_run0 := by decide +kernel

private theorem box27034_11_gram387_run : box27034_11_gram386_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_11_gram387_run0 :=
  box27034_11_gram387_run0_eq

private def box27034_11_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram387_run0 0 0 0 11 (138044332486371) false).map Grid.toRows)
private def box27034_11_gram387_left : Option (Grid 12) := box27034_11_gram387_leftRows.map Grid.ofRows
private theorem box27034_11_gram387_left_eq : splitChild? row27034Orientation.signs box27034_11_gram387_run0 0 0 0 11 (138044332486371) false = box27034_11_gram387_left := by decide +kernel

private def box27034_11_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram387_run0 0 0 0 11 (138044332486371) true).map Grid.toRows)
private def box27034_11_gram387_right : Option (Grid 12) := box27034_11_gram387_rightRows.map Grid.ofRows
private theorem box27034_11_gram387_right_eq : splitChild? row27034Orientation.signs box27034_11_gram387_run0 0 0 0 11 (138044332486371) true = box27034_11_gram387_right := by decide +kernel

private def box27034_11_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram387_left.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_11_gram388_run0 : Option (Grid 12) := box27034_11_gram388_run0Rows.map Grid.ofRows
private theorem box27034_11_gram388_run0_eq : (box27034_11_gram387_left.bind (run row27034Orientation.signs 1 0xb310)) = box27034_11_gram388_run0 := by decide +kernel

private theorem box27034_11_gram388_run : box27034_11_gram387_left.bind (run row27034Orientation.signs 1 0xb310) = box27034_11_gram388_run0 :=
  box27034_11_gram388_run0_eq

private def box27034_11_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram388_run0 0 0 0 6 (48336613357174) false).map Grid.toRows)
private def box27034_11_gram388_left : Option (Grid 12) := box27034_11_gram388_leftRows.map Grid.ofRows
private theorem box27034_11_gram388_left_eq : splitChild? row27034Orientation.signs box27034_11_gram388_run0 0 0 0 6 (48336613357174) false = box27034_11_gram388_left := by decide +kernel

private def box27034_11_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram388_run0 0 0 0 6 (48336613357174) true).map Grid.toRows)
private def box27034_11_gram388_right : Option (Grid 12) := box27034_11_gram388_rightRows.map Grid.ofRows
private theorem box27034_11_gram388_right_eq : splitChild? row27034Orientation.signs box27034_11_gram388_run0 0 0 0 6 (48336613357174) true = box27034_11_gram388_right := by decide +kernel

private def box27034_11_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram388_left.bind (run row27034Orientation.signs 6 0x9043906292b69364b2606340))).map Grid.toRows)
private def box27034_11_gram389_run0 : Option (Grid 12) := box27034_11_gram389_run0Rows.map Grid.ofRows
private theorem box27034_11_gram389_run0_eq : (box27034_11_gram388_left.bind (run row27034Orientation.signs 6 0x9043906292b69364b2606340)) = box27034_11_gram389_run0 := by decide +kernel

private theorem box27034_11_gram389_run : box27034_11_gram388_left.bind (run row27034Orientation.signs 6 0x9043906292b69364b2606340) = box27034_11_gram389_run0 :=
  box27034_11_gram389_run0_eq

private def box27034_11_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram389_run0 0 0 4 6 (-185380471069631) false).map Grid.toRows)
private def box27034_11_gram389_left : Option (Grid 12) := box27034_11_gram389_leftRows.map Grid.ofRows
private theorem box27034_11_gram389_left_eq : splitChild? row27034Orientation.signs box27034_11_gram389_run0 0 0 4 6 (-185380471069631) false = box27034_11_gram389_left := by decide +kernel

private def box27034_11_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram389_run0 0 0 4 6 (-185380471069631) true).map Grid.toRows)
private def box27034_11_gram389_right : Option (Grid 12) := box27034_11_gram389_rightRows.map Grid.ofRows
private theorem box27034_11_gram389_right_eq : splitChild? row27034Orientation.signs box27034_11_gram389_run0 0 0 4 6 (-185380471069631) true = box27034_11_gram389_right := by decide +kernel

private def box27034_11_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram389_left.bind (run row27034Orientation.signs 7 0x9031936063409140639493649064))).map Grid.toRows)
private def box27034_11_gram390_run0 : Option (Grid 12) := box27034_11_gram390_run0Rows.map Grid.ofRows
private theorem box27034_11_gram390_run0_eq : (box27034_11_gram389_left.bind (run row27034Orientation.signs 7 0x9031936063409140639493649064)) = box27034_11_gram390_run0 := by decide +kernel

private theorem box27034_11_gram390_run : box27034_11_gram389_left.bind (run row27034Orientation.signs 7 0x9031936063409140639493649064) = box27034_11_gram390_run0 :=
  box27034_11_gram390_run0_eq

def box27034_11_gram390 : Tree 12 := .close 7 0x9031936063409140639493649064
private theorem box27034_11_gram390_checked : box27034_11_gram390.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram389_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram390_run (by decide +kernel)

private def box27034_11_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram389_right.bind (run row27034Orientation.signs 2 0xb054b460))).map Grid.toRows)
private def box27034_11_gram391_run0 : Option (Grid 12) := box27034_11_gram391_run0Rows.map Grid.ofRows
private theorem box27034_11_gram391_run0_eq : (box27034_11_gram389_right.bind (run row27034Orientation.signs 2 0xb054b460)) = box27034_11_gram391_run0 := by decide +kernel

private theorem box27034_11_gram391_run : box27034_11_gram389_right.bind (run row27034Orientation.signs 2 0xb054b460) = box27034_11_gram391_run0 :=
  box27034_11_gram391_run0_eq

def box27034_11_gram391 : Tree 12 := .close 2 0xb054b460
private theorem box27034_11_gram391_checked : box27034_11_gram391.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram389_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram391_run (by decide +kernel)

def box27034_11_gram389 : Tree 12 := .split 6 0x9043906292b69364b2606340 4 6 (-185380471069631) box27034_11_gram390 box27034_11_gram391
private theorem box27034_11_gram389_checked : box27034_11_gram389.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram388_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram389_run box27034_11_gram389_left_eq box27034_11_gram389_right_eq box27034_11_gram390_checked box27034_11_gram391_checked

private theorem box27034_11_gram392_run : box27034_11_gram388_right.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram388_right :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram388_right

private def box27034_11_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram388_right 0 0 4 6 (-185380471069631) false).map Grid.toRows)
private def box27034_11_gram392_left : Option (Grid 12) := box27034_11_gram392_leftRows.map Grid.ofRows
private theorem box27034_11_gram392_left_eq : splitChild? row27034Orientation.signs box27034_11_gram388_right 0 0 4 6 (-185380471069631) false = box27034_11_gram392_left := by decide +kernel

private def box27034_11_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram388_right 0 0 4 6 (-185380471069631) true).map Grid.toRows)
private def box27034_11_gram392_right : Option (Grid 12) := box27034_11_gram392_rightRows.map Grid.ofRows
private theorem box27034_11_gram392_right_eq : splitChild? row27034Orientation.signs box27034_11_gram388_right 0 0 4 6 (-185380471069631) true = box27034_11_gram392_right := by decide +kernel

private def box27034_11_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram392_left.bind (run row27034Orientation.signs 5 0xb463b4606340b4966394))).map Grid.toRows)
private def box27034_11_gram393_run0 : Option (Grid 12) := box27034_11_gram393_run0Rows.map Grid.ofRows
private theorem box27034_11_gram393_run0_eq : (box27034_11_gram392_left.bind (run row27034Orientation.signs 5 0xb463b4606340b4966394)) = box27034_11_gram393_run0 := by decide +kernel

private theorem box27034_11_gram393_run : box27034_11_gram392_left.bind (run row27034Orientation.signs 5 0xb463b4606340b4966394) = box27034_11_gram393_run0 :=
  box27034_11_gram393_run0_eq

def box27034_11_gram393 : Tree 12 := .close 5 0xb463b4606340b4966394
private theorem box27034_11_gram393_checked : box27034_11_gram393.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram392_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram393_run (by decide +kernel)

private def box27034_11_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram392_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_11_gram394_run0 : Option (Grid 12) := box27034_11_gram394_run0Rows.map Grid.ofRows
private theorem box27034_11_gram394_run0_eq : (box27034_11_gram392_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_11_gram394_run0 := by decide +kernel

private theorem box27034_11_gram394_run : box27034_11_gram392_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_11_gram394_run0 :=
  box27034_11_gram394_run0_eq

def box27034_11_gram394 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_11_gram394_checked : box27034_11_gram394.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram392_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram394_run (by decide +kernel)

def box27034_11_gram392 : Tree 12 := .split 0 0x0 4 6 (-185380471069631) box27034_11_gram393 box27034_11_gram394
private theorem box27034_11_gram392_checked : box27034_11_gram392.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram388_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram392_run box27034_11_gram392_left_eq box27034_11_gram392_right_eq box27034_11_gram393_checked box27034_11_gram394_checked

def box27034_11_gram388 : Tree 12 := .split 1 0xb310 0 6 (48336613357174) box27034_11_gram389 box27034_11_gram392
private theorem box27034_11_gram388_checked : box27034_11_gram388.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram387_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram388_run box27034_11_gram388_left_eq box27034_11_gram388_right_eq box27034_11_gram389_checked box27034_11_gram392_checked

private def box27034_11_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram387_right.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_11_gram395_run0 : Option (Grid 12) := box27034_11_gram395_run0Rows.map Grid.ofRows
private theorem box27034_11_gram395_run0_eq : (box27034_11_gram387_right.bind (run row27034Orientation.signs 1 0xb310)) = box27034_11_gram395_run0 := by decide +kernel

private theorem box27034_11_gram395_run : box27034_11_gram387_right.bind (run row27034Orientation.signs 1 0xb310) = box27034_11_gram395_run0 :=
  box27034_11_gram395_run0_eq

private def box27034_11_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram395_run0 0 0 0 6 (48336613357174) false).map Grid.toRows)
private def box27034_11_gram395_left : Option (Grid 12) := box27034_11_gram395_leftRows.map Grid.ofRows
private theorem box27034_11_gram395_left_eq : splitChild? row27034Orientation.signs box27034_11_gram395_run0 0 0 0 6 (48336613357174) false = box27034_11_gram395_left := by decide +kernel

private def box27034_11_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram395_run0 0 0 0 6 (48336613357174) true).map Grid.toRows)
private def box27034_11_gram395_right : Option (Grid 12) := box27034_11_gram395_rightRows.map Grid.ofRows
private theorem box27034_11_gram395_right_eq : splitChild? row27034Orientation.signs box27034_11_gram395_run0 0 0 0 6 (48336613357174) true = box27034_11_gram395_right := by decide +kernel

private def box27034_11_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram395_left.bind (run row27034Orientation.signs 6 0x9043906292b69364b2606340))).map Grid.toRows)
private def box27034_11_gram396_run0 : Option (Grid 12) := box27034_11_gram396_run0Rows.map Grid.ofRows
private theorem box27034_11_gram396_run0_eq : (box27034_11_gram395_left.bind (run row27034Orientation.signs 6 0x9043906292b69364b2606340)) = box27034_11_gram396_run0 := by decide +kernel

private theorem box27034_11_gram396_run : box27034_11_gram395_left.bind (run row27034Orientation.signs 6 0x9043906292b69364b2606340) = box27034_11_gram396_run0 :=
  box27034_11_gram396_run0_eq

private def box27034_11_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram396_run0 0 0 4 6 (-185380471069631) false).map Grid.toRows)
private def box27034_11_gram396_left : Option (Grid 12) := box27034_11_gram396_leftRows.map Grid.ofRows
private theorem box27034_11_gram396_left_eq : splitChild? row27034Orientation.signs box27034_11_gram396_run0 0 0 4 6 (-185380471069631) false = box27034_11_gram396_left := by decide +kernel

private def box27034_11_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram396_run0 0 0 4 6 (-185380471069631) true).map Grid.toRows)
private def box27034_11_gram396_right : Option (Grid 12) := box27034_11_gram396_rightRows.map Grid.ofRows
private theorem box27034_11_gram396_right_eq : splitChild? row27034Orientation.signs box27034_11_gram396_run0 0 0 4 6 (-185380471069631) true = box27034_11_gram396_right := by decide +kernel

private def box27034_11_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram396_left.bind (run row27034Orientation.signs 7 0x9031936063409140639493649064))).map Grid.toRows)
private def box27034_11_gram397_run0 : Option (Grid 12) := box27034_11_gram397_run0Rows.map Grid.ofRows
private theorem box27034_11_gram397_run0_eq : (box27034_11_gram396_left.bind (run row27034Orientation.signs 7 0x9031936063409140639493649064)) = box27034_11_gram397_run0 := by decide +kernel

private theorem box27034_11_gram397_run : box27034_11_gram396_left.bind (run row27034Orientation.signs 7 0x9031936063409140639493649064) = box27034_11_gram397_run0 :=
  box27034_11_gram397_run0_eq

def box27034_11_gram397 : Tree 12 := .close 7 0x9031936063409140639493649064
private theorem box27034_11_gram397_checked : box27034_11_gram397.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram396_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram397_run (by decide +kernel)

private def box27034_11_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram396_right.bind (run row27034Orientation.signs 2 0xb364b460))).map Grid.toRows)
private def box27034_11_gram398_run0 : Option (Grid 12) := box27034_11_gram398_run0Rows.map Grid.ofRows
private theorem box27034_11_gram398_run0_eq : (box27034_11_gram396_right.bind (run row27034Orientation.signs 2 0xb364b460)) = box27034_11_gram398_run0 := by decide +kernel

private theorem box27034_11_gram398_run : box27034_11_gram396_right.bind (run row27034Orientation.signs 2 0xb364b460) = box27034_11_gram398_run0 :=
  box27034_11_gram398_run0_eq

def box27034_11_gram398 : Tree 12 := .close 2 0xb364b460
private theorem box27034_11_gram398_checked : box27034_11_gram398.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram396_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram398_run (by decide +kernel)

def box27034_11_gram396 : Tree 12 := .split 6 0x9043906292b69364b2606340 4 6 (-185380471069631) box27034_11_gram397 box27034_11_gram398
private theorem box27034_11_gram396_checked : box27034_11_gram396.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram395_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram396_run box27034_11_gram396_left_eq box27034_11_gram396_right_eq box27034_11_gram397_checked box27034_11_gram398_checked

private theorem box27034_11_gram399_run : box27034_11_gram395_right.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram395_right :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram395_right

private def box27034_11_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram395_right 0 0 4 6 (-185380471069631) false).map Grid.toRows)
private def box27034_11_gram399_left : Option (Grid 12) := box27034_11_gram399_leftRows.map Grid.ofRows
private theorem box27034_11_gram399_left_eq : splitChild? row27034Orientation.signs box27034_11_gram395_right 0 0 4 6 (-185380471069631) false = box27034_11_gram399_left := by decide +kernel

private def box27034_11_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram395_right 0 0 4 6 (-185380471069631) true).map Grid.toRows)
private def box27034_11_gram399_right : Option (Grid 12) := box27034_11_gram399_rightRows.map Grid.ofRows
private theorem box27034_11_gram399_right_eq : splitChild? row27034Orientation.signs box27034_11_gram395_right 0 0 4 6 (-185380471069631) true = box27034_11_gram399_right := by decide +kernel

private def box27034_11_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram399_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394))).map Grid.toRows)
private def box27034_11_gram400_run0 : Option (Grid 12) := box27034_11_gram400_run0Rows.map Grid.ofRows
private theorem box27034_11_gram400_run0_eq : (box27034_11_gram399_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394)) = box27034_11_gram400_run0 := by decide +kernel

private theorem box27034_11_gram400_run : box27034_11_gram399_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394) = box27034_11_gram400_run0 :=
  box27034_11_gram400_run0_eq

def box27034_11_gram400 : Tree 12 := .close 4 0xb364b460b4966394
private theorem box27034_11_gram400_checked : box27034_11_gram400.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram399_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram400_run (by decide +kernel)

private def box27034_11_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram399_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_11_gram401_run0 : Option (Grid 12) := box27034_11_gram401_run0Rows.map Grid.ofRows
private theorem box27034_11_gram401_run0_eq : (box27034_11_gram399_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_11_gram401_run0 := by decide +kernel

private theorem box27034_11_gram401_run : box27034_11_gram399_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_11_gram401_run0 :=
  box27034_11_gram401_run0_eq

def box27034_11_gram401 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_11_gram401_checked : box27034_11_gram401.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram399_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram401_run (by decide +kernel)

def box27034_11_gram399 : Tree 12 := .split 0 0x0 4 6 (-185380471069631) box27034_11_gram400 box27034_11_gram401
private theorem box27034_11_gram399_checked : box27034_11_gram399.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram395_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram399_run box27034_11_gram399_left_eq box27034_11_gram399_right_eq box27034_11_gram400_checked box27034_11_gram401_checked

def box27034_11_gram395 : Tree 12 := .split 1 0xb310 0 6 (48336613357174) box27034_11_gram396 box27034_11_gram399
private theorem box27034_11_gram395_checked : box27034_11_gram395.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram387_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram395_run box27034_11_gram395_left_eq box27034_11_gram395_right_eq box27034_11_gram396_checked box27034_11_gram399_checked

def box27034_11_gram387 : Tree 12 := .split 2 0xb4966394 0 11 (138044332486371) box27034_11_gram388 box27034_11_gram395
private theorem box27034_11_gram387_checked : box27034_11_gram387.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram386_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram387_run box27034_11_gram387_left_eq box27034_11_gram387_right_eq box27034_11_gram388_checked box27034_11_gram395_checked

private theorem box27034_11_gram402_run : box27034_11_gram386_right.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram386_right :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram386_right

private def box27034_11_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram386_right 0 0 0 11 (138044332486371) false).map Grid.toRows)
private def box27034_11_gram402_left : Option (Grid 12) := box27034_11_gram402_leftRows.map Grid.ofRows
private theorem box27034_11_gram402_left_eq : splitChild? row27034Orientation.signs box27034_11_gram386_right 0 0 0 11 (138044332486371) false = box27034_11_gram402_left := by decide +kernel

private def box27034_11_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram386_right 0 0 0 11 (138044332486371) true).map Grid.toRows)
private def box27034_11_gram402_right : Option (Grid 12) := box27034_11_gram402_rightRows.map Grid.ofRows
private theorem box27034_11_gram402_right_eq : splitChild? row27034Orientation.signs box27034_11_gram386_right 0 0 0 11 (138044332486371) true = box27034_11_gram402_right := by decide +kernel

private def box27034_11_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram402_left.bind (run row27034Orientation.signs 4 0xb430b130b410b310))).map Grid.toRows)
private def box27034_11_gram403_run0 : Option (Grid 12) := box27034_11_gram403_run0Rows.map Grid.ofRows
private theorem box27034_11_gram403_run0_eq : (box27034_11_gram402_left.bind (run row27034Orientation.signs 4 0xb430b130b410b310)) = box27034_11_gram403_run0 := by decide +kernel

private theorem box27034_11_gram403_run : box27034_11_gram402_left.bind (run row27034Orientation.signs 4 0xb430b130b410b310) = box27034_11_gram403_run0 :=
  box27034_11_gram403_run0_eq

private def box27034_11_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram403_run0 0 0 0 6 (48336613357174) false).map Grid.toRows)
private def box27034_11_gram403_left : Option (Grid 12) := box27034_11_gram403_leftRows.map Grid.ofRows
private theorem box27034_11_gram403_left_eq : splitChild? row27034Orientation.signs box27034_11_gram403_run0 0 0 0 6 (48336613357174) false = box27034_11_gram403_left := by decide +kernel

private def box27034_11_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram403_run0 0 0 0 6 (48336613357174) true).map Grid.toRows)
private def box27034_11_gram403_right : Option (Grid 12) := box27034_11_gram403_rightRows.map Grid.ofRows
private theorem box27034_11_gram403_right_eq : splitChild? row27034Orientation.signs box27034_11_gram403_run0 0 0 0 6 (48336613357174) true = box27034_11_gram403_right := by decide +kernel

private def box27034_11_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram403_left.bind (run row27034Orientation.signs 6 0x6430631063b461b461b0b460))).map Grid.toRows)
private def box27034_11_gram404_run0 : Option (Grid 12) := box27034_11_gram404_run0Rows.map Grid.ofRows
private theorem box27034_11_gram404_run0_eq : (box27034_11_gram403_left.bind (run row27034Orientation.signs 6 0x6430631063b461b461b0b460)) = box27034_11_gram404_run0 := by decide +kernel

private theorem box27034_11_gram404_run : box27034_11_gram403_left.bind (run row27034Orientation.signs 6 0x6430631063b461b461b0b460) = box27034_11_gram404_run0 :=
  box27034_11_gram404_run0_eq

def box27034_11_gram404 : Tree 12 := .close 6 0x6430631063b461b461b0b460
private theorem box27034_11_gram404_checked : box27034_11_gram404.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram403_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram404_run (by decide +kernel)

private def box27034_11_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram403_right.bind (run row27034Orientation.signs 6 0x6340631063b461b461b0b460))).map Grid.toRows)
private def box27034_11_gram405_run0 : Option (Grid 12) := box27034_11_gram405_run0Rows.map Grid.ofRows
private theorem box27034_11_gram405_run0_eq : (box27034_11_gram403_right.bind (run row27034Orientation.signs 6 0x6340631063b461b461b0b460)) = box27034_11_gram405_run0 := by decide +kernel

private theorem box27034_11_gram405_run : box27034_11_gram403_right.bind (run row27034Orientation.signs 6 0x6340631063b461b461b0b460) = box27034_11_gram405_run0 :=
  box27034_11_gram405_run0_eq

def box27034_11_gram405 : Tree 12 := .close 6 0x6340631063b461b461b0b460
private theorem box27034_11_gram405_checked : box27034_11_gram405.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram403_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram405_run (by decide +kernel)

def box27034_11_gram403 : Tree 12 := .split 4 0xb430b130b410b310 0 6 (48336613357174) box27034_11_gram404 box27034_11_gram405
private theorem box27034_11_gram403_checked : box27034_11_gram403.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram402_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram403_run box27034_11_gram403_left_eq box27034_11_gram403_right_eq box27034_11_gram404_checked box27034_11_gram405_checked

private def box27034_11_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram402_right.bind (run row27034Orientation.signs 32 0xb394b9649364b463b46263816341423161b08640b1402140321084b642b661438043b462423121b08640b140321042b663b484b380b363b021b0b460b260b430b130b410b310))).map Grid.toRows)
private def box27034_11_gram406_run0 : Option (Grid 12) := box27034_11_gram406_run0Rows.map Grid.ofRows
private theorem box27034_11_gram406_run0_eq : (box27034_11_gram402_right.bind (run row27034Orientation.signs 32 0xb394b9649364b463b46263816341423161b08640b1402140321084b642b661438043b462423121b08640b140321042b663b484b380b363b021b0b460b260b430b130b410b310)) = box27034_11_gram406_run0 := by decide +kernel

private def box27034_11_gram406_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram406_run0.bind (run row27034Orientation.signs 3 0xb394b9649364))).map Grid.toRows)
private def box27034_11_gram406_run32 : Option (Grid 12) := box27034_11_gram406_run32Rows.map Grid.ofRows
private theorem box27034_11_gram406_run32_eq : (box27034_11_gram406_run0.bind (run row27034Orientation.signs 3 0xb394b9649364)) = box27034_11_gram406_run32 := by decide +kernel

private theorem box27034_11_gram406_run : box27034_11_gram402_right.bind (run row27034Orientation.signs 35 0xb394b9649364b463b46263816341423161b08640b1402140321084b642b661438043b462423121b08640b140321042b663b484b380b363b021b0b460b260b430b130b410b310) = box27034_11_gram406_run32 :=
  run_from_eq row27034Orientation.signs 32 3 0xb394b9649364b463b46263816341423161b08640b1402140321084b642b661438043b462423121b08640b140321042b663b484b380b363b021b0b460b260b430b130b410b310 box27034_11_gram406_run0_eq (box27034_11_gram406_run32_eq)

def box27034_11_gram406 : Tree 12 := .close 35 0xb394b9649364b463b46263816341423161b08640b1402140321084b642b661438043b462423121b08640b140321042b663b484b380b363b021b0b460b260b430b130b410b310
private theorem box27034_11_gram406_checked : box27034_11_gram406.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram402_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram406_run (by decide +kernel)

def box27034_11_gram402 : Tree 12 := .split 0 0x0 0 11 (138044332486371) box27034_11_gram403 box27034_11_gram406
private theorem box27034_11_gram402_checked : box27034_11_gram402.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram386_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram402_run box27034_11_gram402_left_eq box27034_11_gram402_right_eq box27034_11_gram403_checked box27034_11_gram406_checked

def box27034_11_gram386 : Tree 12 := .split 0 0x0 4 6 (-162539828117555) box27034_11_gram387 box27034_11_gram402
private theorem box27034_11_gram386_checked : box27034_11_gram386.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram385_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram386_run box27034_11_gram386_left_eq box27034_11_gram386_right_eq box27034_11_gram387_checked box27034_11_gram402_checked

private theorem box27034_11_gram407_run : box27034_11_gram385_right.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram385_right :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram385_right

private def box27034_11_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram385_right 0 0 4 6 (-162539828117555) false).map Grid.toRows)
private def box27034_11_gram407_left : Option (Grid 12) := box27034_11_gram407_leftRows.map Grid.ofRows
private theorem box27034_11_gram407_left_eq : splitChild? row27034Orientation.signs box27034_11_gram385_right 0 0 4 6 (-162539828117555) false = box27034_11_gram407_left := by decide +kernel

private def box27034_11_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram385_right 0 0 4 6 (-162539828117555) true).map Grid.toRows)
private def box27034_11_gram407_right : Option (Grid 12) := box27034_11_gram407_rightRows.map Grid.ofRows
private theorem box27034_11_gram407_right_eq : splitChild? row27034Orientation.signs box27034_11_gram385_right 0 0 4 6 (-162539828117555) true = box27034_11_gram407_right := by decide +kernel

private def box27034_11_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram407_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_11_gram408_run0 : Option (Grid 12) := box27034_11_gram408_run0Rows.map Grid.ofRows
private theorem box27034_11_gram408_run0_eq : (box27034_11_gram407_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_11_gram408_run0 := by decide +kernel

private theorem box27034_11_gram408_run : box27034_11_gram407_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_11_gram408_run0 :=
  box27034_11_gram408_run0_eq

private def box27034_11_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram408_run0 0 0 0 11 (138044332486371) false).map Grid.toRows)
private def box27034_11_gram408_left : Option (Grid 12) := box27034_11_gram408_leftRows.map Grid.ofRows
private theorem box27034_11_gram408_left_eq : splitChild? row27034Orientation.signs box27034_11_gram408_run0 0 0 0 11 (138044332486371) false = box27034_11_gram408_left := by decide +kernel

private def box27034_11_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram408_run0 0 0 0 11 (138044332486371) true).map Grid.toRows)
private def box27034_11_gram408_right : Option (Grid 12) := box27034_11_gram408_rightRows.map Grid.ofRows
private theorem box27034_11_gram408_right_eq : splitChild? row27034Orientation.signs box27034_11_gram408_run0 0 0 0 11 (138044332486371) true = box27034_11_gram408_right := by decide +kernel

private def box27034_11_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram408_left.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_11_gram409_run0 : Option (Grid 12) := box27034_11_gram409_run0Rows.map Grid.ofRows
private theorem box27034_11_gram409_run0_eq : (box27034_11_gram408_left.bind (run row27034Orientation.signs 1 0xb310)) = box27034_11_gram409_run0 := by decide +kernel

private theorem box27034_11_gram409_run : box27034_11_gram408_left.bind (run row27034Orientation.signs 1 0xb310) = box27034_11_gram409_run0 :=
  box27034_11_gram409_run0_eq

private def box27034_11_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram409_run0 0 0 0 6 (94017899261326) false).map Grid.toRows)
private def box27034_11_gram409_left : Option (Grid 12) := box27034_11_gram409_leftRows.map Grid.ofRows
private theorem box27034_11_gram409_left_eq : splitChild? row27034Orientation.signs box27034_11_gram409_run0 0 0 0 6 (94017899261326) false = box27034_11_gram409_left := by decide +kernel

private def box27034_11_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram409_run0 0 0 0 6 (94017899261326) true).map Grid.toRows)
private def box27034_11_gram409_right : Option (Grid 12) := box27034_11_gram409_rightRows.map Grid.ofRows
private theorem box27034_11_gram409_right_eq : splitChild? row27034Orientation.signs box27034_11_gram409_run0 0 0 0 6 (94017899261326) true = box27034_11_gram409_right := by decide +kernel

private theorem box27034_11_gram410_run : box27034_11_gram409_left.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram409_left :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram409_left

private def box27034_11_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram409_left 0 0 4 6 (-185380471069631) false).map Grid.toRows)
private def box27034_11_gram410_left : Option (Grid 12) := box27034_11_gram410_leftRows.map Grid.ofRows
private theorem box27034_11_gram410_left_eq : splitChild? row27034Orientation.signs box27034_11_gram409_left 0 0 4 6 (-185380471069631) false = box27034_11_gram410_left := by decide +kernel

private def box27034_11_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram409_left 0 0 4 6 (-185380471069631) true).map Grid.toRows)
private def box27034_11_gram410_right : Option (Grid 12) := box27034_11_gram410_rightRows.map Grid.ofRows
private theorem box27034_11_gram410_right_eq : splitChild? row27034Orientation.signs box27034_11_gram409_left 0 0 4 6 (-185380471069631) true = box27034_11_gram410_right := by decide +kernel

private def box27034_11_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram410_left.bind (run row27034Orientation.signs 9 0x60949064904390b69364b963634063949364))).map Grid.toRows)
private def box27034_11_gram411_run0 : Option (Grid 12) := box27034_11_gram411_run0Rows.map Grid.ofRows
private theorem box27034_11_gram411_run0_eq : (box27034_11_gram410_left.bind (run row27034Orientation.signs 9 0x60949064904390b69364b963634063949364)) = box27034_11_gram411_run0 := by decide +kernel

private theorem box27034_11_gram411_run : box27034_11_gram410_left.bind (run row27034Orientation.signs 9 0x60949064904390b69364b963634063949364) = box27034_11_gram411_run0 :=
  box27034_11_gram411_run0_eq

def box27034_11_gram411 : Tree 12 := .close 9 0x60949064904390b69364b963634063949364
private theorem box27034_11_gram411_checked : box27034_11_gram411.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram410_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram411_run (by decide +kernel)

private def box27034_11_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram410_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_11_gram412_run0 : Option (Grid 12) := box27034_11_gram412_run0Rows.map Grid.ofRows
private theorem box27034_11_gram412_run0_eq : (box27034_11_gram410_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_11_gram412_run0 := by decide +kernel

private theorem box27034_11_gram412_run : box27034_11_gram410_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_11_gram412_run0 :=
  box27034_11_gram412_run0_eq

def box27034_11_gram412 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_11_gram412_checked : box27034_11_gram412.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram410_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram412_run (by decide +kernel)

def box27034_11_gram410 : Tree 12 := .split 0 0x0 4 6 (-185380471069631) box27034_11_gram411 box27034_11_gram412
private theorem box27034_11_gram410_checked : box27034_11_gram410.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram409_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram410_run box27034_11_gram410_left_eq box27034_11_gram410_right_eq box27034_11_gram411_checked box27034_11_gram412_checked

private def box27034_11_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram409_right.bind (run row27034Orientation.signs 2 0xb2606120))).map Grid.toRows)
private def box27034_11_gram413_run0 : Option (Grid 12) := box27034_11_gram413_run0Rows.map Grid.ofRows
private theorem box27034_11_gram413_run0_eq : (box27034_11_gram409_right.bind (run row27034Orientation.signs 2 0xb2606120)) = box27034_11_gram413_run0 := by decide +kernel

private theorem box27034_11_gram413_run : box27034_11_gram409_right.bind (run row27034Orientation.signs 2 0xb2606120) = box27034_11_gram413_run0 :=
  box27034_11_gram413_run0_eq

private def box27034_11_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram413_run0 0 0 4 6 (-185380471069631) false).map Grid.toRows)
private def box27034_11_gram413_left : Option (Grid 12) := box27034_11_gram413_leftRows.map Grid.ofRows
private theorem box27034_11_gram413_left_eq : splitChild? row27034Orientation.signs box27034_11_gram413_run0 0 0 4 6 (-185380471069631) false = box27034_11_gram413_left := by decide +kernel

private def box27034_11_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram413_run0 0 0 4 6 (-185380471069631) true).map Grid.toRows)
private def box27034_11_gram413_right : Option (Grid 12) := box27034_11_gram413_rightRows.map Grid.ofRows
private theorem box27034_11_gram413_right_eq : splitChild? row27034Orientation.signs box27034_11_gram413_run0 0 0 4 6 (-185380471069631) true = box27034_11_gram413_right := by decide +kernel

private def box27034_11_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram413_left.bind (run row27034Orientation.signs 26 0x1094906491629062604292314231903191b0214090b6429692b3b96390639143423132104296936421b0b140b496639463406140))).map Grid.toRows)
private def box27034_11_gram414_run0 : Option (Grid 12) := box27034_11_gram414_run0Rows.map Grid.ofRows
private theorem box27034_11_gram414_run0_eq : (box27034_11_gram413_left.bind (run row27034Orientation.signs 26 0x1094906491629062604292314231903191b0214090b6429692b3b96390639143423132104296936421b0b140b496639463406140)) = box27034_11_gram414_run0 := by decide +kernel

private theorem box27034_11_gram414_run : box27034_11_gram413_left.bind (run row27034Orientation.signs 26 0x1094906491629062604292314231903191b0214090b6429692b3b96390639143423132104296936421b0b140b496639463406140) = box27034_11_gram414_run0 :=
  box27034_11_gram414_run0_eq

def box27034_11_gram414 : Tree 12 := .close 26 0x1094906491629062604292314231903191b0214090b6429692b3b96390639143423132104296936421b0b140b496639463406140
private theorem box27034_11_gram414_checked : box27034_11_gram414.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram413_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram414_run (by decide +kernel)

private def box27034_11_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram413_right.bind (run row27034Orientation.signs 9 0xb094b9649043b46090b6b9649364b4636340))).map Grid.toRows)
private def box27034_11_gram415_run0 : Option (Grid 12) := box27034_11_gram415_run0Rows.map Grid.ofRows
private theorem box27034_11_gram415_run0_eq : (box27034_11_gram413_right.bind (run row27034Orientation.signs 9 0xb094b9649043b46090b6b9649364b4636340)) = box27034_11_gram415_run0 := by decide +kernel

private theorem box27034_11_gram415_run : box27034_11_gram413_right.bind (run row27034Orientation.signs 9 0xb094b9649043b46090b6b9649364b4636340) = box27034_11_gram415_run0 :=
  box27034_11_gram415_run0_eq

def box27034_11_gram415 : Tree 12 := .close 9 0xb094b9649043b46090b6b9649364b4636340
private theorem box27034_11_gram415_checked : box27034_11_gram415.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram413_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram415_run (by decide +kernel)

def box27034_11_gram413 : Tree 12 := .split 2 0xb2606120 4 6 (-185380471069631) box27034_11_gram414 box27034_11_gram415
private theorem box27034_11_gram413_checked : box27034_11_gram413.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram409_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram413_run box27034_11_gram413_left_eq box27034_11_gram413_right_eq box27034_11_gram414_checked box27034_11_gram415_checked

def box27034_11_gram409 : Tree 12 := .split 1 0xb310 0 6 (94017899261326) box27034_11_gram410 box27034_11_gram413
private theorem box27034_11_gram409_checked : box27034_11_gram409.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram408_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram409_run box27034_11_gram409_left_eq box27034_11_gram409_right_eq box27034_11_gram410_checked box27034_11_gram413_checked

private def box27034_11_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram408_right.bind (run row27034Orientation.signs 2 0xb130b310))).map Grid.toRows)
private def box27034_11_gram416_run0 : Option (Grid 12) := box27034_11_gram416_run0Rows.map Grid.ofRows
private theorem box27034_11_gram416_run0_eq : (box27034_11_gram408_right.bind (run row27034Orientation.signs 2 0xb130b310)) = box27034_11_gram416_run0 := by decide +kernel

private theorem box27034_11_gram416_run : box27034_11_gram408_right.bind (run row27034Orientation.signs 2 0xb130b310) = box27034_11_gram416_run0 :=
  box27034_11_gram416_run0_eq

private def box27034_11_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram416_run0 0 0 0 6 (94017899261326) false).map Grid.toRows)
private def box27034_11_gram416_left : Option (Grid 12) := box27034_11_gram416_leftRows.map Grid.ofRows
private theorem box27034_11_gram416_left_eq : splitChild? row27034Orientation.signs box27034_11_gram416_run0 0 0 0 6 (94017899261326) false = box27034_11_gram416_left := by decide +kernel

private def box27034_11_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram416_run0 0 0 0 6 (94017899261326) true).map Grid.toRows)
private def box27034_11_gram416_right : Option (Grid 12) := box27034_11_gram416_rightRows.map Grid.ofRows
private theorem box27034_11_gram416_right_eq : splitChild? row27034Orientation.signs box27034_11_gram416_run0 0 0 0 6 (94017899261326) true = box27034_11_gram416_right := by decide +kernel

private theorem box27034_11_gram417_run : box27034_11_gram416_left.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram416_left :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram416_left

private def box27034_11_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram416_left 0 0 4 6 (-185380471069631) false).map Grid.toRows)
private def box27034_11_gram417_left : Option (Grid 12) := box27034_11_gram417_leftRows.map Grid.ofRows
private theorem box27034_11_gram417_left_eq : splitChild? row27034Orientation.signs box27034_11_gram416_left 0 0 4 6 (-185380471069631) false = box27034_11_gram417_left := by decide +kernel

private def box27034_11_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram416_left 0 0 4 6 (-185380471069631) true).map Grid.toRows)
private def box27034_11_gram417_right : Option (Grid 12) := box27034_11_gram417_rightRows.map Grid.ofRows
private theorem box27034_11_gram417_right_eq : splitChild? row27034Orientation.signs box27034_11_gram416_left 0 0 4 6 (-185380471069631) true = box27034_11_gram417_right := by decide +kernel

private def box27034_11_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram417_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394))).map Grid.toRows)
private def box27034_11_gram418_run0 : Option (Grid 12) := box27034_11_gram418_run0Rows.map Grid.ofRows
private theorem box27034_11_gram418_run0_eq : (box27034_11_gram417_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394)) = box27034_11_gram418_run0 := by decide +kernel

private theorem box27034_11_gram418_run : box27034_11_gram417_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394) = box27034_11_gram418_run0 :=
  box27034_11_gram418_run0_eq

def box27034_11_gram418 : Tree 12 := .close 4 0xb364b460b4966394
private theorem box27034_11_gram418_checked : box27034_11_gram418.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram417_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram418_run (by decide +kernel)

private def box27034_11_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram417_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_11_gram419_run0 : Option (Grid 12) := box27034_11_gram419_run0Rows.map Grid.ofRows
private theorem box27034_11_gram419_run0_eq : (box27034_11_gram417_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_11_gram419_run0 := by decide +kernel

private theorem box27034_11_gram419_run : box27034_11_gram417_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_11_gram419_run0 :=
  box27034_11_gram419_run0_eq

def box27034_11_gram419 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_11_gram419_checked : box27034_11_gram419.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram417_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram419_run (by decide +kernel)

def box27034_11_gram417 : Tree 12 := .split 0 0x0 4 6 (-185380471069631) box27034_11_gram418 box27034_11_gram419
private theorem box27034_11_gram417_checked : box27034_11_gram417.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram416_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram417_run box27034_11_gram417_left_eq box27034_11_gram417_right_eq box27034_11_gram418_checked box27034_11_gram419_checked

private def box27034_11_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram416_right.bind (run row27034Orientation.signs 5 0xb310321021b0b120b260))).map Grid.toRows)
private def box27034_11_gram420_run0 : Option (Grid 12) := box27034_11_gram420_run0Rows.map Grid.ofRows
private theorem box27034_11_gram420_run0_eq : (box27034_11_gram416_right.bind (run row27034Orientation.signs 5 0xb310321021b0b120b260)) = box27034_11_gram420_run0 := by decide +kernel

private theorem box27034_11_gram420_run : box27034_11_gram416_right.bind (run row27034Orientation.signs 5 0xb310321021b0b120b260) = box27034_11_gram420_run0 :=
  box27034_11_gram420_run0_eq

private def box27034_11_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram420_run0 0 0 4 6 (-185380471069631) false).map Grid.toRows)
private def box27034_11_gram420_left : Option (Grid 12) := box27034_11_gram420_leftRows.map Grid.ofRows
private theorem box27034_11_gram420_left_eq : splitChild? row27034Orientation.signs box27034_11_gram420_run0 0 0 4 6 (-185380471069631) false = box27034_11_gram420_left := by decide +kernel

private def box27034_11_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram420_run0 0 0 4 6 (-185380471069631) true).map Grid.toRows)
private def box27034_11_gram420_right : Option (Grid 12) := box27034_11_gram420_rightRows.map Grid.ofRows
private theorem box27034_11_gram420_right_eq : splitChild? row27034Orientation.signs box27034_11_gram420_run0 0 0 4 6 (-185380471069631) true = box27034_11_gram420_right := by decide +kernel

private def box27034_11_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram420_left.bind (run row27034Orientation.signs 16 0x432132403210429692b3b96321404296936492b3b96342314296639493646340))).map Grid.toRows)
private def box27034_11_gram421_run0 : Option (Grid 12) := box27034_11_gram421_run0Rows.map Grid.ofRows
private theorem box27034_11_gram421_run0_eq : (box27034_11_gram420_left.bind (run row27034Orientation.signs 16 0x432132403210429692b3b96321404296936492b3b96342314296639493646340)) = box27034_11_gram421_run0 := by decide +kernel

private theorem box27034_11_gram421_run : box27034_11_gram420_left.bind (run row27034Orientation.signs 16 0x432132403210429692b3b96321404296936492b3b96342314296639493646340) = box27034_11_gram421_run0 :=
  box27034_11_gram421_run0_eq

def box27034_11_gram421 : Tree 12 := .close 16 0x432132403210429692b3b96321404296936492b3b96342314296639493646340
private theorem box27034_11_gram421_checked : box27034_11_gram421.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram420_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram421_run (by decide +kernel)

private def box27034_11_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram420_right.bind (run row27034Orientation.signs 4 0xb064b460b4636340))).map Grid.toRows)
private def box27034_11_gram422_run0 : Option (Grid 12) := box27034_11_gram422_run0Rows.map Grid.ofRows
private theorem box27034_11_gram422_run0_eq : (box27034_11_gram420_right.bind (run row27034Orientation.signs 4 0xb064b460b4636340)) = box27034_11_gram422_run0 := by decide +kernel

private theorem box27034_11_gram422_run : box27034_11_gram420_right.bind (run row27034Orientation.signs 4 0xb064b460b4636340) = box27034_11_gram422_run0 :=
  box27034_11_gram422_run0_eq

def box27034_11_gram422 : Tree 12 := .close 4 0xb064b460b4636340
private theorem box27034_11_gram422_checked : box27034_11_gram422.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram420_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram422_run (by decide +kernel)

def box27034_11_gram420 : Tree 12 := .split 5 0xb310321021b0b120b260 4 6 (-185380471069631) box27034_11_gram421 box27034_11_gram422
private theorem box27034_11_gram420_checked : box27034_11_gram420.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram416_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram420_run box27034_11_gram420_left_eq box27034_11_gram420_right_eq box27034_11_gram421_checked box27034_11_gram422_checked

def box27034_11_gram416 : Tree 12 := .split 2 0xb130b310 0 6 (94017899261326) box27034_11_gram417 box27034_11_gram420
private theorem box27034_11_gram416_checked : box27034_11_gram416.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram408_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram416_run box27034_11_gram416_left_eq box27034_11_gram416_right_eq box27034_11_gram417_checked box27034_11_gram420_checked

def box27034_11_gram408 : Tree 12 := .split 2 0xb4966394 0 11 (138044332486371) box27034_11_gram409 box27034_11_gram416
private theorem box27034_11_gram408_checked : box27034_11_gram408.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram407_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram408_run box27034_11_gram408_left_eq box27034_11_gram408_right_eq box27034_11_gram409_checked box27034_11_gram416_checked

private theorem box27034_11_gram423_run : box27034_11_gram407_right.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram407_right :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram407_right

private def box27034_11_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram407_right 0 0 0 11 (138044332486371) false).map Grid.toRows)
private def box27034_11_gram423_left : Option (Grid 12) := box27034_11_gram423_leftRows.map Grid.ofRows
private theorem box27034_11_gram423_left_eq : splitChild? row27034Orientation.signs box27034_11_gram407_right 0 0 0 11 (138044332486371) false = box27034_11_gram423_left := by decide +kernel

private def box27034_11_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram407_right 0 0 0 11 (138044332486371) true).map Grid.toRows)
private def box27034_11_gram423_right : Option (Grid 12) := box27034_11_gram423_rightRows.map Grid.ofRows
private theorem box27034_11_gram423_right_eq : splitChild? row27034Orientation.signs box27034_11_gram407_right 0 0 0 11 (138044332486371) true = box27034_11_gram423_right := by decide +kernel

private def box27034_11_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram423_left.bind (run row27034Orientation.signs 6 0x4210321021b0b260b430b130))).map Grid.toRows)
private def box27034_11_gram424_run0 : Option (Grid 12) := box27034_11_gram424_run0Rows.map Grid.ofRows
private theorem box27034_11_gram424_run0_eq : (box27034_11_gram423_left.bind (run row27034Orientation.signs 6 0x4210321021b0b260b430b130)) = box27034_11_gram424_run0 := by decide +kernel

private theorem box27034_11_gram424_run : box27034_11_gram423_left.bind (run row27034Orientation.signs 6 0x4210321021b0b260b430b130) = box27034_11_gram424_run0 :=
  box27034_11_gram424_run0_eq

private def box27034_11_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram424_run0 0 0 0 6 (94017899261326) false).map Grid.toRows)
private def box27034_11_gram424_left : Option (Grid 12) := box27034_11_gram424_leftRows.map Grid.ofRows
private theorem box27034_11_gram424_left_eq : splitChild? row27034Orientation.signs box27034_11_gram424_run0 0 0 0 6 (94017899261326) false = box27034_11_gram424_left := by decide +kernel

private def box27034_11_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram424_run0 0 0 0 6 (94017899261326) true).map Grid.toRows)
private def box27034_11_gram424_right : Option (Grid 12) := box27034_11_gram424_rightRows.map Grid.ofRows
private theorem box27034_11_gram424_right_eq : splitChild? row27034Orientation.signs box27034_11_gram424_run0 0 0 0 6 (94017899261326) true = box27034_11_gram424_right := by decide +kernel

private def box27034_11_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram424_left.bind (run row27034Orientation.signs 9 0xb054b462b4604260b42042b6423121b0b260))).map Grid.toRows)
private def box27034_11_gram425_run0 : Option (Grid 12) := box27034_11_gram425_run0Rows.map Grid.ofRows
private theorem box27034_11_gram425_run0_eq : (box27034_11_gram424_left.bind (run row27034Orientation.signs 9 0xb054b462b4604260b42042b6423121b0b260)) = box27034_11_gram425_run0 := by decide +kernel

private theorem box27034_11_gram425_run : box27034_11_gram424_left.bind (run row27034Orientation.signs 9 0xb054b462b4604260b42042b6423121b0b260) = box27034_11_gram425_run0 :=
  box27034_11_gram425_run0_eq

def box27034_11_gram425 : Tree 12 := .close 9 0xb054b462b4604260b42042b6423121b0b260
private theorem box27034_11_gram425_checked : box27034_11_gram425.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram424_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram425_run (by decide +kernel)

private def box27034_11_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram424_right.bind (run row27034Orientation.signs 4 0xb410b310b120b260))).map Grid.toRows)
private def box27034_11_gram426_run0 : Option (Grid 12) := box27034_11_gram426_run0Rows.map Grid.ofRows
private theorem box27034_11_gram426_run0_eq : (box27034_11_gram424_right.bind (run row27034Orientation.signs 4 0xb410b310b120b260)) = box27034_11_gram426_run0 := by decide +kernel

private theorem box27034_11_gram426_run : box27034_11_gram424_right.bind (run row27034Orientation.signs 4 0xb410b310b120b260) = box27034_11_gram426_run0 :=
  box27034_11_gram426_run0_eq

private def box27034_11_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram426_run0 0 0 4 6 (-139699185165479) false).map Grid.toRows)
private def box27034_11_gram426_left : Option (Grid 12) := box27034_11_gram426_leftRows.map Grid.ofRows
private theorem box27034_11_gram426_left_eq : splitChild? row27034Orientation.signs box27034_11_gram426_run0 0 0 4 6 (-139699185165479) false = box27034_11_gram426_left := by decide +kernel

private def box27034_11_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram426_run0 0 0 4 6 (-139699185165479) true).map Grid.toRows)
private def box27034_11_gram426_right : Option (Grid 12) := box27034_11_gram426_rightRows.map Grid.ofRows
private theorem box27034_11_gram426_right_eq : splitChild? row27034Orientation.signs box27034_11_gram426_run0 0 0 4 6 (-139699185165479) true = box27034_11_gram426_right := by decide +kernel

private def box27034_11_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram426_left.bind (run row27034Orientation.signs 4 0xb064b46363406394))).map Grid.toRows)
private def box27034_11_gram427_run0 : Option (Grid 12) := box27034_11_gram427_run0Rows.map Grid.ofRows
private theorem box27034_11_gram427_run0_eq : (box27034_11_gram426_left.bind (run row27034Orientation.signs 4 0xb064b46363406394)) = box27034_11_gram427_run0 := by decide +kernel

private theorem box27034_11_gram427_run : box27034_11_gram426_left.bind (run row27034Orientation.signs 4 0xb064b46363406394) = box27034_11_gram427_run0 :=
  box27034_11_gram427_run0_eq

def box27034_11_gram427 : Tree 12 := .close 4 0xb064b46363406394
private theorem box27034_11_gram427_checked : box27034_11_gram427.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram426_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram427_run (by decide +kernel)

private def box27034_11_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram426_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_11_gram428_run0 : Option (Grid 12) := box27034_11_gram428_run0Rows.map Grid.ofRows
private theorem box27034_11_gram428_run0_eq : (box27034_11_gram426_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_11_gram428_run0 := by decide +kernel

private theorem box27034_11_gram428_run : box27034_11_gram426_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_11_gram428_run0 :=
  box27034_11_gram428_run0_eq

def box27034_11_gram428 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_11_gram428_checked : box27034_11_gram428.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram426_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram428_run (by decide +kernel)

def box27034_11_gram426 : Tree 12 := .split 4 0xb410b310b120b260 4 6 (-139699185165479) box27034_11_gram427 box27034_11_gram428
private theorem box27034_11_gram426_checked : box27034_11_gram426.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram424_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram426_run box27034_11_gram426_left_eq box27034_11_gram426_right_eq box27034_11_gram427_checked box27034_11_gram428_checked

def box27034_11_gram424 : Tree 12 := .split 6 0x4210321021b0b260b430b130 0 6 (94017899261326) box27034_11_gram425 box27034_11_gram426
private theorem box27034_11_gram424_checked : box27034_11_gram424.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram423_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram424_run box27034_11_gram424_left_eq box27034_11_gram424_right_eq box27034_11_gram425_checked box27034_11_gram426_checked

private def box27034_11_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram423_right.bind (run row27034Orientation.signs 18 0x4062604242312140642042b6423121b0b21042103210b14321b0b460b260b430b130b310))).map Grid.toRows)
private def box27034_11_gram429_run0 : Option (Grid 12) := box27034_11_gram429_run0Rows.map Grid.ofRows
private theorem box27034_11_gram429_run0_eq : (box27034_11_gram423_right.bind (run row27034Orientation.signs 18 0x4062604242312140642042b6423121b0b21042103210b14321b0b460b260b430b130b310)) = box27034_11_gram429_run0 := by decide +kernel

private theorem box27034_11_gram429_run : box27034_11_gram423_right.bind (run row27034Orientation.signs 18 0x4062604242312140642042b6423121b0b21042103210b14321b0b460b260b430b130b310) = box27034_11_gram429_run0 :=
  box27034_11_gram429_run0_eq

def box27034_11_gram429 : Tree 12 := .close 18 0x4062604242312140642042b6423121b0b21042103210b14321b0b460b260b430b130b310
private theorem box27034_11_gram429_checked : box27034_11_gram429.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram423_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram429_run (by decide +kernel)

def box27034_11_gram423 : Tree 12 := .split 0 0x0 0 11 (138044332486371) box27034_11_gram424 box27034_11_gram429
private theorem box27034_11_gram423_checked : box27034_11_gram423.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram407_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram423_run box27034_11_gram423_left_eq box27034_11_gram423_right_eq box27034_11_gram424_checked box27034_11_gram429_checked

def box27034_11_gram407 : Tree 12 := .split 0 0x0 4 6 (-162539828117555) box27034_11_gram408 box27034_11_gram423
private theorem box27034_11_gram407_checked : box27034_11_gram407.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram385_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram407_run box27034_11_gram407_left_eq box27034_11_gram407_right_eq box27034_11_gram408_checked box27034_11_gram423_checked

def box27034_11_gram385 : Tree 12 := .split 0 0x0 0 6 (71177256309250) box27034_11_gram386 box27034_11_gram407
private theorem box27034_11_gram385_checked : box27034_11_gram385.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram384_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram385_run box27034_11_gram385_left_eq box27034_11_gram385_right_eq box27034_11_gram386_checked box27034_11_gram407_checked

private def box27034_11_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram384_right.bind (run row27034Orientation.signs 5 0x541054b350b3b430b310))).map Grid.toRows)
private def box27034_11_gram430_run0 : Option (Grid 12) := box27034_11_gram430_run0Rows.map Grid.ofRows
private theorem box27034_11_gram430_run0_eq : (box27034_11_gram384_right.bind (run row27034Orientation.signs 5 0x541054b350b3b430b310)) = box27034_11_gram430_run0 := by decide +kernel

private theorem box27034_11_gram430_run : box27034_11_gram384_right.bind (run row27034Orientation.signs 5 0x541054b350b3b430b310) = box27034_11_gram430_run0 :=
  box27034_11_gram430_run0_eq

private def box27034_11_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram430_run0 0 0 0 6 (71177256309250) false).map Grid.toRows)
private def box27034_11_gram430_left : Option (Grid 12) := box27034_11_gram430_leftRows.map Grid.ofRows
private theorem box27034_11_gram430_left_eq : splitChild? row27034Orientation.signs box27034_11_gram430_run0 0 0 0 6 (71177256309250) false = box27034_11_gram430_left := by decide +kernel

private def box27034_11_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram430_run0 0 0 0 6 (71177256309250) true).map Grid.toRows)
private def box27034_11_gram430_right : Option (Grid 12) := box27034_11_gram430_rightRows.map Grid.ofRows
private theorem box27034_11_gram430_right_eq : splitChild? row27034Orientation.signs box27034_11_gram430_run0 0 0 0 6 (71177256309250) true = box27034_11_gram430_right := by decide +kernel

private def box27034_11_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram430_left.bind (run row27034Orientation.signs 3 0x843080b363b0))).map Grid.toRows)
private def box27034_11_gram431_run0 : Option (Grid 12) := box27034_11_gram431_run0Rows.map Grid.ofRows
private theorem box27034_11_gram431_run0_eq : (box27034_11_gram430_left.bind (run row27034Orientation.signs 3 0x843080b363b0)) = box27034_11_gram431_run0 := by decide +kernel

private theorem box27034_11_gram431_run : box27034_11_gram430_left.bind (run row27034Orientation.signs 3 0x843080b363b0) = box27034_11_gram431_run0 :=
  box27034_11_gram431_run0_eq

private def box27034_11_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram431_run0 0 0 4 6 (-162539828117555) false).map Grid.toRows)
private def box27034_11_gram431_left : Option (Grid 12) := box27034_11_gram431_leftRows.map Grid.ofRows
private theorem box27034_11_gram431_left_eq : splitChild? row27034Orientation.signs box27034_11_gram431_run0 0 0 4 6 (-162539828117555) false = box27034_11_gram431_left := by decide +kernel

private def box27034_11_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram431_run0 0 0 4 6 (-162539828117555) true).map Grid.toRows)
private def box27034_11_gram431_right : Option (Grid 12) := box27034_11_gram431_rightRows.map Grid.ofRows
private theorem box27034_11_gram431_right_eq : splitChild? row27034Orientation.signs box27034_11_gram431_run0 0 0 4 6 (-162539828117555) true = box27034_11_gram431_right := by decide +kernel

private theorem box27034_11_gram432_run : box27034_11_gram431_left.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram431_left :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram431_left

private def box27034_11_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram431_left 0 0 0 11 (184828853509928) false).map Grid.toRows)
private def box27034_11_gram432_left : Option (Grid 12) := box27034_11_gram432_leftRows.map Grid.ofRows
private theorem box27034_11_gram432_left_eq : splitChild? row27034Orientation.signs box27034_11_gram431_left 0 0 0 11 (184828853509928) false = box27034_11_gram432_left := by decide +kernel

private def box27034_11_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram431_left 0 0 0 11 (184828853509928) true).map Grid.toRows)
private def box27034_11_gram432_right : Option (Grid 12) := box27034_11_gram432_rightRows.map Grid.ofRows
private theorem box27034_11_gram432_right_eq : splitChild? row27034Orientation.signs box27034_11_gram431_left 0 0 0 11 (184828853509928) true = box27034_11_gram432_right := by decide +kernel

private def box27034_11_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram432_left.bind (run row27034Orientation.signs 26 0x31203240423032412140321042b64231b4802140843042b680b3423121b0b480b180b310321042b680b321b0b180b260b130b310))).map Grid.toRows)
private def box27034_11_gram433_run0 : Option (Grid 12) := box27034_11_gram433_run0Rows.map Grid.ofRows
private theorem box27034_11_gram433_run0_eq : (box27034_11_gram432_left.bind (run row27034Orientation.signs 26 0x31203240423032412140321042b64231b4802140843042b680b3423121b0b480b180b310321042b680b321b0b180b260b130b310)) = box27034_11_gram433_run0 := by decide +kernel

private theorem box27034_11_gram433_run : box27034_11_gram432_left.bind (run row27034Orientation.signs 26 0x31203240423032412140321042b64231b4802140843042b680b3423121b0b480b180b310321042b680b321b0b180b260b130b310) = box27034_11_gram433_run0 :=
  box27034_11_gram433_run0_eq

def box27034_11_gram433 : Tree 12 := .close 26 0x31203240423032412140321042b64231b4802140843042b680b3423121b0b480b180b310321042b680b321b0b180b260b130b310
private theorem box27034_11_gram433_checked : box27034_11_gram433.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram432_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram433_run (by decide +kernel)

private def box27034_11_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram432_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_11_gram434_run0 : Option (Grid 12) := box27034_11_gram434_run0Rows.map Grid.ofRows
private theorem box27034_11_gram434_run0_eq : (box27034_11_gram432_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_11_gram434_run0 := by decide +kernel

private theorem box27034_11_gram434_run : box27034_11_gram432_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_11_gram434_run0 :=
  box27034_11_gram434_run0_eq

def box27034_11_gram434 : Tree 12 := .close 1 0xb130
private theorem box27034_11_gram434_checked : box27034_11_gram434.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram432_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram434_run (by decide +kernel)

def box27034_11_gram432 : Tree 12 := .split 0 0x0 0 11 (184828853509928) box27034_11_gram433 box27034_11_gram434
private theorem box27034_11_gram432_checked : box27034_11_gram432.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram431_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram432_run box27034_11_gram432_left_eq box27034_11_gram432_right_eq box27034_11_gram433_checked box27034_11_gram434_checked

private def box27034_11_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram431_right.bind (run row27034Orientation.signs 5 0x64838643846086406340))).map Grid.toRows)
private def box27034_11_gram435_run0 : Option (Grid 12) := box27034_11_gram435_run0Rows.map Grid.ofRows
private theorem box27034_11_gram435_run0_eq : (box27034_11_gram431_right.bind (run row27034Orientation.signs 5 0x64838643846086406340)) = box27034_11_gram435_run0 := by decide +kernel

private theorem box27034_11_gram435_run : box27034_11_gram431_right.bind (run row27034Orientation.signs 5 0x64838643846086406340) = box27034_11_gram435_run0 :=
  box27034_11_gram435_run0_eq

def box27034_11_gram435 : Tree 12 := .close 5 0x64838643846086406340
private theorem box27034_11_gram435_checked : box27034_11_gram435.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram431_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram435_run (by decide +kernel)

def box27034_11_gram431 : Tree 12 := .split 3 0x843080b363b0 4 6 (-162539828117555) box27034_11_gram432 box27034_11_gram435
private theorem box27034_11_gram431_checked : box27034_11_gram431.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram430_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram431_run box27034_11_gram431_left_eq box27034_11_gram431_right_eq box27034_11_gram432_checked box27034_11_gram435_checked

private theorem box27034_11_gram436_run : box27034_11_gram430_right.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram430_right :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram430_right

private def box27034_11_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram430_right 0 0 4 6 (-162539828117555) false).map Grid.toRows)
private def box27034_11_gram436_left : Option (Grid 12) := box27034_11_gram436_leftRows.map Grid.ofRows
private theorem box27034_11_gram436_left_eq : splitChild? row27034Orientation.signs box27034_11_gram430_right 0 0 4 6 (-162539828117555) false = box27034_11_gram436_left := by decide +kernel

private def box27034_11_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram430_right 0 0 4 6 (-162539828117555) true).map Grid.toRows)
private def box27034_11_gram436_right : Option (Grid 12) := box27034_11_gram436_rightRows.map Grid.ofRows
private theorem box27034_11_gram436_right_eq : splitChild? row27034Orientation.signs box27034_11_gram430_right 0 0 4 6 (-162539828117555) true = box27034_11_gram436_right := by decide +kernel

private def box27034_11_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram436_left.bind (run row27034Orientation.signs 1 0x6394))).map Grid.toRows)
private def box27034_11_gram437_run0 : Option (Grid 12) := box27034_11_gram437_run0Rows.map Grid.ofRows
private theorem box27034_11_gram437_run0_eq : (box27034_11_gram436_left.bind (run row27034Orientation.signs 1 0x6394)) = box27034_11_gram437_run0 := by decide +kernel

private theorem box27034_11_gram437_run : box27034_11_gram436_left.bind (run row27034Orientation.signs 1 0x6394) = box27034_11_gram437_run0 :=
  box27034_11_gram437_run0_eq

private def box27034_11_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram437_run0 0 0 0 11 (184828853509928) false).map Grid.toRows)
private def box27034_11_gram437_left : Option (Grid 12) := box27034_11_gram437_leftRows.map Grid.ofRows
private theorem box27034_11_gram437_left_eq : splitChild? row27034Orientation.signs box27034_11_gram437_run0 0 0 0 11 (184828853509928) false = box27034_11_gram437_left := by decide +kernel

private def box27034_11_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram437_run0 0 0 0 11 (184828853509928) true).map Grid.toRows)
private def box27034_11_gram437_right : Option (Grid 12) := box27034_11_gram437_rightRows.map Grid.ofRows
private theorem box27034_11_gram437_right_eq : splitChild? row27034Orientation.signs box27034_11_gram437_run0 0 0 0 11 (184828853509928) true = box27034_11_gram437_right := by decide +kernel

private def box27034_11_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram437_left.bind (run row27034Orientation.signs 8 0x42b69364b180b21063b480b3b430b130))).map Grid.toRows)
private def box27034_11_gram438_run0 : Option (Grid 12) := box27034_11_gram438_run0Rows.map Grid.ofRows
private theorem box27034_11_gram438_run0_eq : (box27034_11_gram437_left.bind (run row27034Orientation.signs 8 0x42b69364b180b21063b480b3b430b130)) = box27034_11_gram438_run0 := by decide +kernel

private theorem box27034_11_gram438_run : box27034_11_gram437_left.bind (run row27034Orientation.signs 8 0x42b69364b180b21063b480b3b430b130) = box27034_11_gram438_run0 :=
  box27034_11_gram438_run0_eq

private def box27034_11_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram438_run0 0 0 0 6 (94017899261326) false).map Grid.toRows)
private def box27034_11_gram438_left : Option (Grid 12) := box27034_11_gram438_leftRows.map Grid.ofRows
private theorem box27034_11_gram438_left_eq : splitChild? row27034Orientation.signs box27034_11_gram438_run0 0 0 0 6 (94017899261326) false = box27034_11_gram438_left := by decide +kernel

private def box27034_11_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram438_run0 0 0 0 6 (94017899261326) true).map Grid.toRows)
private def box27034_11_gram438_right : Option (Grid 12) := box27034_11_gram438_rightRows.map Grid.ofRows
private theorem box27034_11_gram438_right_eq : splitChild? row27034Orientation.signs box27034_11_gram438_run0 0 0 0 6 (94017899261326) true = box27034_11_gram438_right := by decide +kernel

private def box27034_11_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram438_left.bind (run row27034Orientation.signs 11 0xb39663949364b943b48093b663b480b3b943b460b310))).map Grid.toRows)
private def box27034_11_gram439_run0 : Option (Grid 12) := box27034_11_gram439_run0Rows.map Grid.ofRows
private theorem box27034_11_gram439_run0_eq : (box27034_11_gram438_left.bind (run row27034Orientation.signs 11 0xb39663949364b943b48093b663b480b3b943b460b310)) = box27034_11_gram439_run0 := by decide +kernel

private theorem box27034_11_gram439_run : box27034_11_gram438_left.bind (run row27034Orientation.signs 11 0xb39663949364b943b48093b663b480b3b943b460b310) = box27034_11_gram439_run0 :=
  box27034_11_gram439_run0_eq

def box27034_11_gram439 : Tree 12 := .close 11 0xb39663949364b943b48093b663b480b3b943b460b310
private theorem box27034_11_gram439_checked : box27034_11_gram439.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram438_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram439_run (by decide +kernel)

private def box27034_11_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram438_right.bind (run row27034Orientation.signs 14 0x3240423032103241214042b6b431423121b0b460b260b1606120b310))).map Grid.toRows)
private def box27034_11_gram440_run0 : Option (Grid 12) := box27034_11_gram440_run0Rows.map Grid.ofRows
private theorem box27034_11_gram440_run0_eq : (box27034_11_gram438_right.bind (run row27034Orientation.signs 14 0x3240423032103241214042b6b431423121b0b460b260b1606120b310)) = box27034_11_gram440_run0 := by decide +kernel

private theorem box27034_11_gram440_run : box27034_11_gram438_right.bind (run row27034Orientation.signs 14 0x3240423032103241214042b6b431423121b0b460b260b1606120b310) = box27034_11_gram440_run0 :=
  box27034_11_gram440_run0_eq

def box27034_11_gram440 : Tree 12 := .close 14 0x3240423032103241214042b6b431423121b0b460b260b1606120b310
private theorem box27034_11_gram440_checked : box27034_11_gram440.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram438_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram440_run (by decide +kernel)

def box27034_11_gram438 : Tree 12 := .split 8 0x42b69364b180b21063b480b3b430b130 0 6 (94017899261326) box27034_11_gram439 box27034_11_gram440
private theorem box27034_11_gram438_checked : box27034_11_gram438.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram437_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram438_run box27034_11_gram438_left_eq box27034_11_gram438_right_eq box27034_11_gram439_checked box27034_11_gram440_checked

private def box27034_11_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram437_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_11_gram441_run0 : Option (Grid 12) := box27034_11_gram441_run0Rows.map Grid.ofRows
private theorem box27034_11_gram441_run0_eq : (box27034_11_gram437_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_11_gram441_run0 := by decide +kernel

private theorem box27034_11_gram441_run : box27034_11_gram437_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_11_gram441_run0 :=
  box27034_11_gram441_run0_eq

def box27034_11_gram441 : Tree 12 := .close 1 0xb130
private theorem box27034_11_gram441_checked : box27034_11_gram441.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram437_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram441_run (by decide +kernel)

def box27034_11_gram437 : Tree 12 := .split 1 0x6394 0 11 (184828853509928) box27034_11_gram438 box27034_11_gram441
private theorem box27034_11_gram437_checked : box27034_11_gram437.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram436_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram437_run box27034_11_gram437_left_eq box27034_11_gram437_right_eq box27034_11_gram438_checked box27034_11_gram441_checked

private def box27034_11_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram436_right.bind (run row27034Orientation.signs 6 0x60b56540541050b660b56540))).map Grid.toRows)
private def box27034_11_gram442_run0 : Option (Grid 12) := box27034_11_gram442_run0Rows.map Grid.ofRows
private theorem box27034_11_gram442_run0_eq : (box27034_11_gram436_right.bind (run row27034Orientation.signs 6 0x60b56540541050b660b56540)) = box27034_11_gram442_run0 := by decide +kernel

private theorem box27034_11_gram442_run : box27034_11_gram436_right.bind (run row27034Orientation.signs 6 0x60b56540541050b660b56540) = box27034_11_gram442_run0 :=
  box27034_11_gram442_run0_eq

def box27034_11_gram442 : Tree 12 := .close 6 0x60b56540541050b660b56540
private theorem box27034_11_gram442_checked : box27034_11_gram442.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram436_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram442_run (by decide +kernel)

def box27034_11_gram436 : Tree 12 := .split 0 0x0 4 6 (-162539828117555) box27034_11_gram437 box27034_11_gram442
private theorem box27034_11_gram436_checked : box27034_11_gram436.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram430_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram436_run box27034_11_gram436_left_eq box27034_11_gram436_right_eq box27034_11_gram437_checked box27034_11_gram442_checked

def box27034_11_gram430 : Tree 12 := .split 5 0x541054b350b3b430b310 0 6 (71177256309250) box27034_11_gram431 box27034_11_gram436
private theorem box27034_11_gram430_checked : box27034_11_gram430.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram384_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram430_run box27034_11_gram430_left_eq box27034_11_gram430_right_eq box27034_11_gram431_checked box27034_11_gram436_checked

def box27034_11_gram384 : Tree 12 := .split 0 0x0 0 11 (161436592998150) box27034_11_gram385 box27034_11_gram430
private theorem box27034_11_gram384_checked : box27034_11_gram384.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram383_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram384_run box27034_11_gram384_left_eq box27034_11_gram384_right_eq box27034_11_gram385_checked box27034_11_gram430_checked

private theorem box27034_11_gram443_run : box27034_11_gram383_right.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram383_right :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram383_right

private def box27034_11_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram383_right 0 0 0 11 (161436592998150) false).map Grid.toRows)
private def box27034_11_gram443_left : Option (Grid 12) := box27034_11_gram443_leftRows.map Grid.ofRows
private theorem box27034_11_gram443_left_eq : splitChild? row27034Orientation.signs box27034_11_gram383_right 0 0 0 11 (161436592998150) false = box27034_11_gram443_left := by decide +kernel

private def box27034_11_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram383_right 0 0 0 11 (161436592998150) true).map Grid.toRows)
private def box27034_11_gram443_right : Option (Grid 12) := box27034_11_gram443_rightRows.map Grid.ofRows
private theorem box27034_11_gram443_right_eq : splitChild? row27034Orientation.signs box27034_11_gram383_right 0 0 0 11 (161436592998150) true = box27034_11_gram443_right := by decide +kernel

private def box27034_11_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram443_left.bind (run row27034Orientation.signs 4 0x61b0b430b130b310))).map Grid.toRows)
private def box27034_11_gram444_run0 : Option (Grid 12) := box27034_11_gram444_run0Rows.map Grid.ofRows
private theorem box27034_11_gram444_run0_eq : (box27034_11_gram443_left.bind (run row27034Orientation.signs 4 0x61b0b430b130b310)) = box27034_11_gram444_run0 := by decide +kernel

private theorem box27034_11_gram444_run : box27034_11_gram443_left.bind (run row27034Orientation.signs 4 0x61b0b430b130b310) = box27034_11_gram444_run0 :=
  box27034_11_gram444_run0_eq

private def box27034_11_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram444_run0 0 0 4 6 (-71177256309251) false).map Grid.toRows)
private def box27034_11_gram444_left : Option (Grid 12) := box27034_11_gram444_leftRows.map Grid.ofRows
private theorem box27034_11_gram444_left_eq : splitChild? row27034Orientation.signs box27034_11_gram444_run0 0 0 4 6 (-71177256309251) false = box27034_11_gram444_left := by decide +kernel

private def box27034_11_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram444_run0 0 0 4 6 (-71177256309251) true).map Grid.toRows)
private def box27034_11_gram444_right : Option (Grid 12) := box27034_11_gram444_rightRows.map Grid.ofRows
private theorem box27034_11_gram444_right_eq : splitChild? row27034Orientation.signs box27034_11_gram444_run0 0 0 4 6 (-71177256309251) true = box27034_11_gram444_right := by decide +kernel

private theorem box27034_11_gram445_run : box27034_11_gram444_left.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram444_left :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram444_left

private def box27034_11_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram444_left 0 0 0 6 (71177256309250) false).map Grid.toRows)
private def box27034_11_gram445_left : Option (Grid 12) := box27034_11_gram445_leftRows.map Grid.ofRows
private theorem box27034_11_gram445_left_eq : splitChild? row27034Orientation.signs box27034_11_gram444_left 0 0 0 6 (71177256309250) false = box27034_11_gram445_left := by decide +kernel

private def box27034_11_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram444_left 0 0 0 6 (71177256309250) true).map Grid.toRows)
private def box27034_11_gram445_right : Option (Grid 12) := box27034_11_gram445_rightRows.map Grid.ofRows
private theorem box27034_11_gram445_right_eq : splitChild? row27034Orientation.signs box27034_11_gram444_left 0 0 0 6 (71177256309250) true = box27034_11_gram445_right := by decide +kernel

private def box27034_11_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram445_left.bind (run row27034Orientation.signs 7 0xb463634063106143b46063406320))).map Grid.toRows)
private def box27034_11_gram446_run0 : Option (Grid 12) := box27034_11_gram446_run0Rows.map Grid.ofRows
private theorem box27034_11_gram446_run0_eq : (box27034_11_gram445_left.bind (run row27034Orientation.signs 7 0xb463634063106143b46063406320)) = box27034_11_gram446_run0 := by decide +kernel

private theorem box27034_11_gram446_run : box27034_11_gram445_left.bind (run row27034Orientation.signs 7 0xb463634063106143b46063406320) = box27034_11_gram446_run0 :=
  box27034_11_gram446_run0_eq

def box27034_11_gram446 : Tree 12 := .close 7 0xb463634063106143b46063406320
private theorem box27034_11_gram446_checked : box27034_11_gram446.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram445_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram446_run (by decide +kernel)

private def box27034_11_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram445_right.bind (run row27034Orientation.signs 8 0x614363b16341614061b0b140b4606340))).map Grid.toRows)
private def box27034_11_gram447_run0 : Option (Grid 12) := box27034_11_gram447_run0Rows.map Grid.ofRows
private theorem box27034_11_gram447_run0_eq : (box27034_11_gram445_right.bind (run row27034Orientation.signs 8 0x614363b16341614061b0b140b4606340)) = box27034_11_gram447_run0 := by decide +kernel

private theorem box27034_11_gram447_run : box27034_11_gram445_right.bind (run row27034Orientation.signs 8 0x614363b16341614061b0b140b4606340) = box27034_11_gram447_run0 :=
  box27034_11_gram447_run0_eq

def box27034_11_gram447 : Tree 12 := .close 8 0x614363b16341614061b0b140b4606340
private theorem box27034_11_gram447_checked : box27034_11_gram447.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram445_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram447_run (by decide +kernel)

def box27034_11_gram445 : Tree 12 := .split 0 0x0 0 6 (71177256309250) box27034_11_gram446 box27034_11_gram447
private theorem box27034_11_gram445_checked : box27034_11_gram445.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram444_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram445_run box27034_11_gram445_left_eq box27034_11_gram445_right_eq box27034_11_gram446_checked box27034_11_gram447_checked

private def box27034_11_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram444_right.bind (run row27034Orientation.signs 14 0x6341643161b0b1606340631063b4b4636143b14063106143b4606340))).map Grid.toRows)
private def box27034_11_gram448_run0 : Option (Grid 12) := box27034_11_gram448_run0Rows.map Grid.ofRows
private theorem box27034_11_gram448_run0_eq : (box27034_11_gram444_right.bind (run row27034Orientation.signs 14 0x6341643161b0b1606340631063b4b4636143b14063106143b4606340)) = box27034_11_gram448_run0 := by decide +kernel

private theorem box27034_11_gram448_run : box27034_11_gram444_right.bind (run row27034Orientation.signs 14 0x6341643161b0b1606340631063b4b4636143b14063106143b4606340) = box27034_11_gram448_run0 :=
  box27034_11_gram448_run0_eq

def box27034_11_gram448 : Tree 12 := .close 14 0x6341643161b0b1606340631063b4b4636143b14063106143b4606340
private theorem box27034_11_gram448_checked : box27034_11_gram448.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram444_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram448_run (by decide +kernel)

def box27034_11_gram444 : Tree 12 := .split 4 0x61b0b430b130b310 4 6 (-71177256309251) box27034_11_gram445 box27034_11_gram448
private theorem box27034_11_gram444_checked : box27034_11_gram444.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram443_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram444_run box27034_11_gram444_left_eq box27034_11_gram444_right_eq box27034_11_gram445_checked box27034_11_gram448_checked

private def box27034_11_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram443_right.bind (run row27034Orientation.signs 17 0x5420541052b642b650b660b5b46365405410b21063b454b350b3b14363b0b430b310))).map Grid.toRows)
private def box27034_11_gram449_run0 : Option (Grid 12) := box27034_11_gram449_run0Rows.map Grid.ofRows
private theorem box27034_11_gram449_run0_eq : (box27034_11_gram443_right.bind (run row27034Orientation.signs 17 0x5420541052b642b650b660b5b46365405410b21063b454b350b3b14363b0b430b310)) = box27034_11_gram449_run0 := by decide +kernel

private theorem box27034_11_gram449_run : box27034_11_gram443_right.bind (run row27034Orientation.signs 17 0x5420541052b642b650b660b5b46365405410b21063b454b350b3b14363b0b430b310) = box27034_11_gram449_run0 :=
  box27034_11_gram449_run0_eq

def box27034_11_gram449 : Tree 12 := .close 17 0x5420541052b642b650b660b5b46365405410b21063b454b350b3b14363b0b430b310
private theorem box27034_11_gram449_checked : box27034_11_gram449.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram443_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram449_run (by decide +kernel)

def box27034_11_gram443 : Tree 12 := .split 0 0x0 0 11 (161436592998150) box27034_11_gram444 box27034_11_gram449
private theorem box27034_11_gram443_checked : box27034_11_gram443.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram383_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram443_run box27034_11_gram443_left_eq box27034_11_gram443_right_eq box27034_11_gram444_checked box27034_11_gram449_checked

def box27034_11_gram383 : Tree 12 := .split 1 0x6320 4 6 (-116858542213403) box27034_11_gram384 box27034_11_gram443
theorem box27034_11_gram383_checked : box27034_11_gram383.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram382_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram383_run box27034_11_gram383_left_eq box27034_11_gram383_right_eq box27034_11_gram384_checked box27034_11_gram443_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
