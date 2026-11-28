module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box13.Bounds

/-! # Gram checks for row 27034 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_13_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram384_left.bind (run row27034Orientation.signs 1 0x6320))).map Grid.toRows)
private def box27034_13_gram385_run0 : Option (Grid 12) := box27034_13_gram385_run0Rows.map Grid.ofRows
private theorem box27034_13_gram385_run0_eq : (box27034_13_gram384_left.bind (run row27034Orientation.signs 1 0x6320)) = box27034_13_gram385_run0 := by decide +kernel

private theorem box27034_13_gram385_run : box27034_13_gram384_left.bind (run row27034Orientation.signs 1 0x6320) = box27034_13_gram385_run0 :=
  box27034_13_gram385_run0_eq

private def box27034_13_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram385_run0 0 0 4 6 (-118321138968951) false).map Grid.toRows)
private def box27034_13_gram385_left : Option (Grid 12) := box27034_13_gram385_leftRows.map Grid.ofRows
private theorem box27034_13_gram385_left_eq : splitChild? row27034Orientation.signs box27034_13_gram385_run0 0 0 4 6 (-118321138968951) false = box27034_13_gram385_left := by decide +kernel

private def box27034_13_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram385_run0 0 0 4 6 (-118321138968951) true).map Grid.toRows)
private def box27034_13_gram385_right : Option (Grid 12) := box27034_13_gram385_rightRows.map Grid.ofRows
private theorem box27034_13_gram385_right_eq : splitChild? row27034Orientation.signs box27034_13_gram385_run0 0 0 4 6 (-118321138968951) true = box27034_13_gram385_right := by decide +kernel

private theorem box27034_13_gram386_run : box27034_13_gram385_left.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram385_left :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram385_left

private def box27034_13_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram385_left 0 0 0 11 (162390233900833) false).map Grid.toRows)
private def box27034_13_gram386_left : Option (Grid 12) := box27034_13_gram386_leftRows.map Grid.ofRows
private theorem box27034_13_gram386_left_eq : splitChild? row27034Orientation.signs box27034_13_gram385_left 0 0 0 11 (162390233900833) false = box27034_13_gram386_left := by decide +kernel

private def box27034_13_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram385_left 0 0 0 11 (162390233900833) true).map Grid.toRows)
private def box27034_13_gram386_right : Option (Grid 12) := box27034_13_gram386_rightRows.map Grid.ofRows
private theorem box27034_13_gram386_right_eq : splitChild? row27034Orientation.signs box27034_13_gram385_left 0 0 0 11 (162390233900833) true = box27034_13_gram386_right := by decide +kernel

private def box27034_13_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram386_left.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_13_gram387_run0 : Option (Grid 12) := box27034_13_gram387_run0Rows.map Grid.ofRows
private theorem box27034_13_gram387_run0_eq : (box27034_13_gram386_left.bind (run row27034Orientation.signs 1 0xb130)) = box27034_13_gram387_run0 := by decide +kernel

private theorem box27034_13_gram387_run : box27034_13_gram386_left.bind (run row27034Orientation.signs 1 0xb130) = box27034_13_gram387_run0 :=
  box27034_13_gram387_run0_eq

private def box27034_13_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram387_run0 0 0 0 6 (73001715535639) false).map Grid.toRows)
private def box27034_13_gram387_left : Option (Grid 12) := box27034_13_gram387_leftRows.map Grid.ofRows
private theorem box27034_13_gram387_left_eq : splitChild? row27034Orientation.signs box27034_13_gram387_run0 0 0 0 6 (73001715535639) false = box27034_13_gram387_left := by decide +kernel

private def box27034_13_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram387_run0 0 0 0 6 (73001715535639) true).map Grid.toRows)
private def box27034_13_gram387_right : Option (Grid 12) := box27034_13_gram387_rightRows.map Grid.ofRows
private theorem box27034_13_gram387_right_eq : splitChild? row27034Orientation.signs box27034_13_gram387_run0 0 0 0 6 (73001715535639) true = box27034_13_gram387_right := by decide +kernel

private theorem box27034_13_gram388_run : box27034_13_gram387_left.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram387_left :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram387_left

private def box27034_13_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram387_left 0 0 4 6 (-163640562402262) false).map Grid.toRows)
private def box27034_13_gram388_left : Option (Grid 12) := box27034_13_gram388_leftRows.map Grid.ofRows
private theorem box27034_13_gram388_left_eq : splitChild? row27034Orientation.signs box27034_13_gram387_left 0 0 4 6 (-163640562402262) false = box27034_13_gram388_left := by decide +kernel

private def box27034_13_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram387_left 0 0 4 6 (-163640562402262) true).map Grid.toRows)
private def box27034_13_gram388_right : Option (Grid 12) := box27034_13_gram388_rightRows.map Grid.ofRows
private theorem box27034_13_gram388_right_eq : splitChild? row27034Orientation.signs box27034_13_gram387_left 0 0 4 6 (-163640562402262) true = box27034_13_gram388_right := by decide +kernel

private def box27034_13_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram388_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_13_gram389_run0 : Option (Grid 12) := box27034_13_gram389_run0Rows.map Grid.ofRows
private theorem box27034_13_gram389_run0_eq : (box27034_13_gram388_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_13_gram389_run0 := by decide +kernel

private theorem box27034_13_gram389_run : box27034_13_gram388_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_13_gram389_run0 :=
  box27034_13_gram389_run0_eq

private def box27034_13_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram389_run0 0 0 0 11 (139105357933463) false).map Grid.toRows)
private def box27034_13_gram389_left : Option (Grid 12) := box27034_13_gram389_leftRows.map Grid.ofRows
private theorem box27034_13_gram389_left_eq : splitChild? row27034Orientation.signs box27034_13_gram389_run0 0 0 0 11 (139105357933463) false = box27034_13_gram389_left := by decide +kernel

private def box27034_13_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram389_run0 0 0 0 11 (139105357933463) true).map Grid.toRows)
private def box27034_13_gram389_right : Option (Grid 12) := box27034_13_gram389_rightRows.map Grid.ofRows
private theorem box27034_13_gram389_right_eq : splitChild? row27034Orientation.signs box27034_13_gram389_run0 0 0 0 11 (139105357933463) true = box27034_13_gram389_right := by decide +kernel

private def box27034_13_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram389_left.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_13_gram390_run0 : Option (Grid 12) := box27034_13_gram390_run0Rows.map Grid.ofRows
private theorem box27034_13_gram390_run0_eq : (box27034_13_gram389_left.bind (run row27034Orientation.signs 1 0xb310)) = box27034_13_gram390_run0 := by decide +kernel

private theorem box27034_13_gram390_run : box27034_13_gram389_left.bind (run row27034Orientation.signs 1 0xb310) = box27034_13_gram390_run0 :=
  box27034_13_gram390_run0_eq

private def box27034_13_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram390_run0 0 0 0 6 (50342003818983) false).map Grid.toRows)
private def box27034_13_gram390_left : Option (Grid 12) := box27034_13_gram390_leftRows.map Grid.ofRows
private theorem box27034_13_gram390_left_eq : splitChild? row27034Orientation.signs box27034_13_gram390_run0 0 0 0 6 (50342003818983) false = box27034_13_gram390_left := by decide +kernel

private def box27034_13_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram390_run0 0 0 0 6 (50342003818983) true).map Grid.toRows)
private def box27034_13_gram390_right : Option (Grid 12) := box27034_13_gram390_rightRows.map Grid.ofRows
private theorem box27034_13_gram390_right_eq : splitChild? row27034Orientation.signs box27034_13_gram390_run0 0 0 0 6 (50342003818983) true = box27034_13_gram390_right := by decide +kernel

private theorem box27034_13_gram391_run : box27034_13_gram390_left.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram390_left :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram390_left

private def box27034_13_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram390_left 0 0 4 6 (-186300274118918) false).map Grid.toRows)
private def box27034_13_gram391_left : Option (Grid 12) := box27034_13_gram391_leftRows.map Grid.ofRows
private theorem box27034_13_gram391_left_eq : splitChild? row27034Orientation.signs box27034_13_gram390_left 0 0 4 6 (-186300274118918) false = box27034_13_gram391_left := by decide +kernel

private def box27034_13_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram390_left 0 0 4 6 (-186300274118918) true).map Grid.toRows)
private def box27034_13_gram391_right : Option (Grid 12) := box27034_13_gram391_rightRows.map Grid.ofRows
private theorem box27034_13_gram391_right_eq : splitChild? row27034Orientation.signs box27034_13_gram390_left 0 0 4 6 (-186300274118918) true = box27034_13_gram391_right := by decide +kernel

private def box27034_13_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram391_left.bind (run row27034Orientation.signs 5 0xb463b4606340b4966394))).map Grid.toRows)
private def box27034_13_gram392_run0 : Option (Grid 12) := box27034_13_gram392_run0Rows.map Grid.ofRows
private theorem box27034_13_gram392_run0_eq : (box27034_13_gram391_left.bind (run row27034Orientation.signs 5 0xb463b4606340b4966394)) = box27034_13_gram392_run0 := by decide +kernel

private theorem box27034_13_gram392_run : box27034_13_gram391_left.bind (run row27034Orientation.signs 5 0xb463b4606340b4966394) = box27034_13_gram392_run0 :=
  box27034_13_gram392_run0_eq

def box27034_13_gram392 : Tree 12 := .close 5 0xb463b4606340b4966394
private theorem box27034_13_gram392_checked : box27034_13_gram392.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram391_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram392_run (by decide +kernel)

private def box27034_13_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram391_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_13_gram393_run0 : Option (Grid 12) := box27034_13_gram393_run0Rows.map Grid.ofRows
private theorem box27034_13_gram393_run0_eq : (box27034_13_gram391_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_13_gram393_run0 := by decide +kernel

private theorem box27034_13_gram393_run : box27034_13_gram391_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_13_gram393_run0 :=
  box27034_13_gram393_run0_eq

def box27034_13_gram393 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_13_gram393_checked : box27034_13_gram393.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram391_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram393_run (by decide +kernel)

def box27034_13_gram391 : Tree 12 := .split 0 0x0 4 6 (-186300274118918) box27034_13_gram392 box27034_13_gram393
private theorem box27034_13_gram391_checked : box27034_13_gram391.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram390_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram391_run box27034_13_gram391_left_eq box27034_13_gram391_right_eq box27034_13_gram392_checked box27034_13_gram393_checked

private theorem box27034_13_gram394_run : box27034_13_gram390_right.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram390_right :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram390_right

private def box27034_13_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram390_right 0 0 4 6 (-186300274118918) false).map Grid.toRows)
private def box27034_13_gram394_left : Option (Grid 12) := box27034_13_gram394_leftRows.map Grid.ofRows
private theorem box27034_13_gram394_left_eq : splitChild? row27034Orientation.signs box27034_13_gram390_right 0 0 4 6 (-186300274118918) false = box27034_13_gram394_left := by decide +kernel

private def box27034_13_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram390_right 0 0 4 6 (-186300274118918) true).map Grid.toRows)
private def box27034_13_gram394_right : Option (Grid 12) := box27034_13_gram394_rightRows.map Grid.ofRows
private theorem box27034_13_gram394_right_eq : splitChild? row27034Orientation.signs box27034_13_gram390_right 0 0 4 6 (-186300274118918) true = box27034_13_gram394_right := by decide +kernel

private def box27034_13_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram394_left.bind (run row27034Orientation.signs 5 0xb463b4606340b4966394))).map Grid.toRows)
private def box27034_13_gram395_run0 : Option (Grid 12) := box27034_13_gram395_run0Rows.map Grid.ofRows
private theorem box27034_13_gram395_run0_eq : (box27034_13_gram394_left.bind (run row27034Orientation.signs 5 0xb463b4606340b4966394)) = box27034_13_gram395_run0 := by decide +kernel

private theorem box27034_13_gram395_run : box27034_13_gram394_left.bind (run row27034Orientation.signs 5 0xb463b4606340b4966394) = box27034_13_gram395_run0 :=
  box27034_13_gram395_run0_eq

def box27034_13_gram395 : Tree 12 := .close 5 0xb463b4606340b4966394
private theorem box27034_13_gram395_checked : box27034_13_gram395.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram394_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram395_run (by decide +kernel)

private def box27034_13_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram394_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_13_gram396_run0 : Option (Grid 12) := box27034_13_gram396_run0Rows.map Grid.ofRows
private theorem box27034_13_gram396_run0_eq : (box27034_13_gram394_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_13_gram396_run0 := by decide +kernel

private theorem box27034_13_gram396_run : box27034_13_gram394_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_13_gram396_run0 :=
  box27034_13_gram396_run0_eq

def box27034_13_gram396 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_13_gram396_checked : box27034_13_gram396.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram394_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram396_run (by decide +kernel)

def box27034_13_gram394 : Tree 12 := .split 0 0x0 4 6 (-186300274118918) box27034_13_gram395 box27034_13_gram396
private theorem box27034_13_gram394_checked : box27034_13_gram394.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram390_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram394_run box27034_13_gram394_left_eq box27034_13_gram394_right_eq box27034_13_gram395_checked box27034_13_gram396_checked

def box27034_13_gram390 : Tree 12 := .split 1 0xb310 0 6 (50342003818983) box27034_13_gram391 box27034_13_gram394
private theorem box27034_13_gram390_checked : box27034_13_gram390.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram389_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram390_run box27034_13_gram390_left_eq box27034_13_gram390_right_eq box27034_13_gram391_checked box27034_13_gram394_checked

private def box27034_13_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram389_right.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_13_gram397_run0 : Option (Grid 12) := box27034_13_gram397_run0Rows.map Grid.ofRows
private theorem box27034_13_gram397_run0_eq : (box27034_13_gram389_right.bind (run row27034Orientation.signs 1 0xb310)) = box27034_13_gram397_run0 := by decide +kernel

private theorem box27034_13_gram397_run : box27034_13_gram389_right.bind (run row27034Orientation.signs 1 0xb310) = box27034_13_gram397_run0 :=
  box27034_13_gram397_run0_eq

private def box27034_13_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram397_run0 0 0 0 6 (50342003818983) false).map Grid.toRows)
private def box27034_13_gram397_left : Option (Grid 12) := box27034_13_gram397_leftRows.map Grid.ofRows
private theorem box27034_13_gram397_left_eq : splitChild? row27034Orientation.signs box27034_13_gram397_run0 0 0 0 6 (50342003818983) false = box27034_13_gram397_left := by decide +kernel

private def box27034_13_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram397_run0 0 0 0 6 (50342003818983) true).map Grid.toRows)
private def box27034_13_gram397_right : Option (Grid 12) := box27034_13_gram397_rightRows.map Grid.ofRows
private theorem box27034_13_gram397_right_eq : splitChild? row27034Orientation.signs box27034_13_gram397_run0 0 0 0 6 (50342003818983) true = box27034_13_gram397_right := by decide +kernel

private theorem box27034_13_gram398_run : box27034_13_gram397_left.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram397_left :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram397_left

private def box27034_13_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram397_left 0 0 4 6 (-186300274118918) false).map Grid.toRows)
private def box27034_13_gram398_left : Option (Grid 12) := box27034_13_gram398_leftRows.map Grid.ofRows
private theorem box27034_13_gram398_left_eq : splitChild? row27034Orientation.signs box27034_13_gram397_left 0 0 4 6 (-186300274118918) false = box27034_13_gram398_left := by decide +kernel

private def box27034_13_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram397_left 0 0 4 6 (-186300274118918) true).map Grid.toRows)
private def box27034_13_gram398_right : Option (Grid 12) := box27034_13_gram398_rightRows.map Grid.ofRows
private theorem box27034_13_gram398_right_eq : splitChild? row27034Orientation.signs box27034_13_gram397_left 0 0 4 6 (-186300274118918) true = box27034_13_gram398_right := by decide +kernel

private def box27034_13_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram398_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394))).map Grid.toRows)
private def box27034_13_gram399_run0 : Option (Grid 12) := box27034_13_gram399_run0Rows.map Grid.ofRows
private theorem box27034_13_gram399_run0_eq : (box27034_13_gram398_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394)) = box27034_13_gram399_run0 := by decide +kernel

private theorem box27034_13_gram399_run : box27034_13_gram398_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394) = box27034_13_gram399_run0 :=
  box27034_13_gram399_run0_eq

def box27034_13_gram399 : Tree 12 := .close 4 0xb364b460b4966394
private theorem box27034_13_gram399_checked : box27034_13_gram399.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram398_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram399_run (by decide +kernel)

private def box27034_13_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram398_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_13_gram400_run0 : Option (Grid 12) := box27034_13_gram400_run0Rows.map Grid.ofRows
private theorem box27034_13_gram400_run0_eq : (box27034_13_gram398_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_13_gram400_run0 := by decide +kernel

private theorem box27034_13_gram400_run : box27034_13_gram398_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_13_gram400_run0 :=
  box27034_13_gram400_run0_eq

def box27034_13_gram400 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_13_gram400_checked : box27034_13_gram400.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram398_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram400_run (by decide +kernel)

def box27034_13_gram398 : Tree 12 := .split 0 0x0 4 6 (-186300274118918) box27034_13_gram399 box27034_13_gram400
private theorem box27034_13_gram398_checked : box27034_13_gram398.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram397_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram398_run box27034_13_gram398_left_eq box27034_13_gram398_right_eq box27034_13_gram399_checked box27034_13_gram400_checked

private theorem box27034_13_gram401_run : box27034_13_gram397_right.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram397_right :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram397_right

private def box27034_13_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram397_right 0 0 4 6 (-186300274118918) false).map Grid.toRows)
private def box27034_13_gram401_left : Option (Grid 12) := box27034_13_gram401_leftRows.map Grid.ofRows
private theorem box27034_13_gram401_left_eq : splitChild? row27034Orientation.signs box27034_13_gram397_right 0 0 4 6 (-186300274118918) false = box27034_13_gram401_left := by decide +kernel

private def box27034_13_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram397_right 0 0 4 6 (-186300274118918) true).map Grid.toRows)
private def box27034_13_gram401_right : Option (Grid 12) := box27034_13_gram401_rightRows.map Grid.ofRows
private theorem box27034_13_gram401_right_eq : splitChild? row27034Orientation.signs box27034_13_gram397_right 0 0 4 6 (-186300274118918) true = box27034_13_gram401_right := by decide +kernel

private def box27034_13_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram401_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394))).map Grid.toRows)
private def box27034_13_gram402_run0 : Option (Grid 12) := box27034_13_gram402_run0Rows.map Grid.ofRows
private theorem box27034_13_gram402_run0_eq : (box27034_13_gram401_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394)) = box27034_13_gram402_run0 := by decide +kernel

private theorem box27034_13_gram402_run : box27034_13_gram401_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394) = box27034_13_gram402_run0 :=
  box27034_13_gram402_run0_eq

def box27034_13_gram402 : Tree 12 := .close 4 0xb364b460b4966394
private theorem box27034_13_gram402_checked : box27034_13_gram402.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram401_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram402_run (by decide +kernel)

private def box27034_13_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram401_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_13_gram403_run0 : Option (Grid 12) := box27034_13_gram403_run0Rows.map Grid.ofRows
private theorem box27034_13_gram403_run0_eq : (box27034_13_gram401_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_13_gram403_run0 := by decide +kernel

private theorem box27034_13_gram403_run : box27034_13_gram401_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_13_gram403_run0 :=
  box27034_13_gram403_run0_eq

def box27034_13_gram403 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_13_gram403_checked : box27034_13_gram403.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram401_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram403_run (by decide +kernel)

def box27034_13_gram401 : Tree 12 := .split 0 0x0 4 6 (-186300274118918) box27034_13_gram402 box27034_13_gram403
private theorem box27034_13_gram401_checked : box27034_13_gram401.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram397_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram401_run box27034_13_gram401_left_eq box27034_13_gram401_right_eq box27034_13_gram402_checked box27034_13_gram403_checked

def box27034_13_gram397 : Tree 12 := .split 1 0xb310 0 6 (50342003818983) box27034_13_gram398 box27034_13_gram401
private theorem box27034_13_gram397_checked : box27034_13_gram397.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram389_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram397_run box27034_13_gram397_left_eq box27034_13_gram397_right_eq box27034_13_gram398_checked box27034_13_gram401_checked

def box27034_13_gram389 : Tree 12 := .split 2 0xb4966394 0 11 (139105357933463) box27034_13_gram390 box27034_13_gram397
private theorem box27034_13_gram389_checked : box27034_13_gram389.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram388_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram389_run box27034_13_gram389_left_eq box27034_13_gram389_right_eq box27034_13_gram390_checked box27034_13_gram397_checked

private theorem box27034_13_gram404_run : box27034_13_gram388_right.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram388_right :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram388_right

private def box27034_13_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram388_right 0 0 0 11 (139105357933463) false).map Grid.toRows)
private def box27034_13_gram404_left : Option (Grid 12) := box27034_13_gram404_leftRows.map Grid.ofRows
private theorem box27034_13_gram404_left_eq : splitChild? row27034Orientation.signs box27034_13_gram388_right 0 0 0 11 (139105357933463) false = box27034_13_gram404_left := by decide +kernel

private def box27034_13_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram388_right 0 0 0 11 (139105357933463) true).map Grid.toRows)
private def box27034_13_gram404_right : Option (Grid 12) := box27034_13_gram404_rightRows.map Grid.ofRows
private theorem box27034_13_gram404_right_eq : splitChild? row27034Orientation.signs box27034_13_gram388_right 0 0 0 11 (139105357933463) true = box27034_13_gram404_right := by decide +kernel

private def box27034_13_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram404_left.bind (run row27034Orientation.signs 4 0xb430b130b410b310))).map Grid.toRows)
private def box27034_13_gram405_run0 : Option (Grid 12) := box27034_13_gram405_run0Rows.map Grid.ofRows
private theorem box27034_13_gram405_run0_eq : (box27034_13_gram404_left.bind (run row27034Orientation.signs 4 0xb430b130b410b310)) = box27034_13_gram405_run0 := by decide +kernel

private theorem box27034_13_gram405_run : box27034_13_gram404_left.bind (run row27034Orientation.signs 4 0xb430b130b410b310) = box27034_13_gram405_run0 :=
  box27034_13_gram405_run0_eq

private def box27034_13_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram405_run0 0 0 0 6 (50342003818983) false).map Grid.toRows)
private def box27034_13_gram405_left : Option (Grid 12) := box27034_13_gram405_leftRows.map Grid.ofRows
private theorem box27034_13_gram405_left_eq : splitChild? row27034Orientation.signs box27034_13_gram405_run0 0 0 0 6 (50342003818983) false = box27034_13_gram405_left := by decide +kernel

private def box27034_13_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram405_run0 0 0 0 6 (50342003818983) true).map Grid.toRows)
private def box27034_13_gram405_right : Option (Grid 12) := box27034_13_gram405_rightRows.map Grid.ofRows
private theorem box27034_13_gram405_right_eq : splitChild? row27034Orientation.signs box27034_13_gram405_run0 0 0 0 6 (50342003818983) true = box27034_13_gram405_right := by decide +kernel

private def box27034_13_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram405_left.bind (run row27034Orientation.signs 6 0x6430631063b461b461b0b460))).map Grid.toRows)
private def box27034_13_gram406_run0 : Option (Grid 12) := box27034_13_gram406_run0Rows.map Grid.ofRows
private theorem box27034_13_gram406_run0_eq : (box27034_13_gram405_left.bind (run row27034Orientation.signs 6 0x6430631063b461b461b0b460)) = box27034_13_gram406_run0 := by decide +kernel

private theorem box27034_13_gram406_run : box27034_13_gram405_left.bind (run row27034Orientation.signs 6 0x6430631063b461b461b0b460) = box27034_13_gram406_run0 :=
  box27034_13_gram406_run0_eq

def box27034_13_gram406 : Tree 12 := .close 6 0x6430631063b461b461b0b460
private theorem box27034_13_gram406_checked : box27034_13_gram406.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram405_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram406_run (by decide +kernel)

private def box27034_13_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram405_right.bind (run row27034Orientation.signs 12 0x31606340614064306130631063b461b4b394b96461b0b460))).map Grid.toRows)
private def box27034_13_gram407_run0 : Option (Grid 12) := box27034_13_gram407_run0Rows.map Grid.ofRows
private theorem box27034_13_gram407_run0_eq : (box27034_13_gram405_right.bind (run row27034Orientation.signs 12 0x31606340614064306130631063b461b4b394b96461b0b460)) = box27034_13_gram407_run0 := by decide +kernel

private theorem box27034_13_gram407_run : box27034_13_gram405_right.bind (run row27034Orientation.signs 12 0x31606340614064306130631063b461b4b394b96461b0b460) = box27034_13_gram407_run0 :=
  box27034_13_gram407_run0_eq

def box27034_13_gram407 : Tree 12 := .close 12 0x31606340614064306130631063b461b4b394b96461b0b460
private theorem box27034_13_gram407_checked : box27034_13_gram407.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram405_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram407_run (by decide +kernel)

def box27034_13_gram405 : Tree 12 := .split 4 0xb430b130b410b310 0 6 (50342003818983) box27034_13_gram406 box27034_13_gram407
private theorem box27034_13_gram405_checked : box27034_13_gram405.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram404_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram405_run box27034_13_gram405_left_eq box27034_13_gram405_right_eq box27034_13_gram406_checked box27034_13_gram407_checked

private def box27034_13_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram404_right.bind (run row27034Orientation.signs 25 0x6351634165406140613063b454b36143b46250b1423121b0b140321042b663b463b061b021b0b460b260b430b130b410b310))).map Grid.toRows)
private def box27034_13_gram408_run0 : Option (Grid 12) := box27034_13_gram408_run0Rows.map Grid.ofRows
private theorem box27034_13_gram408_run0_eq : (box27034_13_gram404_right.bind (run row27034Orientation.signs 25 0x6351634165406140613063b454b36143b46250b1423121b0b140321042b663b463b061b021b0b460b260b430b130b410b310)) = box27034_13_gram408_run0 := by decide +kernel

private theorem box27034_13_gram408_run : box27034_13_gram404_right.bind (run row27034Orientation.signs 25 0x6351634165406140613063b454b36143b46250b1423121b0b140321042b663b463b061b021b0b460b260b430b130b410b310) = box27034_13_gram408_run0 :=
  box27034_13_gram408_run0_eq

def box27034_13_gram408 : Tree 12 := .close 25 0x6351634165406140613063b454b36143b46250b1423121b0b140321042b663b463b061b021b0b460b260b430b130b410b310
private theorem box27034_13_gram408_checked : box27034_13_gram408.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram404_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram408_run (by decide +kernel)

def box27034_13_gram404 : Tree 12 := .split 0 0x0 0 11 (139105357933463) box27034_13_gram405 box27034_13_gram408
private theorem box27034_13_gram404_checked : box27034_13_gram404.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram388_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram404_run box27034_13_gram404_left_eq box27034_13_gram404_right_eq box27034_13_gram405_checked box27034_13_gram408_checked

def box27034_13_gram388 : Tree 12 := .split 0 0x0 4 6 (-163640562402262) box27034_13_gram389 box27034_13_gram404
private theorem box27034_13_gram388_checked : box27034_13_gram388.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram387_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram388_run box27034_13_gram388_left_eq box27034_13_gram388_right_eq box27034_13_gram389_checked box27034_13_gram404_checked

private def box27034_13_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram387_right.bind (run row27034Orientation.signs 4 0x321021b0b2604260))).map Grid.toRows)
private def box27034_13_gram409_run0 : Option (Grid 12) := box27034_13_gram409_run0Rows.map Grid.ofRows
private theorem box27034_13_gram409_run0_eq : (box27034_13_gram387_right.bind (run row27034Orientation.signs 4 0x321021b0b2604260)) = box27034_13_gram409_run0 := by decide +kernel

private theorem box27034_13_gram409_run : box27034_13_gram387_right.bind (run row27034Orientation.signs 4 0x321021b0b2604260) = box27034_13_gram409_run0 :=
  box27034_13_gram409_run0_eq

private def box27034_13_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram409_run0 0 0 4 6 (-163640562402262) false).map Grid.toRows)
private def box27034_13_gram409_left : Option (Grid 12) := box27034_13_gram409_leftRows.map Grid.ofRows
private theorem box27034_13_gram409_left_eq : splitChild? row27034Orientation.signs box27034_13_gram409_run0 0 0 4 6 (-163640562402262) false = box27034_13_gram409_left := by decide +kernel

private def box27034_13_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram409_run0 0 0 4 6 (-163640562402262) true).map Grid.toRows)
private def box27034_13_gram409_right : Option (Grid 12) := box27034_13_gram409_rightRows.map Grid.ofRows
private theorem box27034_13_gram409_right_eq : splitChild? row27034Orientation.signs box27034_13_gram409_run0 0 0 4 6 (-163640562402262) true = box27034_13_gram409_right := by decide +kernel

private def box27034_13_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram409_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_13_gram410_run0 : Option (Grid 12) := box27034_13_gram410_run0Rows.map Grid.ofRows
private theorem box27034_13_gram410_run0_eq : (box27034_13_gram409_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_13_gram410_run0 := by decide +kernel

private theorem box27034_13_gram410_run : box27034_13_gram409_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_13_gram410_run0 :=
  box27034_13_gram410_run0_eq

private def box27034_13_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram410_run0 0 0 0 11 (139105357933463) false).map Grid.toRows)
private def box27034_13_gram410_left : Option (Grid 12) := box27034_13_gram410_leftRows.map Grid.ofRows
private theorem box27034_13_gram410_left_eq : splitChild? row27034Orientation.signs box27034_13_gram410_run0 0 0 0 11 (139105357933463) false = box27034_13_gram410_left := by decide +kernel

private def box27034_13_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram410_run0 0 0 0 11 (139105357933463) true).map Grid.toRows)
private def box27034_13_gram410_right : Option (Grid 12) := box27034_13_gram410_rightRows.map Grid.ofRows
private theorem box27034_13_gram410_right_eq : splitChild? row27034Orientation.signs box27034_13_gram410_run0 0 0 0 11 (139105357933463) true = box27034_13_gram410_right := by decide +kernel

private def box27034_13_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram410_left.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_13_gram411_run0 : Option (Grid 12) := box27034_13_gram411_run0Rows.map Grid.ofRows
private theorem box27034_13_gram411_run0_eq : (box27034_13_gram410_left.bind (run row27034Orientation.signs 1 0xb310)) = box27034_13_gram411_run0 := by decide +kernel

private theorem box27034_13_gram411_run : box27034_13_gram410_left.bind (run row27034Orientation.signs 1 0xb310) = box27034_13_gram411_run0 :=
  box27034_13_gram411_run0_eq

private def box27034_13_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram411_run0 0 0 0 6 (95661427252294) false).map Grid.toRows)
private def box27034_13_gram411_left : Option (Grid 12) := box27034_13_gram411_leftRows.map Grid.ofRows
private theorem box27034_13_gram411_left_eq : splitChild? row27034Orientation.signs box27034_13_gram411_run0 0 0 0 6 (95661427252294) false = box27034_13_gram411_left := by decide +kernel

private def box27034_13_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram411_run0 0 0 0 6 (95661427252294) true).map Grid.toRows)
private def box27034_13_gram411_right : Option (Grid 12) := box27034_13_gram411_rightRows.map Grid.ofRows
private theorem box27034_13_gram411_right_eq : splitChild? row27034Orientation.signs box27034_13_gram411_run0 0 0 0 6 (95661427252294) true = box27034_13_gram411_right := by decide +kernel

private def box27034_13_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram411_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_13_gram412_run0 : Option (Grid 12) := box27034_13_gram412_run0Rows.map Grid.ofRows
private theorem box27034_13_gram412_run0_eq : (box27034_13_gram411_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_13_gram412_run0 := by decide +kernel

private theorem box27034_13_gram412_run : box27034_13_gram411_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_13_gram412_run0 :=
  box27034_13_gram412_run0_eq

private def box27034_13_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram412_run0 0 0 4 6 (-186300274118918) false).map Grid.toRows)
private def box27034_13_gram412_left : Option (Grid 12) := box27034_13_gram412_leftRows.map Grid.ofRows
private theorem box27034_13_gram412_left_eq : splitChild? row27034Orientation.signs box27034_13_gram412_run0 0 0 4 6 (-186300274118918) false = box27034_13_gram412_left := by decide +kernel

private def box27034_13_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram412_run0 0 0 4 6 (-186300274118918) true).map Grid.toRows)
private def box27034_13_gram412_right : Option (Grid 12) := box27034_13_gram412_rightRows.map Grid.ofRows
private theorem box27034_13_gram412_right_eq : splitChild? row27034Orientation.signs box27034_13_gram412_run0 0 0 4 6 (-186300274118918) true = box27034_13_gram412_right := by decide +kernel

private def box27034_13_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram412_left.bind (run row27034Orientation.signs 15 0x90649062923190319130321090b6b9639143904321b093646340b1406394))).map Grid.toRows)
private def box27034_13_gram413_run0 : Option (Grid 12) := box27034_13_gram413_run0Rows.map Grid.ofRows
private theorem box27034_13_gram413_run0_eq : (box27034_13_gram412_left.bind (run row27034Orientation.signs 15 0x90649062923190319130321090b6b9639143904321b093646340b1406394)) = box27034_13_gram413_run0 := by decide +kernel

private theorem box27034_13_gram413_run : box27034_13_gram412_left.bind (run row27034Orientation.signs 15 0x90649062923190319130321090b6b9639143904321b093646340b1406394) = box27034_13_gram413_run0 :=
  box27034_13_gram413_run0_eq

def box27034_13_gram413 : Tree 12 := .close 15 0x90649062923190319130321090b6b9639143904321b093646340b1406394
private theorem box27034_13_gram413_checked : box27034_13_gram413.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram412_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram413_run (by decide +kernel)

private def box27034_13_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram412_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_13_gram414_run0 : Option (Grid 12) := box27034_13_gram414_run0Rows.map Grid.ofRows
private theorem box27034_13_gram414_run0_eq : (box27034_13_gram412_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_13_gram414_run0 := by decide +kernel

private theorem box27034_13_gram414_run : box27034_13_gram412_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_13_gram414_run0 :=
  box27034_13_gram414_run0_eq

def box27034_13_gram414 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_13_gram414_checked : box27034_13_gram414.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram412_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram414_run (by decide +kernel)

def box27034_13_gram412 : Tree 12 := .split 1 0xb260 4 6 (-186300274118918) box27034_13_gram413 box27034_13_gram414
private theorem box27034_13_gram412_checked : box27034_13_gram412.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram411_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram412_run box27034_13_gram412_left_eq box27034_13_gram412_right_eq box27034_13_gram413_checked box27034_13_gram414_checked

private def box27034_13_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram411_right.bind (run row27034Orientation.signs 2 0xb120b260))).map Grid.toRows)
private def box27034_13_gram415_run0 : Option (Grid 12) := box27034_13_gram415_run0Rows.map Grid.ofRows
private theorem box27034_13_gram415_run0_eq : (box27034_13_gram411_right.bind (run row27034Orientation.signs 2 0xb120b260)) = box27034_13_gram415_run0 := by decide +kernel

private theorem box27034_13_gram415_run : box27034_13_gram411_right.bind (run row27034Orientation.signs 2 0xb120b260) = box27034_13_gram415_run0 :=
  box27034_13_gram415_run0_eq

private def box27034_13_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram415_run0 0 0 4 6 (-186300274118918) false).map Grid.toRows)
private def box27034_13_gram415_left : Option (Grid 12) := box27034_13_gram415_leftRows.map Grid.ofRows
private theorem box27034_13_gram415_left_eq : splitChild? row27034Orientation.signs box27034_13_gram415_run0 0 0 4 6 (-186300274118918) false = box27034_13_gram415_left := by decide +kernel

private def box27034_13_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram415_run0 0 0 4 6 (-186300274118918) true).map Grid.toRows)
private def box27034_13_gram415_right : Option (Grid 12) := box27034_13_gram415_rightRows.map Grid.ofRows
private theorem box27034_13_gram415_right_eq : splitChild? row27034Orientation.signs box27034_13_gram415_run0 0 0 4 6 (-186300274118918) true = box27034_13_gram415_right := by decide +kernel

private def box27034_13_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram415_left.bind (run row27034Orientation.signs 20 0x32403210429692643241923142312140429692b3b963914342313210936421b0b140b49663946340))).map Grid.toRows)
private def box27034_13_gram416_run0 : Option (Grid 12) := box27034_13_gram416_run0Rows.map Grid.ofRows
private theorem box27034_13_gram416_run0_eq : (box27034_13_gram415_left.bind (run row27034Orientation.signs 20 0x32403210429692643241923142312140429692b3b963914342313210936421b0b140b49663946340)) = box27034_13_gram416_run0 := by decide +kernel

private theorem box27034_13_gram416_run : box27034_13_gram415_left.bind (run row27034Orientation.signs 20 0x32403210429692643241923142312140429692b3b963914342313210936421b0b140b49663946340) = box27034_13_gram416_run0 :=
  box27034_13_gram416_run0_eq

def box27034_13_gram416 : Tree 12 := .close 20 0x32403210429692643241923142312140429692b3b963914342313210936421b0b140b49663946340
private theorem box27034_13_gram416_checked : box27034_13_gram416.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram415_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram416_run (by decide +kernel)

private def box27034_13_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram415_right.bind (run row27034Orientation.signs 9 0xb094b9649043b46090b6b9649364b4636340))).map Grid.toRows)
private def box27034_13_gram417_run0 : Option (Grid 12) := box27034_13_gram417_run0Rows.map Grid.ofRows
private theorem box27034_13_gram417_run0_eq : (box27034_13_gram415_right.bind (run row27034Orientation.signs 9 0xb094b9649043b46090b6b9649364b4636340)) = box27034_13_gram417_run0 := by decide +kernel

private theorem box27034_13_gram417_run : box27034_13_gram415_right.bind (run row27034Orientation.signs 9 0xb094b9649043b46090b6b9649364b4636340) = box27034_13_gram417_run0 :=
  box27034_13_gram417_run0_eq

def box27034_13_gram417 : Tree 12 := .close 9 0xb094b9649043b46090b6b9649364b4636340
private theorem box27034_13_gram417_checked : box27034_13_gram417.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram415_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram417_run (by decide +kernel)

def box27034_13_gram415 : Tree 12 := .split 2 0xb120b260 4 6 (-186300274118918) box27034_13_gram416 box27034_13_gram417
private theorem box27034_13_gram415_checked : box27034_13_gram415.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram411_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram415_run box27034_13_gram415_left_eq box27034_13_gram415_right_eq box27034_13_gram416_checked box27034_13_gram417_checked

def box27034_13_gram411 : Tree 12 := .split 1 0xb310 0 6 (95661427252294) box27034_13_gram412 box27034_13_gram415
private theorem box27034_13_gram411_checked : box27034_13_gram411.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram410_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram411_run box27034_13_gram411_left_eq box27034_13_gram411_right_eq box27034_13_gram412_checked box27034_13_gram415_checked

private def box27034_13_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram410_right.bind (run row27034Orientation.signs 2 0xb130b310))).map Grid.toRows)
private def box27034_13_gram418_run0 : Option (Grid 12) := box27034_13_gram418_run0Rows.map Grid.ofRows
private theorem box27034_13_gram418_run0_eq : (box27034_13_gram410_right.bind (run row27034Orientation.signs 2 0xb130b310)) = box27034_13_gram418_run0 := by decide +kernel

private theorem box27034_13_gram418_run : box27034_13_gram410_right.bind (run row27034Orientation.signs 2 0xb130b310) = box27034_13_gram418_run0 :=
  box27034_13_gram418_run0_eq

private def box27034_13_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram418_run0 0 0 0 6 (95661427252294) false).map Grid.toRows)
private def box27034_13_gram418_left : Option (Grid 12) := box27034_13_gram418_leftRows.map Grid.ofRows
private theorem box27034_13_gram418_left_eq : splitChild? row27034Orientation.signs box27034_13_gram418_run0 0 0 0 6 (95661427252294) false = box27034_13_gram418_left := by decide +kernel

private def box27034_13_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram418_run0 0 0 0 6 (95661427252294) true).map Grid.toRows)
private def box27034_13_gram418_right : Option (Grid 12) := box27034_13_gram418_rightRows.map Grid.ofRows
private theorem box27034_13_gram418_right_eq : splitChild? row27034Orientation.signs box27034_13_gram418_run0 0 0 0 6 (95661427252294) true = box27034_13_gram418_right := by decide +kernel

private theorem box27034_13_gram419_run : box27034_13_gram418_left.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram418_left :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram418_left

private def box27034_13_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram418_left 0 0 4 6 (-186300274118918) false).map Grid.toRows)
private def box27034_13_gram419_left : Option (Grid 12) := box27034_13_gram419_leftRows.map Grid.ofRows
private theorem box27034_13_gram419_left_eq : splitChild? row27034Orientation.signs box27034_13_gram418_left 0 0 4 6 (-186300274118918) false = box27034_13_gram419_left := by decide +kernel

private def box27034_13_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram418_left 0 0 4 6 (-186300274118918) true).map Grid.toRows)
private def box27034_13_gram419_right : Option (Grid 12) := box27034_13_gram419_rightRows.map Grid.ofRows
private theorem box27034_13_gram419_right_eq : splitChild? row27034Orientation.signs box27034_13_gram418_left 0 0 4 6 (-186300274118918) true = box27034_13_gram419_right := by decide +kernel

private def box27034_13_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram419_left.bind (run row27034Orientation.signs 11 0x10939143904393b690b6b9649364b4636340b4966394))).map Grid.toRows)
private def box27034_13_gram420_run0 : Option (Grid 12) := box27034_13_gram420_run0Rows.map Grid.ofRows
private theorem box27034_13_gram420_run0_eq : (box27034_13_gram419_left.bind (run row27034Orientation.signs 11 0x10939143904393b690b6b9649364b4636340b4966394)) = box27034_13_gram420_run0 := by decide +kernel

private theorem box27034_13_gram420_run : box27034_13_gram419_left.bind (run row27034Orientation.signs 11 0x10939143904393b690b6b9649364b4636340b4966394) = box27034_13_gram420_run0 :=
  box27034_13_gram420_run0_eq

def box27034_13_gram420 : Tree 12 := .close 11 0x10939143904393b690b6b9649364b4636340b4966394
private theorem box27034_13_gram420_checked : box27034_13_gram420.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram419_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram420_run (by decide +kernel)

private def box27034_13_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram419_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_13_gram421_run0 : Option (Grid 12) := box27034_13_gram421_run0Rows.map Grid.ofRows
private theorem box27034_13_gram421_run0_eq : (box27034_13_gram419_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_13_gram421_run0 := by decide +kernel

private theorem box27034_13_gram421_run : box27034_13_gram419_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_13_gram421_run0 :=
  box27034_13_gram421_run0_eq

def box27034_13_gram421 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_13_gram421_checked : box27034_13_gram421.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram419_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram421_run (by decide +kernel)

def box27034_13_gram419 : Tree 12 := .split 0 0x0 4 6 (-186300274118918) box27034_13_gram420 box27034_13_gram421
private theorem box27034_13_gram419_checked : box27034_13_gram419.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram418_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram419_run box27034_13_gram419_left_eq box27034_13_gram419_right_eq box27034_13_gram420_checked box27034_13_gram421_checked

private def box27034_13_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram418_right.bind (run row27034Orientation.signs 6 0x4231b310321021b0b120b260))).map Grid.toRows)
private def box27034_13_gram422_run0 : Option (Grid 12) := box27034_13_gram422_run0Rows.map Grid.ofRows
private theorem box27034_13_gram422_run0_eq : (box27034_13_gram418_right.bind (run row27034Orientation.signs 6 0x4231b310321021b0b120b260)) = box27034_13_gram422_run0 := by decide +kernel

private theorem box27034_13_gram422_run : box27034_13_gram418_right.bind (run row27034Orientation.signs 6 0x4231b310321021b0b120b260) = box27034_13_gram422_run0 :=
  box27034_13_gram422_run0_eq

private def box27034_13_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram422_run0 0 0 4 6 (-186300274118918) false).map Grid.toRows)
private def box27034_13_gram422_left : Option (Grid 12) := box27034_13_gram422_leftRows.map Grid.ofRows
private theorem box27034_13_gram422_left_eq : splitChild? row27034Orientation.signs box27034_13_gram422_run0 0 0 4 6 (-186300274118918) false = box27034_13_gram422_left := by decide +kernel

private def box27034_13_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram422_run0 0 0 4 6 (-186300274118918) true).map Grid.toRows)
private def box27034_13_gram422_right : Option (Grid 12) := box27034_13_gram422_rightRows.map Grid.ofRows
private theorem box27034_13_gram422_right_eq : splitChild? row27034Orientation.signs box27034_13_gram422_run0 0 0 4 6 (-186300274118918) true = box27034_13_gram422_right := by decide +kernel

private def box27034_13_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram422_left.bind (run row27034Orientation.signs 24 0x914091309062604292414231903121409130321090b6429692b3b9639063914321404296936492b3b963639493646340))).map Grid.toRows)
private def box27034_13_gram423_run0 : Option (Grid 12) := box27034_13_gram423_run0Rows.map Grid.ofRows
private theorem box27034_13_gram423_run0_eq : (box27034_13_gram422_left.bind (run row27034Orientation.signs 24 0x914091309062604292414231903121409130321090b6429692b3b9639063914321404296936492b3b963639493646340)) = box27034_13_gram423_run0 := by decide +kernel

private theorem box27034_13_gram423_run : box27034_13_gram422_left.bind (run row27034Orientation.signs 24 0x914091309062604292414231903121409130321090b6429692b3b9639063914321404296936492b3b963639493646340) = box27034_13_gram423_run0 :=
  box27034_13_gram423_run0_eq

def box27034_13_gram423 : Tree 12 := .close 24 0x914091309062604292414231903121409130321090b6429692b3b9639063914321404296936492b3b963639493646340
private theorem box27034_13_gram423_checked : box27034_13_gram423.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram422_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram423_run (by decide +kernel)

private def box27034_13_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram422_right.bind (run row27034Orientation.signs 4 0xb064b460b4636340))).map Grid.toRows)
private def box27034_13_gram424_run0 : Option (Grid 12) := box27034_13_gram424_run0Rows.map Grid.ofRows
private theorem box27034_13_gram424_run0_eq : (box27034_13_gram422_right.bind (run row27034Orientation.signs 4 0xb064b460b4636340)) = box27034_13_gram424_run0 := by decide +kernel

private theorem box27034_13_gram424_run : box27034_13_gram422_right.bind (run row27034Orientation.signs 4 0xb064b460b4636340) = box27034_13_gram424_run0 :=
  box27034_13_gram424_run0_eq

def box27034_13_gram424 : Tree 12 := .close 4 0xb064b460b4636340
private theorem box27034_13_gram424_checked : box27034_13_gram424.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram422_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram424_run (by decide +kernel)

def box27034_13_gram422 : Tree 12 := .split 6 0x4231b310321021b0b120b260 4 6 (-186300274118918) box27034_13_gram423 box27034_13_gram424
private theorem box27034_13_gram422_checked : box27034_13_gram422.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram418_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram422_run box27034_13_gram422_left_eq box27034_13_gram422_right_eq box27034_13_gram423_checked box27034_13_gram424_checked

def box27034_13_gram418 : Tree 12 := .split 2 0xb130b310 0 6 (95661427252294) box27034_13_gram419 box27034_13_gram422
private theorem box27034_13_gram418_checked : box27034_13_gram418.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram410_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram418_run box27034_13_gram418_left_eq box27034_13_gram418_right_eq box27034_13_gram419_checked box27034_13_gram422_checked

def box27034_13_gram410 : Tree 12 := .split 2 0xb4966394 0 11 (139105357933463) box27034_13_gram411 box27034_13_gram418
private theorem box27034_13_gram410_checked : box27034_13_gram410.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram409_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram410_run box27034_13_gram410_left_eq box27034_13_gram410_right_eq box27034_13_gram411_checked box27034_13_gram418_checked

private theorem box27034_13_gram425_run : box27034_13_gram409_right.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram409_right :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram409_right

private def box27034_13_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram409_right 0 0 0 11 (139105357933463) false).map Grid.toRows)
private def box27034_13_gram425_left : Option (Grid 12) := box27034_13_gram425_leftRows.map Grid.ofRows
private theorem box27034_13_gram425_left_eq : splitChild? row27034Orientation.signs box27034_13_gram409_right 0 0 0 11 (139105357933463) false = box27034_13_gram425_left := by decide +kernel

private def box27034_13_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram409_right 0 0 0 11 (139105357933463) true).map Grid.toRows)
private def box27034_13_gram425_right : Option (Grid 12) := box27034_13_gram425_rightRows.map Grid.ofRows
private theorem box27034_13_gram425_right_eq : splitChild? row27034Orientation.signs box27034_13_gram409_right 0 0 0 11 (139105357933463) true = box27034_13_gram425_right := by decide +kernel

private def box27034_13_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram425_left.bind (run row27034Orientation.signs 5 0x321021b0b260b430b130))).map Grid.toRows)
private def box27034_13_gram426_run0 : Option (Grid 12) := box27034_13_gram426_run0Rows.map Grid.ofRows
private theorem box27034_13_gram426_run0_eq : (box27034_13_gram425_left.bind (run row27034Orientation.signs 5 0x321021b0b260b430b130)) = box27034_13_gram426_run0 := by decide +kernel

private theorem box27034_13_gram426_run : box27034_13_gram425_left.bind (run row27034Orientation.signs 5 0x321021b0b260b430b130) = box27034_13_gram426_run0 :=
  box27034_13_gram426_run0_eq

private def box27034_13_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram426_run0 0 0 0 6 (95661427252294) false).map Grid.toRows)
private def box27034_13_gram426_left : Option (Grid 12) := box27034_13_gram426_leftRows.map Grid.ofRows
private theorem box27034_13_gram426_left_eq : splitChild? row27034Orientation.signs box27034_13_gram426_run0 0 0 0 6 (95661427252294) false = box27034_13_gram426_left := by decide +kernel

private def box27034_13_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram426_run0 0 0 0 6 (95661427252294) true).map Grid.toRows)
private def box27034_13_gram426_right : Option (Grid 12) := box27034_13_gram426_rightRows.map Grid.ofRows
private theorem box27034_13_gram426_right_eq : splitChild? row27034Orientation.signs box27034_13_gram426_run0 0 0 0 6 (95661427252294) true = box27034_13_gram426_right := by decide +kernel

private def box27034_13_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram426_left.bind (run row27034Orientation.signs 6 0x642042b6423121b0b460b260))).map Grid.toRows)
private def box27034_13_gram427_run0 : Option (Grid 12) := box27034_13_gram427_run0Rows.map Grid.ofRows
private theorem box27034_13_gram427_run0_eq : (box27034_13_gram426_left.bind (run row27034Orientation.signs 6 0x642042b6423121b0b460b260)) = box27034_13_gram427_run0 := by decide +kernel

private theorem box27034_13_gram427_run : box27034_13_gram426_left.bind (run row27034Orientation.signs 6 0x642042b6423121b0b460b260) = box27034_13_gram427_run0 :=
  box27034_13_gram427_run0_eq

def box27034_13_gram427 : Tree 12 := .close 6 0x642042b6423121b0b460b260
private theorem box27034_13_gram427_checked : box27034_13_gram427.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram426_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram427_run (by decide +kernel)

private def box27034_13_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram426_right.bind (run row27034Orientation.signs 4 0xb410b310b120b260))).map Grid.toRows)
private def box27034_13_gram428_run0 : Option (Grid 12) := box27034_13_gram428_run0Rows.map Grid.ofRows
private theorem box27034_13_gram428_run0_eq : (box27034_13_gram426_right.bind (run row27034Orientation.signs 4 0xb410b310b120b260)) = box27034_13_gram428_run0 := by decide +kernel

private theorem box27034_13_gram428_run : box27034_13_gram426_right.bind (run row27034Orientation.signs 4 0xb410b310b120b260) = box27034_13_gram428_run0 :=
  box27034_13_gram428_run0_eq

private def box27034_13_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram428_run0 0 0 4 6 (-140980850685607) false).map Grid.toRows)
private def box27034_13_gram428_left : Option (Grid 12) := box27034_13_gram428_leftRows.map Grid.ofRows
private theorem box27034_13_gram428_left_eq : splitChild? row27034Orientation.signs box27034_13_gram428_run0 0 0 4 6 (-140980850685607) false = box27034_13_gram428_left := by decide +kernel

private def box27034_13_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram428_run0 0 0 4 6 (-140980850685607) true).map Grid.toRows)
private def box27034_13_gram428_right : Option (Grid 12) := box27034_13_gram428_rightRows.map Grid.ofRows
private theorem box27034_13_gram428_right_eq : splitChild? row27034Orientation.signs box27034_13_gram428_run0 0 0 4 6 (-140980850685607) true = box27034_13_gram428_right := by decide +kernel

private def box27034_13_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram428_left.bind (run row27034Orientation.signs 4 0xb064b46363406394))).map Grid.toRows)
private def box27034_13_gram429_run0 : Option (Grid 12) := box27034_13_gram429_run0Rows.map Grid.ofRows
private theorem box27034_13_gram429_run0_eq : (box27034_13_gram428_left.bind (run row27034Orientation.signs 4 0xb064b46363406394)) = box27034_13_gram429_run0 := by decide +kernel

private theorem box27034_13_gram429_run : box27034_13_gram428_left.bind (run row27034Orientation.signs 4 0xb064b46363406394) = box27034_13_gram429_run0 :=
  box27034_13_gram429_run0_eq

def box27034_13_gram429 : Tree 12 := .close 4 0xb064b46363406394
private theorem box27034_13_gram429_checked : box27034_13_gram429.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram428_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram429_run (by decide +kernel)

private def box27034_13_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram428_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_13_gram430_run0 : Option (Grid 12) := box27034_13_gram430_run0Rows.map Grid.ofRows
private theorem box27034_13_gram430_run0_eq : (box27034_13_gram428_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_13_gram430_run0 := by decide +kernel

private theorem box27034_13_gram430_run : box27034_13_gram428_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_13_gram430_run0 :=
  box27034_13_gram430_run0_eq

def box27034_13_gram430 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_13_gram430_checked : box27034_13_gram430.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram428_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram430_run (by decide +kernel)

def box27034_13_gram428 : Tree 12 := .split 4 0xb410b310b120b260 4 6 (-140980850685607) box27034_13_gram429 box27034_13_gram430
private theorem box27034_13_gram428_checked : box27034_13_gram428.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram426_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram428_run box27034_13_gram428_left_eq box27034_13_gram428_right_eq box27034_13_gram429_checked box27034_13_gram430_checked

def box27034_13_gram426 : Tree 12 := .split 5 0x321021b0b260b430b130 0 6 (95661427252294) box27034_13_gram427 box27034_13_gram428
private theorem box27034_13_gram426_checked : box27034_13_gram426.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram425_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram426_run box27034_13_gram426_left_eq box27034_13_gram426_right_eq box27034_13_gram427_checked box27034_13_gram428_checked

private def box27034_13_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram425_right.bind (run row27034Orientation.signs 18 0x4260642042b6604242312140b210321042b6b143423121b0b460b260b430b130b410b310))).map Grid.toRows)
private def box27034_13_gram431_run0 : Option (Grid 12) := box27034_13_gram431_run0Rows.map Grid.ofRows
private theorem box27034_13_gram431_run0_eq : (box27034_13_gram425_right.bind (run row27034Orientation.signs 18 0x4260642042b6604242312140b210321042b6b143423121b0b460b260b430b130b410b310)) = box27034_13_gram431_run0 := by decide +kernel

private theorem box27034_13_gram431_run : box27034_13_gram425_right.bind (run row27034Orientation.signs 18 0x4260642042b6604242312140b210321042b6b143423121b0b460b260b430b130b410b310) = box27034_13_gram431_run0 :=
  box27034_13_gram431_run0_eq

def box27034_13_gram431 : Tree 12 := .close 18 0x4260642042b6604242312140b210321042b6b143423121b0b460b260b430b130b410b310
private theorem box27034_13_gram431_checked : box27034_13_gram431.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram425_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram431_run (by decide +kernel)

def box27034_13_gram425 : Tree 12 := .split 0 0x0 0 11 (139105357933463) box27034_13_gram426 box27034_13_gram431
private theorem box27034_13_gram425_checked : box27034_13_gram425.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram409_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram425_run box27034_13_gram425_left_eq box27034_13_gram425_right_eq box27034_13_gram426_checked box27034_13_gram431_checked

def box27034_13_gram409 : Tree 12 := .split 4 0x321021b0b2604260 4 6 (-163640562402262) box27034_13_gram410 box27034_13_gram425
private theorem box27034_13_gram409_checked : box27034_13_gram409.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram387_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram409_run box27034_13_gram409_left_eq box27034_13_gram409_right_eq box27034_13_gram410_checked box27034_13_gram425_checked

def box27034_13_gram387 : Tree 12 := .split 1 0xb130 0 6 (73001715535639) box27034_13_gram388 box27034_13_gram409
private theorem box27034_13_gram387_checked : box27034_13_gram387.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram386_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram387_run box27034_13_gram387_left_eq box27034_13_gram387_right_eq box27034_13_gram388_checked box27034_13_gram409_checked

private def box27034_13_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram386_right.bind (run row27034Orientation.signs 10 0xb180541054b380b350b3814384b063b0b430b310))).map Grid.toRows)
private def box27034_13_gram432_run0 : Option (Grid 12) := box27034_13_gram432_run0Rows.map Grid.ofRows
private theorem box27034_13_gram432_run0_eq : (box27034_13_gram386_right.bind (run row27034Orientation.signs 10 0xb180541054b380b350b3814384b063b0b430b310)) = box27034_13_gram432_run0 := by decide +kernel

private theorem box27034_13_gram432_run : box27034_13_gram386_right.bind (run row27034Orientation.signs 10 0xb180541054b380b350b3814384b063b0b430b310) = box27034_13_gram432_run0 :=
  box27034_13_gram432_run0_eq

private def box27034_13_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram432_run0 0 0 0 6 (73001715535639) false).map Grid.toRows)
private def box27034_13_gram432_left : Option (Grid 12) := box27034_13_gram432_leftRows.map Grid.ofRows
private theorem box27034_13_gram432_left_eq : splitChild? row27034Orientation.signs box27034_13_gram432_run0 0 0 0 6 (73001715535639) false = box27034_13_gram432_left := by decide +kernel

private def box27034_13_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram432_run0 0 0 0 6 (73001715535639) true).map Grid.toRows)
private def box27034_13_gram432_right : Option (Grid 12) := box27034_13_gram432_rightRows.map Grid.ofRows
private theorem box27034_13_gram432_right_eq : splitChild? row27034Orientation.signs box27034_13_gram432_run0 0 0 0 6 (73001715535639) true = box27034_13_gram432_right := by decide +kernel

private def box27034_13_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram432_left.bind (run row27034Orientation.signs 18 0xb36464b3b46363406410631061b560b563b4b480b18061806540614060b580b36540b310))).map Grid.toRows)
private def box27034_13_gram433_run0 : Option (Grid 12) := box27034_13_gram433_run0Rows.map Grid.ofRows
private theorem box27034_13_gram433_run0_eq : (box27034_13_gram432_left.bind (run row27034Orientation.signs 18 0xb36464b3b46363406410631061b560b563b4b480b18061806540614060b580b36540b310)) = box27034_13_gram433_run0 := by decide +kernel

private theorem box27034_13_gram433_run : box27034_13_gram432_left.bind (run row27034Orientation.signs 18 0xb36464b3b46363406410631061b560b563b4b480b18061806540614060b580b36540b310) = box27034_13_gram433_run0 :=
  box27034_13_gram433_run0_eq

def box27034_13_gram433 : Tree 12 := .close 18 0xb36464b3b46363406410631061b560b563b4b480b18061806540614060b580b36540b310
private theorem box27034_13_gram433_checked : box27034_13_gram433.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram432_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram433_run (by decide +kernel)

private def box27034_13_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram432_right.bind (run row27034Orientation.signs 13 0x42313210218082b642b686b0b480b21080b3b14365b061b0b310))).map Grid.toRows)
private def box27034_13_gram434_run0 : Option (Grid 12) := box27034_13_gram434_run0Rows.map Grid.ofRows
private theorem box27034_13_gram434_run0_eq : (box27034_13_gram432_right.bind (run row27034Orientation.signs 13 0x42313210218082b642b686b0b480b21080b3b14365b061b0b310)) = box27034_13_gram434_run0 := by decide +kernel

private theorem box27034_13_gram434_run : box27034_13_gram432_right.bind (run row27034Orientation.signs 13 0x42313210218082b642b686b0b480b21080b3b14365b061b0b310) = box27034_13_gram434_run0 :=
  box27034_13_gram434_run0_eq

private def box27034_13_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram434_run0 0 0 4 6 (-163640562402262) false).map Grid.toRows)
private def box27034_13_gram434_left : Option (Grid 12) := box27034_13_gram434_leftRows.map Grid.ofRows
private theorem box27034_13_gram434_left_eq : splitChild? row27034Orientation.signs box27034_13_gram434_run0 0 0 4 6 (-163640562402262) false = box27034_13_gram434_left := by decide +kernel

private def box27034_13_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram434_run0 0 0 4 6 (-163640562402262) true).map Grid.toRows)
private def box27034_13_gram434_right : Option (Grid 12) := box27034_13_gram434_rightRows.map Grid.ofRows
private theorem box27034_13_gram434_right_eq : splitChild? row27034Orientation.signs box27034_13_gram434_run0 0 0 4 6 (-163640562402262) true = box27034_13_gram434_right := by decide +kernel

private def box27034_13_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram434_left.bind (run row27034Orientation.signs 9 0x3210324021403241423121404231214042b6))).map Grid.toRows)
private def box27034_13_gram435_run0 : Option (Grid 12) := box27034_13_gram435_run0Rows.map Grid.ofRows
private theorem box27034_13_gram435_run0_eq : (box27034_13_gram434_left.bind (run row27034Orientation.signs 9 0x3210324021403241423121404231214042b6)) = box27034_13_gram435_run0 := by decide +kernel

private theorem box27034_13_gram435_run : box27034_13_gram434_left.bind (run row27034Orientation.signs 9 0x3210324021403241423121404231214042b6) = box27034_13_gram435_run0 :=
  box27034_13_gram435_run0_eq

def box27034_13_gram435 : Tree 12 := .close 9 0x3210324021403241423121404231214042b6
private theorem box27034_13_gram435_checked : box27034_13_gram435.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram434_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram435_run (by decide +kernel)

private def box27034_13_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram434_right.bind (run row27034Orientation.signs 7 0x321032b621b663b561b563b46540))).map Grid.toRows)
private def box27034_13_gram436_run0 : Option (Grid 12) := box27034_13_gram436_run0Rows.map Grid.ofRows
private theorem box27034_13_gram436_run0_eq : (box27034_13_gram434_right.bind (run row27034Orientation.signs 7 0x321032b621b663b561b563b46540)) = box27034_13_gram436_run0 := by decide +kernel

private theorem box27034_13_gram436_run : box27034_13_gram434_right.bind (run row27034Orientation.signs 7 0x321032b621b663b561b563b46540) = box27034_13_gram436_run0 :=
  box27034_13_gram436_run0_eq

def box27034_13_gram436 : Tree 12 := .close 7 0x321032b621b663b561b563b46540
private theorem box27034_13_gram436_checked : box27034_13_gram436.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram434_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram436_run (by decide +kernel)

def box27034_13_gram434 : Tree 12 := .split 13 0x42313210218082b642b686b0b480b21080b3b14365b061b0b310 4 6 (-163640562402262) box27034_13_gram435 box27034_13_gram436
private theorem box27034_13_gram434_checked : box27034_13_gram434.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram432_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram434_run box27034_13_gram434_left_eq box27034_13_gram434_right_eq box27034_13_gram435_checked box27034_13_gram436_checked

def box27034_13_gram432 : Tree 12 := .split 10 0xb180541054b380b350b3814384b063b0b430b310 0 6 (73001715535639) box27034_13_gram433 box27034_13_gram434
private theorem box27034_13_gram432_checked : box27034_13_gram432.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram386_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram432_run box27034_13_gram432_left_eq box27034_13_gram432_right_eq box27034_13_gram433_checked box27034_13_gram434_checked

def box27034_13_gram386 : Tree 12 := .split 0 0x0 0 11 (162390233900833) box27034_13_gram387 box27034_13_gram432
private theorem box27034_13_gram386_checked : box27034_13_gram386.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram385_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram386_run box27034_13_gram386_left_eq box27034_13_gram386_right_eq box27034_13_gram387_checked box27034_13_gram432_checked

private theorem box27034_13_gram437_run : box27034_13_gram385_right.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram385_right :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram385_right

private def box27034_13_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram385_right 0 0 0 11 (162390233900833) false).map Grid.toRows)
private def box27034_13_gram437_left : Option (Grid 12) := box27034_13_gram437_leftRows.map Grid.ofRows
private theorem box27034_13_gram437_left_eq : splitChild? row27034Orientation.signs box27034_13_gram385_right 0 0 0 11 (162390233900833) false = box27034_13_gram437_left := by decide +kernel

private def box27034_13_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram385_right 0 0 0 11 (162390233900833) true).map Grid.toRows)
private def box27034_13_gram437_right : Option (Grid 12) := box27034_13_gram437_rightRows.map Grid.ofRows
private theorem box27034_13_gram437_right_eq : splitChild? row27034Orientation.signs box27034_13_gram385_right 0 0 0 11 (162390233900833) true = box27034_13_gram437_right := by decide +kernel

private def box27034_13_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram437_left.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_13_gram438_run0 : Option (Grid 12) := box27034_13_gram438_run0Rows.map Grid.ofRows
private theorem box27034_13_gram438_run0_eq : (box27034_13_gram437_left.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_13_gram438_run0 := by decide +kernel

private theorem box27034_13_gram438_run : box27034_13_gram437_left.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_13_gram438_run0 :=
  box27034_13_gram438_run0_eq

private def box27034_13_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram438_run0 0 0 4 6 (-73001715535640) false).map Grid.toRows)
private def box27034_13_gram438_left : Option (Grid 12) := box27034_13_gram438_leftRows.map Grid.ofRows
private theorem box27034_13_gram438_left_eq : splitChild? row27034Orientation.signs box27034_13_gram438_run0 0 0 4 6 (-73001715535640) false = box27034_13_gram438_left := by decide +kernel

private def box27034_13_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram438_run0 0 0 4 6 (-73001715535640) true).map Grid.toRows)
private def box27034_13_gram438_right : Option (Grid 12) := box27034_13_gram438_rightRows.map Grid.ofRows
private theorem box27034_13_gram438_right_eq : splitChild? row27034Orientation.signs box27034_13_gram438_run0 0 0 4 6 (-73001715535640) true = box27034_13_gram438_right := by decide +kernel

private theorem box27034_13_gram439_run : box27034_13_gram438_left.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram438_left :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram438_left

private def box27034_13_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram438_left 0 0 0 6 (73001715535639) false).map Grid.toRows)
private def box27034_13_gram439_left : Option (Grid 12) := box27034_13_gram439_leftRows.map Grid.ofRows
private theorem box27034_13_gram439_left_eq : splitChild? row27034Orientation.signs box27034_13_gram438_left 0 0 0 6 (73001715535639) false = box27034_13_gram439_left := by decide +kernel

private def box27034_13_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram438_left 0 0 0 6 (73001715535639) true).map Grid.toRows)
private def box27034_13_gram439_right : Option (Grid 12) := box27034_13_gram439_rightRows.map Grid.ofRows
private theorem box27034_13_gram439_right_eq : splitChild? row27034Orientation.signs box27034_13_gram438_left 0 0 0 6 (73001715535639) true = box27034_13_gram439_right := by decide +kernel

private def box27034_13_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram439_left.bind (run row27034Orientation.signs 8 0xb46363406310614361b0b46063406320))).map Grid.toRows)
private def box27034_13_gram440_run0 : Option (Grid 12) := box27034_13_gram440_run0Rows.map Grid.ofRows
private theorem box27034_13_gram440_run0_eq : (box27034_13_gram439_left.bind (run row27034Orientation.signs 8 0xb46363406310614361b0b46063406320)) = box27034_13_gram440_run0 := by decide +kernel

private theorem box27034_13_gram440_run : box27034_13_gram439_left.bind (run row27034Orientation.signs 8 0xb46363406310614361b0b46063406320) = box27034_13_gram440_run0 :=
  box27034_13_gram440_run0_eq

def box27034_13_gram440 : Tree 12 := .close 8 0xb46363406310614361b0b46063406320
private theorem box27034_13_gram440_checked : box27034_13_gram440.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram439_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram440_run (by decide +kernel)

private def box27034_13_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram439_right.bind (run row27034Orientation.signs 8 0x614363b16341614061b0b140b4606340))).map Grid.toRows)
private def box27034_13_gram441_run0 : Option (Grid 12) := box27034_13_gram441_run0Rows.map Grid.ofRows
private theorem box27034_13_gram441_run0_eq : (box27034_13_gram439_right.bind (run row27034Orientation.signs 8 0x614363b16341614061b0b140b4606340)) = box27034_13_gram441_run0 := by decide +kernel

private theorem box27034_13_gram441_run : box27034_13_gram439_right.bind (run row27034Orientation.signs 8 0x614363b16341614061b0b140b4606340) = box27034_13_gram441_run0 :=
  box27034_13_gram441_run0_eq

def box27034_13_gram441 : Tree 12 := .close 8 0x614363b16341614061b0b140b4606340
private theorem box27034_13_gram441_checked : box27034_13_gram441.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram439_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram441_run (by decide +kernel)

def box27034_13_gram439 : Tree 12 := .split 0 0x0 0 6 (73001715535639) box27034_13_gram440 box27034_13_gram441
private theorem box27034_13_gram439_checked : box27034_13_gram439.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram438_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram439_run box27034_13_gram439_left_eq box27034_13_gram439_right_eq box27034_13_gram440_checked box27034_13_gram441_checked

private def box27034_13_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram438_right.bind (run row27034Orientation.signs 12 0xb463634163406310614361b0b14063106143b46063406140))).map Grid.toRows)
private def box27034_13_gram442_run0 : Option (Grid 12) := box27034_13_gram442_run0Rows.map Grid.ofRows
private theorem box27034_13_gram442_run0_eq : (box27034_13_gram438_right.bind (run row27034Orientation.signs 12 0xb463634163406310614361b0b14063106143b46063406140)) = box27034_13_gram442_run0 := by decide +kernel

private theorem box27034_13_gram442_run : box27034_13_gram438_right.bind (run row27034Orientation.signs 12 0xb463634163406310614361b0b14063106143b46063406140) = box27034_13_gram442_run0 :=
  box27034_13_gram442_run0_eq

def box27034_13_gram442 : Tree 12 := .close 12 0xb463634163406310614361b0b14063106143b46063406140
private theorem box27034_13_gram442_checked : box27034_13_gram442.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram438_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram442_run (by decide +kernel)

def box27034_13_gram438 : Tree 12 := .split 2 0xb430b310 4 6 (-73001715535640) box27034_13_gram439 box27034_13_gram442
private theorem box27034_13_gram438_checked : box27034_13_gram438.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram437_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram438_run box27034_13_gram438_left_eq box27034_13_gram438_right_eq box27034_13_gram439_checked box27034_13_gram442_checked

private def box27034_13_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram437_right.bind (run row27034Orientation.signs 11 0x30b4b36464b3b463b31063b4b45363b0b430b120b310))).map Grid.toRows)
private def box27034_13_gram443_run0 : Option (Grid 12) := box27034_13_gram443_run0Rows.map Grid.ofRows
private theorem box27034_13_gram443_run0_eq : (box27034_13_gram437_right.bind (run row27034Orientation.signs 11 0x30b4b36464b3b463b31063b4b45363b0b430b120b310)) = box27034_13_gram443_run0 := by decide +kernel

private theorem box27034_13_gram443_run : box27034_13_gram437_right.bind (run row27034Orientation.signs 11 0x30b4b36464b3b463b31063b4b45363b0b430b120b310) = box27034_13_gram443_run0 :=
  box27034_13_gram443_run0_eq

def box27034_13_gram443 : Tree 12 := .close 11 0x30b4b36464b3b463b31063b4b45363b0b430b120b310
private theorem box27034_13_gram443_checked : box27034_13_gram443.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram437_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram443_run (by decide +kernel)

def box27034_13_gram437 : Tree 12 := .split 0 0x0 0 11 (162390233900833) box27034_13_gram438 box27034_13_gram443
private theorem box27034_13_gram437_checked : box27034_13_gram437.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram385_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram437_run box27034_13_gram437_left_eq box27034_13_gram437_right_eq box27034_13_gram438_checked box27034_13_gram443_checked

def box27034_13_gram385 : Tree 12 := .split 1 0x6320 4 6 (-118321138968951) box27034_13_gram386 box27034_13_gram437
theorem box27034_13_gram385_checked : box27034_13_gram385.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram384_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram385_run box27034_13_gram385_left_eq box27034_13_gram385_right_eq box27034_13_gram386_checked box27034_13_gram437_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
