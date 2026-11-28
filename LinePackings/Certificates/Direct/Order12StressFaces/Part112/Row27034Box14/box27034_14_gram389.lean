module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box14.Bounds

/-! # Gram checks for row 27034 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27034_14_gram389_run : box27034_14_gram388_left.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram388_left :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram388_left

private def box27034_14_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram388_left 0 0 4 6 (-119053892000608) false).map Grid.toRows)
private def box27034_14_gram389_left : Option (Grid 12) := box27034_14_gram389_leftRows.map Grid.ofRows
private theorem box27034_14_gram389_left_eq : splitChild? row27034Orientation.signs box27034_14_gram388_left 0 0 4 6 (-119053892000608) false = box27034_14_gram389_left := by decide +kernel

private def box27034_14_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram388_left 0 0 4 6 (-119053892000608) true).map Grid.toRows)
private def box27034_14_gram389_right : Option (Grid 12) := box27034_14_gram389_rightRows.map Grid.ofRows
private theorem box27034_14_gram389_right_eq : splitChild? row27034Orientation.signs box27034_14_gram388_left 0 0 4 6 (-119053892000608) true = box27034_14_gram389_right := by decide +kernel

private theorem box27034_14_gram390_run : box27034_14_gram389_left.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram389_left :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram389_left

private def box27034_14_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram389_left 0 0 0 11 (162868793736396) false).map Grid.toRows)
private def box27034_14_gram390_left : Option (Grid 12) := box27034_14_gram390_leftRows.map Grid.ofRows
private theorem box27034_14_gram390_left_eq : splitChild? row27034Orientation.signs box27034_14_gram389_left 0 0 0 11 (162868793736396) false = box27034_14_gram390_left := by decide +kernel

private def box27034_14_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram389_left 0 0 0 11 (162868793736396) true).map Grid.toRows)
private def box27034_14_gram390_right : Option (Grid 12) := box27034_14_gram390_rightRows.map Grid.ofRows
private theorem box27034_14_gram390_right_eq : splitChild? row27034Orientation.signs box27034_14_gram389_left 0 0 0 11 (162868793736396) true = box27034_14_gram390_right := by decide +kernel

private theorem box27034_14_gram391_run : box27034_14_gram390_left.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram390_left :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram390_left

private def box27034_14_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram390_left 0 0 0 6 (73916127129659) false).map Grid.toRows)
private def box27034_14_gram391_left : Option (Grid 12) := box27034_14_gram391_leftRows.map Grid.ofRows
private theorem box27034_14_gram391_left_eq : splitChild? row27034Orientation.signs box27034_14_gram390_left 0 0 0 6 (73916127129659) false = box27034_14_gram391_left := by decide +kernel

private def box27034_14_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram390_left 0 0 0 6 (73916127129659) true).map Grid.toRows)
private def box27034_14_gram391_right : Option (Grid 12) := box27034_14_gram391_rightRows.map Grid.ofRows
private theorem box27034_14_gram391_right_eq : splitChild? row27034Orientation.signs box27034_14_gram390_left 0 0 0 6 (73916127129659) true = box27034_14_gram391_right := by decide +kernel

private theorem box27034_14_gram392_run : box27034_14_gram391_left.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram391_left :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram391_left

private def box27034_14_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram391_left 0 0 4 6 (-164191656871557) false).map Grid.toRows)
private def box27034_14_gram392_left : Option (Grid 12) := box27034_14_gram392_leftRows.map Grid.ofRows
private theorem box27034_14_gram392_left_eq : splitChild? row27034Orientation.signs box27034_14_gram391_left 0 0 4 6 (-164191656871557) false = box27034_14_gram392_left := by decide +kernel

private def box27034_14_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram391_left 0 0 4 6 (-164191656871557) true).map Grid.toRows)
private def box27034_14_gram392_right : Option (Grid 12) := box27034_14_gram392_rightRows.map Grid.ofRows
private theorem box27034_14_gram392_right_eq : splitChild? row27034Orientation.signs box27034_14_gram391_left 0 0 4 6 (-164191656871557) true = box27034_14_gram392_right := by decide +kernel

private def box27034_14_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram392_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_14_gram393_run0 : Option (Grid 12) := box27034_14_gram393_run0Rows.map Grid.ofRows
private theorem box27034_14_gram393_run0_eq : (box27034_14_gram392_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_14_gram393_run0 := by decide +kernel

private theorem box27034_14_gram393_run : box27034_14_gram392_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_14_gram393_run0 :=
  box27034_14_gram393_run0_eq

private def box27034_14_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram393_run0 0 0 0 11 (139638479733341) false).map Grid.toRows)
private def box27034_14_gram393_left : Option (Grid 12) := box27034_14_gram393_leftRows.map Grid.ofRows
private theorem box27034_14_gram393_left_eq : splitChild? row27034Orientation.signs box27034_14_gram393_run0 0 0 0 11 (139638479733341) false = box27034_14_gram393_left := by decide +kernel

private def box27034_14_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram393_run0 0 0 0 11 (139638479733341) true).map Grid.toRows)
private def box27034_14_gram393_right : Option (Grid 12) := box27034_14_gram393_rightRows.map Grid.ofRows
private theorem box27034_14_gram393_right_eq : splitChild? row27034Orientation.signs box27034_14_gram393_run0 0 0 0 11 (139638479733341) true = box27034_14_gram393_right := by decide +kernel

private def box27034_14_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram393_left.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_14_gram394_run0 : Option (Grid 12) := box27034_14_gram394_run0Rows.map Grid.ofRows
private theorem box27034_14_gram394_run0_eq : (box27034_14_gram393_left.bind (run row27034Orientation.signs 1 0xb310)) = box27034_14_gram394_run0 := by decide +kernel

private theorem box27034_14_gram394_run : box27034_14_gram393_left.bind (run row27034Orientation.signs 1 0xb310) = box27034_14_gram394_run0 :=
  box27034_14_gram394_run0_eq

private def box27034_14_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram394_run0 0 0 0 6 (51347244694184) false).map Grid.toRows)
private def box27034_14_gram394_left : Option (Grid 12) := box27034_14_gram394_leftRows.map Grid.ofRows
private theorem box27034_14_gram394_left_eq : splitChild? row27034Orientation.signs box27034_14_gram394_run0 0 0 0 6 (51347244694184) false = box27034_14_gram394_left := by decide +kernel

private def box27034_14_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram394_run0 0 0 0 6 (51347244694184) true).map Grid.toRows)
private def box27034_14_gram394_right : Option (Grid 12) := box27034_14_gram394_rightRows.map Grid.ofRows
private theorem box27034_14_gram394_right_eq : splitChild? row27034Orientation.signs box27034_14_gram394_run0 0 0 0 6 (51347244694184) true = box27034_14_gram394_right := by decide +kernel

private theorem box27034_14_gram395_run : box27034_14_gram394_left.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram394_left :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram394_left

private def box27034_14_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram394_left 0 0 4 6 (-186760539307032) false).map Grid.toRows)
private def box27034_14_gram395_left : Option (Grid 12) := box27034_14_gram395_leftRows.map Grid.ofRows
private theorem box27034_14_gram395_left_eq : splitChild? row27034Orientation.signs box27034_14_gram394_left 0 0 4 6 (-186760539307032) false = box27034_14_gram395_left := by decide +kernel

private def box27034_14_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram394_left 0 0 4 6 (-186760539307032) true).map Grid.toRows)
private def box27034_14_gram395_right : Option (Grid 12) := box27034_14_gram395_rightRows.map Grid.ofRows
private theorem box27034_14_gram395_right_eq : splitChild? row27034Orientation.signs box27034_14_gram394_left 0 0 4 6 (-186760539307032) true = box27034_14_gram395_right := by decide +kernel

private def box27034_14_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram395_left.bind (run row27034Orientation.signs 5 0xb463b4606340b4966394))).map Grid.toRows)
private def box27034_14_gram396_run0 : Option (Grid 12) := box27034_14_gram396_run0Rows.map Grid.ofRows
private theorem box27034_14_gram396_run0_eq : (box27034_14_gram395_left.bind (run row27034Orientation.signs 5 0xb463b4606340b4966394)) = box27034_14_gram396_run0 := by decide +kernel

private theorem box27034_14_gram396_run : box27034_14_gram395_left.bind (run row27034Orientation.signs 5 0xb463b4606340b4966394) = box27034_14_gram396_run0 :=
  box27034_14_gram396_run0_eq

def box27034_14_gram396 : Tree 12 := .close 5 0xb463b4606340b4966394
private theorem box27034_14_gram396_checked : box27034_14_gram396.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram395_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram396_run (by decide +kernel)

private def box27034_14_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram395_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_14_gram397_run0 : Option (Grid 12) := box27034_14_gram397_run0Rows.map Grid.ofRows
private theorem box27034_14_gram397_run0_eq : (box27034_14_gram395_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_14_gram397_run0 := by decide +kernel

private theorem box27034_14_gram397_run : box27034_14_gram395_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_14_gram397_run0 :=
  box27034_14_gram397_run0_eq

def box27034_14_gram397 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_14_gram397_checked : box27034_14_gram397.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram395_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram397_run (by decide +kernel)

def box27034_14_gram395 : Tree 12 := .split 0 0x0 4 6 (-186760539307032) box27034_14_gram396 box27034_14_gram397
private theorem box27034_14_gram395_checked : box27034_14_gram395.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram394_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram395_run box27034_14_gram395_left_eq box27034_14_gram395_right_eq box27034_14_gram396_checked box27034_14_gram397_checked

private theorem box27034_14_gram398_run : box27034_14_gram394_right.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram394_right :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram394_right

private def box27034_14_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram394_right 0 0 4 6 (-186760539307032) false).map Grid.toRows)
private def box27034_14_gram398_left : Option (Grid 12) := box27034_14_gram398_leftRows.map Grid.ofRows
private theorem box27034_14_gram398_left_eq : splitChild? row27034Orientation.signs box27034_14_gram394_right 0 0 4 6 (-186760539307032) false = box27034_14_gram398_left := by decide +kernel

private def box27034_14_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram394_right 0 0 4 6 (-186760539307032) true).map Grid.toRows)
private def box27034_14_gram398_right : Option (Grid 12) := box27034_14_gram398_rightRows.map Grid.ofRows
private theorem box27034_14_gram398_right_eq : splitChild? row27034Orientation.signs box27034_14_gram394_right 0 0 4 6 (-186760539307032) true = box27034_14_gram398_right := by decide +kernel

private def box27034_14_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram398_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394))).map Grid.toRows)
private def box27034_14_gram399_run0 : Option (Grid 12) := box27034_14_gram399_run0Rows.map Grid.ofRows
private theorem box27034_14_gram399_run0_eq : (box27034_14_gram398_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394)) = box27034_14_gram399_run0 := by decide +kernel

private theorem box27034_14_gram399_run : box27034_14_gram398_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394) = box27034_14_gram399_run0 :=
  box27034_14_gram399_run0_eq

def box27034_14_gram399 : Tree 12 := .close 4 0xb364b460b4966394
private theorem box27034_14_gram399_checked : box27034_14_gram399.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram398_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram399_run (by decide +kernel)

private def box27034_14_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram398_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_14_gram400_run0 : Option (Grid 12) := box27034_14_gram400_run0Rows.map Grid.ofRows
private theorem box27034_14_gram400_run0_eq : (box27034_14_gram398_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_14_gram400_run0 := by decide +kernel

private theorem box27034_14_gram400_run : box27034_14_gram398_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_14_gram400_run0 :=
  box27034_14_gram400_run0_eq

def box27034_14_gram400 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_14_gram400_checked : box27034_14_gram400.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram398_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram400_run (by decide +kernel)

def box27034_14_gram398 : Tree 12 := .split 0 0x0 4 6 (-186760539307032) box27034_14_gram399 box27034_14_gram400
private theorem box27034_14_gram398_checked : box27034_14_gram398.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram394_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram398_run box27034_14_gram398_left_eq box27034_14_gram398_right_eq box27034_14_gram399_checked box27034_14_gram400_checked

def box27034_14_gram394 : Tree 12 := .split 1 0xb310 0 6 (51347244694184) box27034_14_gram395 box27034_14_gram398
private theorem box27034_14_gram394_checked : box27034_14_gram394.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram393_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram394_run box27034_14_gram394_left_eq box27034_14_gram394_right_eq box27034_14_gram395_checked box27034_14_gram398_checked

private def box27034_14_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram393_right.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_14_gram401_run0 : Option (Grid 12) := box27034_14_gram401_run0Rows.map Grid.ofRows
private theorem box27034_14_gram401_run0_eq : (box27034_14_gram393_right.bind (run row27034Orientation.signs 1 0xb310)) = box27034_14_gram401_run0 := by decide +kernel

private theorem box27034_14_gram401_run : box27034_14_gram393_right.bind (run row27034Orientation.signs 1 0xb310) = box27034_14_gram401_run0 :=
  box27034_14_gram401_run0_eq

private def box27034_14_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram401_run0 0 0 0 6 (51347244694184) false).map Grid.toRows)
private def box27034_14_gram401_left : Option (Grid 12) := box27034_14_gram401_leftRows.map Grid.ofRows
private theorem box27034_14_gram401_left_eq : splitChild? row27034Orientation.signs box27034_14_gram401_run0 0 0 0 6 (51347244694184) false = box27034_14_gram401_left := by decide +kernel

private def box27034_14_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram401_run0 0 0 0 6 (51347244694184) true).map Grid.toRows)
private def box27034_14_gram401_right : Option (Grid 12) := box27034_14_gram401_rightRows.map Grid.ofRows
private theorem box27034_14_gram401_right_eq : splitChild? row27034Orientation.signs box27034_14_gram401_run0 0 0 0 6 (51347244694184) true = box27034_14_gram401_right := by decide +kernel

private theorem box27034_14_gram402_run : box27034_14_gram401_left.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram401_left :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram401_left

private def box27034_14_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram401_left 0 0 4 6 (-186760539307032) false).map Grid.toRows)
private def box27034_14_gram402_left : Option (Grid 12) := box27034_14_gram402_leftRows.map Grid.ofRows
private theorem box27034_14_gram402_left_eq : splitChild? row27034Orientation.signs box27034_14_gram401_left 0 0 4 6 (-186760539307032) false = box27034_14_gram402_left := by decide +kernel

private def box27034_14_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram401_left 0 0 4 6 (-186760539307032) true).map Grid.toRows)
private def box27034_14_gram402_right : Option (Grid 12) := box27034_14_gram402_rightRows.map Grid.ofRows
private theorem box27034_14_gram402_right_eq : splitChild? row27034Orientation.signs box27034_14_gram401_left 0 0 4 6 (-186760539307032) true = box27034_14_gram402_right := by decide +kernel

private def box27034_14_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram402_left.bind (run row27034Orientation.signs 4 0xb3646340b4966394))).map Grid.toRows)
private def box27034_14_gram403_run0 : Option (Grid 12) := box27034_14_gram403_run0Rows.map Grid.ofRows
private theorem box27034_14_gram403_run0_eq : (box27034_14_gram402_left.bind (run row27034Orientation.signs 4 0xb3646340b4966394)) = box27034_14_gram403_run0 := by decide +kernel

private theorem box27034_14_gram403_run : box27034_14_gram402_left.bind (run row27034Orientation.signs 4 0xb3646340b4966394) = box27034_14_gram403_run0 :=
  box27034_14_gram403_run0_eq

def box27034_14_gram403 : Tree 12 := .close 4 0xb3646340b4966394
private theorem box27034_14_gram403_checked : box27034_14_gram403.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram402_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram403_run (by decide +kernel)

private def box27034_14_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram402_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_14_gram404_run0 : Option (Grid 12) := box27034_14_gram404_run0Rows.map Grid.ofRows
private theorem box27034_14_gram404_run0_eq : (box27034_14_gram402_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_14_gram404_run0 := by decide +kernel

private theorem box27034_14_gram404_run : box27034_14_gram402_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_14_gram404_run0 :=
  box27034_14_gram404_run0_eq

def box27034_14_gram404 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_14_gram404_checked : box27034_14_gram404.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram402_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram404_run (by decide +kernel)

def box27034_14_gram402 : Tree 12 := .split 0 0x0 4 6 (-186760539307032) box27034_14_gram403 box27034_14_gram404
private theorem box27034_14_gram402_checked : box27034_14_gram402.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram401_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram402_run box27034_14_gram402_left_eq box27034_14_gram402_right_eq box27034_14_gram403_checked box27034_14_gram404_checked

private theorem box27034_14_gram405_run : box27034_14_gram401_right.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram401_right :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram401_right

private def box27034_14_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram401_right 0 0 4 6 (-186760539307032) false).map Grid.toRows)
private def box27034_14_gram405_left : Option (Grid 12) := box27034_14_gram405_leftRows.map Grid.ofRows
private theorem box27034_14_gram405_left_eq : splitChild? row27034Orientation.signs box27034_14_gram401_right 0 0 4 6 (-186760539307032) false = box27034_14_gram405_left := by decide +kernel

private def box27034_14_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram401_right 0 0 4 6 (-186760539307032) true).map Grid.toRows)
private def box27034_14_gram405_right : Option (Grid 12) := box27034_14_gram405_rightRows.map Grid.ofRows
private theorem box27034_14_gram405_right_eq : splitChild? row27034Orientation.signs box27034_14_gram401_right 0 0 4 6 (-186760539307032) true = box27034_14_gram405_right := by decide +kernel

private def box27034_14_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram405_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394))).map Grid.toRows)
private def box27034_14_gram406_run0 : Option (Grid 12) := box27034_14_gram406_run0Rows.map Grid.ofRows
private theorem box27034_14_gram406_run0_eq : (box27034_14_gram405_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394)) = box27034_14_gram406_run0 := by decide +kernel

private theorem box27034_14_gram406_run : box27034_14_gram405_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394) = box27034_14_gram406_run0 :=
  box27034_14_gram406_run0_eq

def box27034_14_gram406 : Tree 12 := .close 4 0xb364b460b4966394
private theorem box27034_14_gram406_checked : box27034_14_gram406.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram405_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram406_run (by decide +kernel)

private def box27034_14_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram405_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_14_gram407_run0 : Option (Grid 12) := box27034_14_gram407_run0Rows.map Grid.ofRows
private theorem box27034_14_gram407_run0_eq : (box27034_14_gram405_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_14_gram407_run0 := by decide +kernel

private theorem box27034_14_gram407_run : box27034_14_gram405_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_14_gram407_run0 :=
  box27034_14_gram407_run0_eq

def box27034_14_gram407 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_14_gram407_checked : box27034_14_gram407.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram405_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram407_run (by decide +kernel)

def box27034_14_gram405 : Tree 12 := .split 0 0x0 4 6 (-186760539307032) box27034_14_gram406 box27034_14_gram407
private theorem box27034_14_gram405_checked : box27034_14_gram405.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram401_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram405_run box27034_14_gram405_left_eq box27034_14_gram405_right_eq box27034_14_gram406_checked box27034_14_gram407_checked

def box27034_14_gram401 : Tree 12 := .split 1 0xb310 0 6 (51347244694184) box27034_14_gram402 box27034_14_gram405
private theorem box27034_14_gram401_checked : box27034_14_gram401.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram393_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram401_run box27034_14_gram401_left_eq box27034_14_gram401_right_eq box27034_14_gram402_checked box27034_14_gram405_checked

def box27034_14_gram393 : Tree 12 := .split 2 0xb4966394 0 11 (139638479733341) box27034_14_gram394 box27034_14_gram401
private theorem box27034_14_gram393_checked : box27034_14_gram393.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram392_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram393_run box27034_14_gram393_left_eq box27034_14_gram393_right_eq box27034_14_gram394_checked box27034_14_gram401_checked

private def box27034_14_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram392_right.bind (run row27034Orientation.signs 2 0x42606340))).map Grid.toRows)
private def box27034_14_gram408_run0 : Option (Grid 12) := box27034_14_gram408_run0Rows.map Grid.ofRows
private theorem box27034_14_gram408_run0_eq : (box27034_14_gram392_right.bind (run row27034Orientation.signs 2 0x42606340)) = box27034_14_gram408_run0 := by decide +kernel

private theorem box27034_14_gram408_run : box27034_14_gram392_right.bind (run row27034Orientation.signs 2 0x42606340) = box27034_14_gram408_run0 :=
  box27034_14_gram408_run0_eq

private def box27034_14_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram408_run0 0 0 0 11 (139638479733341) false).map Grid.toRows)
private def box27034_14_gram408_left : Option (Grid 12) := box27034_14_gram408_leftRows.map Grid.ofRows
private theorem box27034_14_gram408_left_eq : splitChild? row27034Orientation.signs box27034_14_gram408_run0 0 0 0 11 (139638479733341) false = box27034_14_gram408_left := by decide +kernel

private def box27034_14_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram408_run0 0 0 0 11 (139638479733341) true).map Grid.toRows)
private def box27034_14_gram408_right : Option (Grid 12) := box27034_14_gram408_rightRows.map Grid.ofRows
private theorem box27034_14_gram408_right_eq : splitChild? row27034Orientation.signs box27034_14_gram408_run0 0 0 0 11 (139638479733341) true = box27034_14_gram408_right := by decide +kernel

private def box27034_14_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram408_left.bind (run row27034Orientation.signs 15 0x6043635163406140613063b461b0b460b140b42042b6b260b430b410b310))).map Grid.toRows)
private def box27034_14_gram409_run0 : Option (Grid 12) := box27034_14_gram409_run0Rows.map Grid.ofRows
private theorem box27034_14_gram409_run0_eq : (box27034_14_gram408_left.bind (run row27034Orientation.signs 15 0x6043635163406140613063b461b0b460b140b42042b6b260b430b410b310)) = box27034_14_gram409_run0 := by decide +kernel

private theorem box27034_14_gram409_run : box27034_14_gram408_left.bind (run row27034Orientation.signs 15 0x6043635163406140613063b461b0b460b140b42042b6b260b430b410b310) = box27034_14_gram409_run0 :=
  box27034_14_gram409_run0_eq

def box27034_14_gram409 : Tree 12 := .close 15 0x6043635163406140613063b461b0b460b140b42042b6b260b430b410b310
private theorem box27034_14_gram409_checked : box27034_14_gram409.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram408_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram409_run (by decide +kernel)

private def box27034_14_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram408_right.bind (run row27034Orientation.signs 13 0x6341614061306310614361b0b14063b463b0b460b430b410b310))).map Grid.toRows)
private def box27034_14_gram410_run0 : Option (Grid 12) := box27034_14_gram410_run0Rows.map Grid.ofRows
private theorem box27034_14_gram410_run0_eq : (box27034_14_gram408_right.bind (run row27034Orientation.signs 13 0x6341614061306310614361b0b14063b463b0b460b430b410b310)) = box27034_14_gram410_run0 := by decide +kernel

private theorem box27034_14_gram410_run : box27034_14_gram408_right.bind (run row27034Orientation.signs 13 0x6341614061306310614361b0b14063b463b0b460b430b410b310) = box27034_14_gram410_run0 :=
  box27034_14_gram410_run0_eq

def box27034_14_gram410 : Tree 12 := .close 13 0x6341614061306310614361b0b14063b463b0b460b430b410b310
private theorem box27034_14_gram410_checked : box27034_14_gram410.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram408_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram410_run (by decide +kernel)

def box27034_14_gram408 : Tree 12 := .split 2 0x42606340 0 11 (139638479733341) box27034_14_gram409 box27034_14_gram410
private theorem box27034_14_gram408_checked : box27034_14_gram408.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram392_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram408_run box27034_14_gram408_left_eq box27034_14_gram408_right_eq box27034_14_gram409_checked box27034_14_gram410_checked

def box27034_14_gram392 : Tree 12 := .split 0 0x0 4 6 (-164191656871557) box27034_14_gram393 box27034_14_gram408
private theorem box27034_14_gram392_checked : box27034_14_gram392.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram391_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram392_run box27034_14_gram392_left_eq box27034_14_gram392_right_eq box27034_14_gram393_checked box27034_14_gram408_checked

private def box27034_14_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram391_right.bind (run row27034Orientation.signs 1 0x4260))).map Grid.toRows)
private def box27034_14_gram411_run0 : Option (Grid 12) := box27034_14_gram411_run0Rows.map Grid.ofRows
private theorem box27034_14_gram411_run0_eq : (box27034_14_gram391_right.bind (run row27034Orientation.signs 1 0x4260)) = box27034_14_gram411_run0 := by decide +kernel

private theorem box27034_14_gram411_run : box27034_14_gram391_right.bind (run row27034Orientation.signs 1 0x4260) = box27034_14_gram411_run0 :=
  box27034_14_gram411_run0_eq

private def box27034_14_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram411_run0 0 0 4 6 (-164191656871557) false).map Grid.toRows)
private def box27034_14_gram411_left : Option (Grid 12) := box27034_14_gram411_leftRows.map Grid.ofRows
private theorem box27034_14_gram411_left_eq : splitChild? row27034Orientation.signs box27034_14_gram411_run0 0 0 4 6 (-164191656871557) false = box27034_14_gram411_left := by decide +kernel

private def box27034_14_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram411_run0 0 0 4 6 (-164191656871557) true).map Grid.toRows)
private def box27034_14_gram411_right : Option (Grid 12) := box27034_14_gram411_rightRows.map Grid.ofRows
private theorem box27034_14_gram411_right_eq : splitChild? row27034Orientation.signs box27034_14_gram411_run0 0 0 4 6 (-164191656871557) true = box27034_14_gram411_right := by decide +kernel

private def box27034_14_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram411_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_14_gram412_run0 : Option (Grid 12) := box27034_14_gram412_run0Rows.map Grid.ofRows
private theorem box27034_14_gram412_run0_eq : (box27034_14_gram411_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_14_gram412_run0 := by decide +kernel

private theorem box27034_14_gram412_run : box27034_14_gram411_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_14_gram412_run0 :=
  box27034_14_gram412_run0_eq

private def box27034_14_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram412_run0 0 0 0 11 (139638479733341) false).map Grid.toRows)
private def box27034_14_gram412_left : Option (Grid 12) := box27034_14_gram412_leftRows.map Grid.ofRows
private theorem box27034_14_gram412_left_eq : splitChild? row27034Orientation.signs box27034_14_gram412_run0 0 0 0 11 (139638479733341) false = box27034_14_gram412_left := by decide +kernel

private def box27034_14_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram412_run0 0 0 0 11 (139638479733341) true).map Grid.toRows)
private def box27034_14_gram412_right : Option (Grid 12) := box27034_14_gram412_rightRows.map Grid.ofRows
private theorem box27034_14_gram412_right_eq : splitChild? row27034Orientation.signs box27034_14_gram412_run0 0 0 0 11 (139638479733341) true = box27034_14_gram412_right := by decide +kernel

private def box27034_14_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram412_left.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_14_gram413_run0 : Option (Grid 12) := box27034_14_gram413_run0Rows.map Grid.ofRows
private theorem box27034_14_gram413_run0_eq : (box27034_14_gram412_left.bind (run row27034Orientation.signs 1 0xb310)) = box27034_14_gram413_run0 := by decide +kernel

private theorem box27034_14_gram413_run : box27034_14_gram412_left.bind (run row27034Orientation.signs 1 0xb310) = box27034_14_gram413_run0 :=
  box27034_14_gram413_run0_eq

private def box27034_14_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram413_run0 0 0 0 6 (96485009565133) false).map Grid.toRows)
private def box27034_14_gram413_left : Option (Grid 12) := box27034_14_gram413_leftRows.map Grid.ofRows
private theorem box27034_14_gram413_left_eq : splitChild? row27034Orientation.signs box27034_14_gram413_run0 0 0 0 6 (96485009565133) false = box27034_14_gram413_left := by decide +kernel

private def box27034_14_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram413_run0 0 0 0 6 (96485009565133) true).map Grid.toRows)
private def box27034_14_gram413_right : Option (Grid 12) := box27034_14_gram413_rightRows.map Grid.ofRows
private theorem box27034_14_gram413_right_eq : splitChild? row27034Orientation.signs box27034_14_gram413_run0 0 0 0 6 (96485009565133) true = box27034_14_gram413_right := by decide +kernel

private def box27034_14_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram413_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_14_gram414_run0 : Option (Grid 12) := box27034_14_gram414_run0Rows.map Grid.ofRows
private theorem box27034_14_gram414_run0_eq : (box27034_14_gram413_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_14_gram414_run0 := by decide +kernel

private theorem box27034_14_gram414_run : box27034_14_gram413_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_14_gram414_run0 :=
  box27034_14_gram414_run0_eq

private def box27034_14_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram414_run0 0 0 4 6 (-186760539307032) false).map Grid.toRows)
private def box27034_14_gram414_left : Option (Grid 12) := box27034_14_gram414_leftRows.map Grid.ofRows
private theorem box27034_14_gram414_left_eq : splitChild? row27034Orientation.signs box27034_14_gram414_run0 0 0 4 6 (-186760539307032) false = box27034_14_gram414_left := by decide +kernel

private def box27034_14_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram414_run0 0 0 4 6 (-186760539307032) true).map Grid.toRows)
private def box27034_14_gram414_right : Option (Grid 12) := box27034_14_gram414_rightRows.map Grid.ofRows
private theorem box27034_14_gram414_right_eq : splitChild? row27034Orientation.signs box27034_14_gram414_run0 0 0 4 6 (-186760539307032) true = box27034_14_gram414_right := by decide +kernel

private def box27034_14_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram414_left.bind (run row27034Orientation.signs 18 0x90649062923190319130321090b6b9639143904321b0b396b96493646340b140b4966394))).map Grid.toRows)
private def box27034_14_gram415_run0 : Option (Grid 12) := box27034_14_gram415_run0Rows.map Grid.ofRows
private theorem box27034_14_gram415_run0_eq : (box27034_14_gram414_left.bind (run row27034Orientation.signs 18 0x90649062923190319130321090b6b9639143904321b0b396b96493646340b140b4966394)) = box27034_14_gram415_run0 := by decide +kernel

private theorem box27034_14_gram415_run : box27034_14_gram414_left.bind (run row27034Orientation.signs 18 0x90649062923190319130321090b6b9639143904321b0b396b96493646340b140b4966394) = box27034_14_gram415_run0 :=
  box27034_14_gram415_run0_eq

def box27034_14_gram415 : Tree 12 := .close 18 0x90649062923190319130321090b6b9639143904321b0b396b96493646340b140b4966394
private theorem box27034_14_gram415_checked : box27034_14_gram415.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram414_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram415_run (by decide +kernel)

private def box27034_14_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram414_right.bind (run row27034Orientation.signs 4 0xb460b064b4636340))).map Grid.toRows)
private def box27034_14_gram416_run0 : Option (Grid 12) := box27034_14_gram416_run0Rows.map Grid.ofRows
private theorem box27034_14_gram416_run0_eq : (box27034_14_gram414_right.bind (run row27034Orientation.signs 4 0xb460b064b4636340)) = box27034_14_gram416_run0 := by decide +kernel

private theorem box27034_14_gram416_run : box27034_14_gram414_right.bind (run row27034Orientation.signs 4 0xb460b064b4636340) = box27034_14_gram416_run0 :=
  box27034_14_gram416_run0_eq

def box27034_14_gram416 : Tree 12 := .close 4 0xb460b064b4636340
private theorem box27034_14_gram416_checked : box27034_14_gram416.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram414_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram416_run (by decide +kernel)

def box27034_14_gram414 : Tree 12 := .split 1 0xb260 4 6 (-186760539307032) box27034_14_gram415 box27034_14_gram416
private theorem box27034_14_gram414_checked : box27034_14_gram414.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram413_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram414_run box27034_14_gram414_left_eq box27034_14_gram414_right_eq box27034_14_gram415_checked box27034_14_gram416_checked

private def box27034_14_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram413_right.bind (run row27034Orientation.signs 4 0xb1209364b2606340))).map Grid.toRows)
private def box27034_14_gram417_run0 : Option (Grid 12) := box27034_14_gram417_run0Rows.map Grid.ofRows
private theorem box27034_14_gram417_run0_eq : (box27034_14_gram413_right.bind (run row27034Orientation.signs 4 0xb1209364b2606340)) = box27034_14_gram417_run0 := by decide +kernel

private theorem box27034_14_gram417_run : box27034_14_gram413_right.bind (run row27034Orientation.signs 4 0xb1209364b2606340) = box27034_14_gram417_run0 :=
  box27034_14_gram417_run0_eq

private def box27034_14_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram417_run0 0 0 4 6 (-186760539307032) false).map Grid.toRows)
private def box27034_14_gram417_left : Option (Grid 12) := box27034_14_gram417_leftRows.map Grid.ofRows
private theorem box27034_14_gram417_left_eq : splitChild? row27034Orientation.signs box27034_14_gram417_run0 0 0 4 6 (-186760539307032) false = box27034_14_gram417_left := by decide +kernel

private def box27034_14_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram417_run0 0 0 4 6 (-186760539307032) true).map Grid.toRows)
private def box27034_14_gram417_right : Option (Grid 12) := box27034_14_gram417_rightRows.map Grid.ofRows
private theorem box27034_14_gram417_right_eq : splitChild? row27034Orientation.signs box27034_14_gram417_run0 0 0 4 6 (-186760539307032) true = box27034_14_gram417_right := by decide +kernel

private def box27034_14_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram417_left.bind (run row27034Orientation.signs 23 0x324032104296926432419231423191b0214090b6429692b3b9639063914342313210936421b0b140b49663946340))).map Grid.toRows)
private def box27034_14_gram418_run0 : Option (Grid 12) := box27034_14_gram418_run0Rows.map Grid.ofRows
private theorem box27034_14_gram418_run0_eq : (box27034_14_gram417_left.bind (run row27034Orientation.signs 23 0x324032104296926432419231423191b0214090b6429692b3b9639063914342313210936421b0b140b49663946340)) = box27034_14_gram418_run0 := by decide +kernel

private theorem box27034_14_gram418_run : box27034_14_gram417_left.bind (run row27034Orientation.signs 23 0x324032104296926432419231423191b0214090b6429692b3b9639063914342313210936421b0b140b49663946340) = box27034_14_gram418_run0 :=
  box27034_14_gram418_run0_eq

def box27034_14_gram418 : Tree 12 := .close 23 0x324032104296926432419231423191b0214090b6429692b3b9639063914342313210936421b0b140b49663946340
private theorem box27034_14_gram418_checked : box27034_14_gram418.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram417_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram418_run (by decide +kernel)

private def box27034_14_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram417_right.bind (run row27034Orientation.signs 10 0xb094b964b0649063b46090b69364b963b4636340))).map Grid.toRows)
private def box27034_14_gram419_run0 : Option (Grid 12) := box27034_14_gram419_run0Rows.map Grid.ofRows
private theorem box27034_14_gram419_run0_eq : (box27034_14_gram417_right.bind (run row27034Orientation.signs 10 0xb094b964b0649063b46090b69364b963b4636340)) = box27034_14_gram419_run0 := by decide +kernel

private theorem box27034_14_gram419_run : box27034_14_gram417_right.bind (run row27034Orientation.signs 10 0xb094b964b0649063b46090b69364b963b4636340) = box27034_14_gram419_run0 :=
  box27034_14_gram419_run0_eq

def box27034_14_gram419 : Tree 12 := .close 10 0xb094b964b0649063b46090b69364b963b4636340
private theorem box27034_14_gram419_checked : box27034_14_gram419.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram417_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram419_run (by decide +kernel)

def box27034_14_gram417 : Tree 12 := .split 4 0xb1209364b2606340 4 6 (-186760539307032) box27034_14_gram418 box27034_14_gram419
private theorem box27034_14_gram417_checked : box27034_14_gram417.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram413_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram417_run box27034_14_gram417_left_eq box27034_14_gram417_right_eq box27034_14_gram418_checked box27034_14_gram419_checked

def box27034_14_gram413 : Tree 12 := .split 1 0xb310 0 6 (96485009565133) box27034_14_gram414 box27034_14_gram417
private theorem box27034_14_gram413_checked : box27034_14_gram413.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram412_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram413_run box27034_14_gram413_left_eq box27034_14_gram413_right_eq box27034_14_gram414_checked box27034_14_gram417_checked

private def box27034_14_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram412_right.bind (run row27034Orientation.signs 2 0xb130b310))).map Grid.toRows)
private def box27034_14_gram420_run0 : Option (Grid 12) := box27034_14_gram420_run0Rows.map Grid.ofRows
private theorem box27034_14_gram420_run0_eq : (box27034_14_gram412_right.bind (run row27034Orientation.signs 2 0xb130b310)) = box27034_14_gram420_run0 := by decide +kernel

private theorem box27034_14_gram420_run : box27034_14_gram412_right.bind (run row27034Orientation.signs 2 0xb130b310) = box27034_14_gram420_run0 :=
  box27034_14_gram420_run0_eq

private def box27034_14_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram420_run0 0 0 0 6 (96485009565133) false).map Grid.toRows)
private def box27034_14_gram420_left : Option (Grid 12) := box27034_14_gram420_leftRows.map Grid.ofRows
private theorem box27034_14_gram420_left_eq : splitChild? row27034Orientation.signs box27034_14_gram420_run0 0 0 0 6 (96485009565133) false = box27034_14_gram420_left := by decide +kernel

private def box27034_14_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram420_run0 0 0 0 6 (96485009565133) true).map Grid.toRows)
private def box27034_14_gram420_right : Option (Grid 12) := box27034_14_gram420_rightRows.map Grid.ofRows
private theorem box27034_14_gram420_right_eq : splitChild? row27034Orientation.signs box27034_14_gram420_run0 0 0 0 6 (96485009565133) true = box27034_14_gram420_right := by decide +kernel

private theorem box27034_14_gram421_run : box27034_14_gram420_left.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram420_left :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram420_left

private def box27034_14_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram420_left 0 0 4 6 (-186760539307032) false).map Grid.toRows)
private def box27034_14_gram421_left : Option (Grid 12) := box27034_14_gram421_leftRows.map Grid.ofRows
private theorem box27034_14_gram421_left_eq : splitChild? row27034Orientation.signs box27034_14_gram420_left 0 0 4 6 (-186760539307032) false = box27034_14_gram421_left := by decide +kernel

private def box27034_14_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram420_left 0 0 4 6 (-186760539307032) true).map Grid.toRows)
private def box27034_14_gram421_right : Option (Grid 12) := box27034_14_gram421_rightRows.map Grid.ofRows
private theorem box27034_14_gram421_right_eq : splitChild? row27034Orientation.signs box27034_14_gram420_left 0 0 4 6 (-186760539307032) true = box27034_14_gram421_right := by decide +kernel

private def box27034_14_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram421_left.bind (run row27034Orientation.signs 10 0xb39693b4b94393b6b963b4636340b49663949364))).map Grid.toRows)
private def box27034_14_gram422_run0 : Option (Grid 12) := box27034_14_gram422_run0Rows.map Grid.ofRows
private theorem box27034_14_gram422_run0_eq : (box27034_14_gram421_left.bind (run row27034Orientation.signs 10 0xb39693b4b94393b6b963b4636340b49663949364)) = box27034_14_gram422_run0 := by decide +kernel

private theorem box27034_14_gram422_run : box27034_14_gram421_left.bind (run row27034Orientation.signs 10 0xb39693b4b94393b6b963b4636340b49663949364) = box27034_14_gram422_run0 :=
  box27034_14_gram422_run0_eq

def box27034_14_gram422 : Tree 12 := .close 10 0xb39693b4b94393b6b963b4636340b49663949364
private theorem box27034_14_gram422_checked : box27034_14_gram422.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram421_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram422_run (by decide +kernel)

private def box27034_14_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram421_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_14_gram423_run0 : Option (Grid 12) := box27034_14_gram423_run0Rows.map Grid.ofRows
private theorem box27034_14_gram423_run0_eq : (box27034_14_gram421_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_14_gram423_run0 := by decide +kernel

private theorem box27034_14_gram423_run : box27034_14_gram421_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_14_gram423_run0 :=
  box27034_14_gram423_run0_eq

def box27034_14_gram423 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_14_gram423_checked : box27034_14_gram423.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram421_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram423_run (by decide +kernel)

def box27034_14_gram421 : Tree 12 := .split 0 0x0 4 6 (-186760539307032) box27034_14_gram422 box27034_14_gram423
private theorem box27034_14_gram421_checked : box27034_14_gram421.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram420_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram421_run box27034_14_gram421_left_eq box27034_14_gram421_right_eq box27034_14_gram422_checked box27034_14_gram423_checked

private def box27034_14_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram420_right.bind (run row27034Orientation.signs 5 0xb310321021b0b120b260))).map Grid.toRows)
private def box27034_14_gram424_run0 : Option (Grid 12) := box27034_14_gram424_run0Rows.map Grid.ofRows
private theorem box27034_14_gram424_run0_eq : (box27034_14_gram420_right.bind (run row27034Orientation.signs 5 0xb310321021b0b120b260)) = box27034_14_gram424_run0 := by decide +kernel

private theorem box27034_14_gram424_run : box27034_14_gram420_right.bind (run row27034Orientation.signs 5 0xb310321021b0b120b260) = box27034_14_gram424_run0 :=
  box27034_14_gram424_run0_eq

private def box27034_14_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram424_run0 0 0 4 6 (-186760539307032) false).map Grid.toRows)
private def box27034_14_gram424_left : Option (Grid 12) := box27034_14_gram424_leftRows.map Grid.ofRows
private theorem box27034_14_gram424_left_eq : splitChild? row27034Orientation.signs box27034_14_gram424_run0 0 0 4 6 (-186760539307032) false = box27034_14_gram424_left := by decide +kernel

private def box27034_14_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram424_run0 0 0 4 6 (-186760539307032) true).map Grid.toRows)
private def box27034_14_gram424_right : Option (Grid 12) := box27034_14_gram424_rightRows.map Grid.ofRows
private theorem box27034_14_gram424_right_eq : splitChild? row27034Orientation.signs box27034_14_gram424_run0 0 0 4 6 (-186760539307032) true = box27034_14_gram424_right := by decide +kernel

private def box27034_14_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram424_left.bind (run row27034Orientation.signs 18 0x3240321042969241324142312140913090b6429692b3b963906391434231936463946340))).map Grid.toRows)
private def box27034_14_gram425_run0 : Option (Grid 12) := box27034_14_gram425_run0Rows.map Grid.ofRows
private theorem box27034_14_gram425_run0_eq : (box27034_14_gram424_left.bind (run row27034Orientation.signs 18 0x3240321042969241324142312140913090b6429692b3b963906391434231936463946340)) = box27034_14_gram425_run0 := by decide +kernel

private theorem box27034_14_gram425_run : box27034_14_gram424_left.bind (run row27034Orientation.signs 18 0x3240321042969241324142312140913090b6429692b3b963906391434231936463946340) = box27034_14_gram425_run0 :=
  box27034_14_gram425_run0_eq

def box27034_14_gram425 : Tree 12 := .close 18 0x3240321042969241324142312140913090b6429692b3b963906391434231936463946340
private theorem box27034_14_gram425_checked : box27034_14_gram425.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram424_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram425_run (by decide +kernel)

private def box27034_14_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram424_right.bind (run row27034Orientation.signs 4 0xb064b460b4636340))).map Grid.toRows)
private def box27034_14_gram426_run0 : Option (Grid 12) := box27034_14_gram426_run0Rows.map Grid.ofRows
private theorem box27034_14_gram426_run0_eq : (box27034_14_gram424_right.bind (run row27034Orientation.signs 4 0xb064b460b4636340)) = box27034_14_gram426_run0 := by decide +kernel

private theorem box27034_14_gram426_run : box27034_14_gram424_right.bind (run row27034Orientation.signs 4 0xb064b460b4636340) = box27034_14_gram426_run0 :=
  box27034_14_gram426_run0_eq

def box27034_14_gram426 : Tree 12 := .close 4 0xb064b460b4636340
private theorem box27034_14_gram426_checked : box27034_14_gram426.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram424_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram426_run (by decide +kernel)

def box27034_14_gram424 : Tree 12 := .split 5 0xb310321021b0b120b260 4 6 (-186760539307032) box27034_14_gram425 box27034_14_gram426
private theorem box27034_14_gram424_checked : box27034_14_gram424.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram420_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram424_run box27034_14_gram424_left_eq box27034_14_gram424_right_eq box27034_14_gram425_checked box27034_14_gram426_checked

def box27034_14_gram420 : Tree 12 := .split 2 0xb130b310 0 6 (96485009565133) box27034_14_gram421 box27034_14_gram424
private theorem box27034_14_gram420_checked : box27034_14_gram420.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram412_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram420_run box27034_14_gram420_left_eq box27034_14_gram420_right_eq box27034_14_gram421_checked box27034_14_gram424_checked

def box27034_14_gram412 : Tree 12 := .split 2 0xb4966394 0 11 (139638479733341) box27034_14_gram413 box27034_14_gram420
private theorem box27034_14_gram412_checked : box27034_14_gram412.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram411_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram412_run box27034_14_gram412_left_eq box27034_14_gram412_right_eq box27034_14_gram413_checked box27034_14_gram420_checked

private theorem box27034_14_gram427_run : box27034_14_gram411_right.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram411_right :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram411_right

private def box27034_14_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram411_right 0 0 0 11 (139638479733341) false).map Grid.toRows)
private def box27034_14_gram427_left : Option (Grid 12) := box27034_14_gram427_leftRows.map Grid.ofRows
private theorem box27034_14_gram427_left_eq : splitChild? row27034Orientation.signs box27034_14_gram411_right 0 0 0 11 (139638479733341) false = box27034_14_gram427_left := by decide +kernel

private def box27034_14_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram411_right 0 0 0 11 (139638479733341) true).map Grid.toRows)
private def box27034_14_gram427_right : Option (Grid 12) := box27034_14_gram427_rightRows.map Grid.ofRows
private theorem box27034_14_gram427_right_eq : splitChild? row27034Orientation.signs box27034_14_gram411_right 0 0 0 11 (139638479733341) true = box27034_14_gram427_right := by decide +kernel

private def box27034_14_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram427_left.bind (run row27034Orientation.signs 6 0x4231321021b0b260b430b130))).map Grid.toRows)
private def box27034_14_gram428_run0 : Option (Grid 12) := box27034_14_gram428_run0Rows.map Grid.ofRows
private theorem box27034_14_gram428_run0_eq : (box27034_14_gram427_left.bind (run row27034Orientation.signs 6 0x4231321021b0b260b430b130)) = box27034_14_gram428_run0 := by decide +kernel

private theorem box27034_14_gram428_run : box27034_14_gram427_left.bind (run row27034Orientation.signs 6 0x4231321021b0b260b430b130) = box27034_14_gram428_run0 :=
  box27034_14_gram428_run0_eq

private def box27034_14_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram428_run0 0 0 0 6 (96485009565133) false).map Grid.toRows)
private def box27034_14_gram428_left : Option (Grid 12) := box27034_14_gram428_leftRows.map Grid.ofRows
private theorem box27034_14_gram428_left_eq : splitChild? row27034Orientation.signs box27034_14_gram428_run0 0 0 0 6 (96485009565133) false = box27034_14_gram428_left := by decide +kernel

private def box27034_14_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram428_run0 0 0 0 6 (96485009565133) true).map Grid.toRows)
private def box27034_14_gram428_right : Option (Grid 12) := box27034_14_gram428_rightRows.map Grid.ofRows
private theorem box27034_14_gram428_right_eq : splitChild? row27034Orientation.signs box27034_14_gram428_run0 0 0 0 6 (96485009565133) true = box27034_14_gram428_right := by decide +kernel

private def box27034_14_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram428_left.bind (run row27034Orientation.signs 6 0x642042b6423121b0b460b260))).map Grid.toRows)
private def box27034_14_gram429_run0 : Option (Grid 12) := box27034_14_gram429_run0Rows.map Grid.ofRows
private theorem box27034_14_gram429_run0_eq : (box27034_14_gram428_left.bind (run row27034Orientation.signs 6 0x642042b6423121b0b460b260)) = box27034_14_gram429_run0 := by decide +kernel

private theorem box27034_14_gram429_run : box27034_14_gram428_left.bind (run row27034Orientation.signs 6 0x642042b6423121b0b460b260) = box27034_14_gram429_run0 :=
  box27034_14_gram429_run0_eq

def box27034_14_gram429 : Tree 12 := .close 6 0x642042b6423121b0b460b260
private theorem box27034_14_gram429_checked : box27034_14_gram429.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram428_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram429_run (by decide +kernel)

private def box27034_14_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram428_right.bind (run row27034Orientation.signs 4 0xb410b310b120b260))).map Grid.toRows)
private def box27034_14_gram430_run0 : Option (Grid 12) := box27034_14_gram430_run0Rows.map Grid.ofRows
private theorem box27034_14_gram430_run0_eq : (box27034_14_gram428_right.bind (run row27034Orientation.signs 4 0xb410b310b120b260)) = box27034_14_gram430_run0 := by decide +kernel

private theorem box27034_14_gram430_run : box27034_14_gram428_right.bind (run row27034Orientation.signs 4 0xb410b310b120b260) = box27034_14_gram430_run0 :=
  box27034_14_gram430_run0_eq

private def box27034_14_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram430_run0 0 0 4 6 (-141622774436083) false).map Grid.toRows)
private def box27034_14_gram430_left : Option (Grid 12) := box27034_14_gram430_leftRows.map Grid.ofRows
private theorem box27034_14_gram430_left_eq : splitChild? row27034Orientation.signs box27034_14_gram430_run0 0 0 4 6 (-141622774436083) false = box27034_14_gram430_left := by decide +kernel

private def box27034_14_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram430_run0 0 0 4 6 (-141622774436083) true).map Grid.toRows)
private def box27034_14_gram430_right : Option (Grid 12) := box27034_14_gram430_rightRows.map Grid.ofRows
private theorem box27034_14_gram430_right_eq : splitChild? row27034Orientation.signs box27034_14_gram430_run0 0 0 4 6 (-141622774436083) true = box27034_14_gram430_right := by decide +kernel

private def box27034_14_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram430_left.bind (run row27034Orientation.signs 4 0xb064b46363406394))).map Grid.toRows)
private def box27034_14_gram431_run0 : Option (Grid 12) := box27034_14_gram431_run0Rows.map Grid.ofRows
private theorem box27034_14_gram431_run0_eq : (box27034_14_gram430_left.bind (run row27034Orientation.signs 4 0xb064b46363406394)) = box27034_14_gram431_run0 := by decide +kernel

private theorem box27034_14_gram431_run : box27034_14_gram430_left.bind (run row27034Orientation.signs 4 0xb064b46363406394) = box27034_14_gram431_run0 :=
  box27034_14_gram431_run0_eq

def box27034_14_gram431 : Tree 12 := .close 4 0xb064b46363406394
private theorem box27034_14_gram431_checked : box27034_14_gram431.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram430_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram431_run (by decide +kernel)

private def box27034_14_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram430_right.bind (run row27034Orientation.signs 6 0xb642b24164b042b0b4604260))).map Grid.toRows)
private def box27034_14_gram432_run0 : Option (Grid 12) := box27034_14_gram432_run0Rows.map Grid.ofRows
private theorem box27034_14_gram432_run0_eq : (box27034_14_gram430_right.bind (run row27034Orientation.signs 6 0xb642b24164b042b0b4604260)) = box27034_14_gram432_run0 := by decide +kernel

private theorem box27034_14_gram432_run : box27034_14_gram430_right.bind (run row27034Orientation.signs 6 0xb642b24164b042b0b4604260) = box27034_14_gram432_run0 :=
  box27034_14_gram432_run0_eq

def box27034_14_gram432 : Tree 12 := .close 6 0xb642b24164b042b0b4604260
private theorem box27034_14_gram432_checked : box27034_14_gram432.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram430_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram432_run (by decide +kernel)

def box27034_14_gram430 : Tree 12 := .split 4 0xb410b310b120b260 4 6 (-141622774436083) box27034_14_gram431 box27034_14_gram432
private theorem box27034_14_gram430_checked : box27034_14_gram430.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram428_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram430_run box27034_14_gram430_left_eq box27034_14_gram430_right_eq box27034_14_gram431_checked box27034_14_gram432_checked

def box27034_14_gram428 : Tree 12 := .split 6 0x4231321021b0b260b430b130 0 6 (96485009565133) box27034_14_gram429 box27034_14_gram430
private theorem box27034_14_gram428_checked : box27034_14_gram428.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram427_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram428_run box27034_14_gram428_left_eq box27034_14_gram428_right_eq box27034_14_gram429_checked box27034_14_gram430_checked

private def box27034_14_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram427_right.bind (run row27034Orientation.signs 20 0x6042423121406420321042b642312140b210321042b6b143423121b0b460b260b430b130b410b310))).map Grid.toRows)
private def box27034_14_gram433_run0 : Option (Grid 12) := box27034_14_gram433_run0Rows.map Grid.ofRows
private theorem box27034_14_gram433_run0_eq : (box27034_14_gram427_right.bind (run row27034Orientation.signs 20 0x6042423121406420321042b642312140b210321042b6b143423121b0b460b260b430b130b410b310)) = box27034_14_gram433_run0 := by decide +kernel

private theorem box27034_14_gram433_run : box27034_14_gram427_right.bind (run row27034Orientation.signs 20 0x6042423121406420321042b642312140b210321042b6b143423121b0b460b260b430b130b410b310) = box27034_14_gram433_run0 :=
  box27034_14_gram433_run0_eq

def box27034_14_gram433 : Tree 12 := .close 20 0x6042423121406420321042b642312140b210321042b6b143423121b0b460b260b430b130b410b310
private theorem box27034_14_gram433_checked : box27034_14_gram433.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram427_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram433_run (by decide +kernel)

def box27034_14_gram427 : Tree 12 := .split 0 0x0 0 11 (139638479733341) box27034_14_gram428 box27034_14_gram433
private theorem box27034_14_gram427_checked : box27034_14_gram427.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram411_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram427_run box27034_14_gram427_left_eq box27034_14_gram427_right_eq box27034_14_gram428_checked box27034_14_gram433_checked

def box27034_14_gram411 : Tree 12 := .split 1 0x4260 4 6 (-164191656871557) box27034_14_gram412 box27034_14_gram427
private theorem box27034_14_gram411_checked : box27034_14_gram411.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram391_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram411_run box27034_14_gram411_left_eq box27034_14_gram411_right_eq box27034_14_gram412_checked box27034_14_gram427_checked

def box27034_14_gram391 : Tree 12 := .split 0 0x0 0 6 (73916127129659) box27034_14_gram392 box27034_14_gram411
private theorem box27034_14_gram391_checked : box27034_14_gram391.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram390_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram391_run box27034_14_gram391_left_eq box27034_14_gram391_right_eq box27034_14_gram392_checked box27034_14_gram411_checked

private def box27034_14_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram390_right.bind (run row27034Orientation.signs 32 0x90829042928190814231918098402130321092b682b642b632b690b698b463b490b380b3b963b943984391438143b04386b063b0b480b3802180b430b21082b693b463b480b3b143b04386b0b480b380b210b1438043804184b0b430))).map Grid.toRows)
private def box27034_14_gram434_run0 : Option (Grid 12) := box27034_14_gram434_run0Rows.map Grid.ofRows
private theorem box27034_14_gram434_run0_eq : (box27034_14_gram390_right.bind (run row27034Orientation.signs 32 0x90829042928190814231918098402130321092b682b642b632b690b698b463b490b380b3b963b943984391438143b04386b063b0b480b3802180b430b21082b693b463b480b3b143b04386b0b480b380b210b1438043804184b0b430)) = box27034_14_gram434_run0 := by decide +kernel

private def box27034_14_gram434_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram434_run0.bind (run row27034Orientation.signs 14 0x90829042928190814231918098402130321092b682b642b632b690b6))).map Grid.toRows)
private def box27034_14_gram434_run32 : Option (Grid 12) := box27034_14_gram434_run32Rows.map Grid.ofRows
private theorem box27034_14_gram434_run32_eq : (box27034_14_gram434_run0.bind (run row27034Orientation.signs 14 0x90829042928190814231918098402130321092b682b642b632b690b6)) = box27034_14_gram434_run32 := by decide +kernel

private theorem box27034_14_gram434_run : box27034_14_gram390_right.bind (run row27034Orientation.signs 46 0x90829042928190814231918098402130321092b682b642b632b690b698b463b490b380b3b963b943984391438143b04386b063b0b480b3802180b430b21082b693b463b480b3b143b04386b0b480b380b210b1438043804184b0b430) = box27034_14_gram434_run32 :=
  run_from_eq row27034Orientation.signs 32 14 0x90829042928190814231918098402130321092b682b642b632b690b698b463b490b380b3b963b943984391438143b04386b063b0b480b3802180b430b21082b693b463b480b3b143b04386b0b480b380b210b1438043804184b0b430 box27034_14_gram434_run0_eq (box27034_14_gram434_run32_eq)

def box27034_14_gram434 : Tree 12 := .close 46 0x90829042928190814231918098402130321092b682b642b632b690b698b463b490b380b3b963b943984391438143b04386b063b0b480b3802180b430b21082b693b463b480b3b143b04386b0b480b380b210b1438043804184b0b430
private theorem box27034_14_gram434_checked : box27034_14_gram434.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram390_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram434_run (by decide +kernel)

def box27034_14_gram390 : Tree 12 := .split 0 0x0 0 11 (162868793736396) box27034_14_gram391 box27034_14_gram434
private theorem box27034_14_gram390_checked : box27034_14_gram390.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram389_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram390_run box27034_14_gram390_left_eq box27034_14_gram390_right_eq box27034_14_gram391_checked box27034_14_gram434_checked

private def box27034_14_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram389_right.bind (run row27034Orientation.signs 1 0x6340))).map Grid.toRows)
private def box27034_14_gram435_run0 : Option (Grid 12) := box27034_14_gram435_run0Rows.map Grid.ofRows
private theorem box27034_14_gram435_run0_eq : (box27034_14_gram389_right.bind (run row27034Orientation.signs 1 0x6340)) = box27034_14_gram435_run0 := by decide +kernel

private theorem box27034_14_gram435_run : box27034_14_gram389_right.bind (run row27034Orientation.signs 1 0x6340) = box27034_14_gram435_run0 :=
  box27034_14_gram435_run0_eq

private def box27034_14_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram435_run0 0 0 0 11 (162868793736396) false).map Grid.toRows)
private def box27034_14_gram435_left : Option (Grid 12) := box27034_14_gram435_leftRows.map Grid.ofRows
private theorem box27034_14_gram435_left_eq : splitChild? row27034Orientation.signs box27034_14_gram435_run0 0 0 0 11 (162868793736396) false = box27034_14_gram435_left := by decide +kernel

private def box27034_14_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram435_run0 0 0 0 11 (162868793736396) true).map Grid.toRows)
private def box27034_14_gram435_right : Option (Grid 12) := box27034_14_gram435_rightRows.map Grid.ofRows
private theorem box27034_14_gram435_right_eq : splitChild? row27034Orientation.signs box27034_14_gram435_run0 0 0 0 11 (162868793736396) true = box27034_14_gram435_right := by decide +kernel

private def box27034_14_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram435_left.bind (run row27034Orientation.signs 3 0xb430b130b310))).map Grid.toRows)
private def box27034_14_gram436_run0 : Option (Grid 12) := box27034_14_gram436_run0Rows.map Grid.ofRows
private theorem box27034_14_gram436_run0_eq : (box27034_14_gram435_left.bind (run row27034Orientation.signs 3 0xb430b130b310)) = box27034_14_gram436_run0 := by decide +kernel

private theorem box27034_14_gram436_run : box27034_14_gram435_left.bind (run row27034Orientation.signs 3 0xb430b130b310) = box27034_14_gram436_run0 :=
  box27034_14_gram436_run0_eq

private def box27034_14_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram436_run0 0 0 0 6 (73916127129659) false).map Grid.toRows)
private def box27034_14_gram436_left : Option (Grid 12) := box27034_14_gram436_leftRows.map Grid.ofRows
private theorem box27034_14_gram436_left_eq : splitChild? row27034Orientation.signs box27034_14_gram436_run0 0 0 0 6 (73916127129659) false = box27034_14_gram436_left := by decide +kernel

private def box27034_14_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram436_run0 0 0 0 6 (73916127129659) true).map Grid.toRows)
private def box27034_14_gram436_right : Option (Grid 12) := box27034_14_gram436_rightRows.map Grid.ofRows
private theorem box27034_14_gram436_right_eq : splitChild? row27034Orientation.signs box27034_14_gram436_run0 0 0 0 6 (73916127129659) true = box27034_14_gram436_right := by decide +kernel

private def box27034_14_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram436_left.bind (run row27034Orientation.signs 10 0xb36464b3b46363406310614361b0b46063406320))).map Grid.toRows)
private def box27034_14_gram437_run0 : Option (Grid 12) := box27034_14_gram437_run0Rows.map Grid.ofRows
private theorem box27034_14_gram437_run0_eq : (box27034_14_gram436_left.bind (run row27034Orientation.signs 10 0xb36464b3b46363406310614361b0b46063406320)) = box27034_14_gram437_run0 := by decide +kernel

private theorem box27034_14_gram437_run : box27034_14_gram436_left.bind (run row27034Orientation.signs 10 0xb36464b3b46363406310614361b0b46063406320) = box27034_14_gram437_run0 :=
  box27034_14_gram437_run0_eq

def box27034_14_gram437 : Tree 12 := .close 10 0xb36464b3b46363406310614361b0b46063406320
private theorem box27034_14_gram437_checked : box27034_14_gram437.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram436_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram437_run (by decide +kernel)

private def box27034_14_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram436_right.bind (run row27034Orientation.signs 9 0x63204210321061b021b0b140b460b2606120))).map Grid.toRows)
private def box27034_14_gram438_run0 : Option (Grid 12) := box27034_14_gram438_run0Rows.map Grid.ofRows
private theorem box27034_14_gram438_run0_eq : (box27034_14_gram436_right.bind (run row27034Orientation.signs 9 0x63204210321061b021b0b140b460b2606120)) = box27034_14_gram438_run0 := by decide +kernel

private theorem box27034_14_gram438_run : box27034_14_gram436_right.bind (run row27034Orientation.signs 9 0x63204210321061b021b0b140b460b2606120) = box27034_14_gram438_run0 :=
  box27034_14_gram438_run0_eq

private def box27034_14_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram438_run0 0 0 4 6 (-73916127129659) false).map Grid.toRows)
private def box27034_14_gram438_left : Option (Grid 12) := box27034_14_gram438_leftRows.map Grid.ofRows
private theorem box27034_14_gram438_left_eq : splitChild? row27034Orientation.signs box27034_14_gram438_run0 0 0 4 6 (-73916127129659) false = box27034_14_gram438_left := by decide +kernel

private def box27034_14_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram438_run0 0 0 4 6 (-73916127129659) true).map Grid.toRows)
private def box27034_14_gram438_right : Option (Grid 12) := box27034_14_gram438_rightRows.map Grid.ofRows
private theorem box27034_14_gram438_right_eq : splitChild? row27034Orientation.signs box27034_14_gram438_run0 0 0 4 6 (-73916127129659) true = box27034_14_gram438_right := by decide +kernel

private def box27034_14_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram438_left.bind (run row27034Orientation.signs 2 0xb4606340))).map Grid.toRows)
private def box27034_14_gram439_run0 : Option (Grid 12) := box27034_14_gram439_run0Rows.map Grid.ofRows
private theorem box27034_14_gram439_run0_eq : (box27034_14_gram438_left.bind (run row27034Orientation.signs 2 0xb4606340)) = box27034_14_gram439_run0 := by decide +kernel

private theorem box27034_14_gram439_run : box27034_14_gram438_left.bind (run row27034Orientation.signs 2 0xb4606340) = box27034_14_gram439_run0 :=
  box27034_14_gram439_run0_eq

private def box27034_14_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram439_run0 0 0 0 11 (139638479733341) false).map Grid.toRows)
private def box27034_14_gram439_left : Option (Grid 12) := box27034_14_gram439_leftRows.map Grid.ofRows
private theorem box27034_14_gram439_left_eq : splitChild? row27034Orientation.signs box27034_14_gram439_run0 0 0 0 11 (139638479733341) false = box27034_14_gram439_left := by decide +kernel

private def box27034_14_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram439_run0 0 0 0 11 (139638479733341) true).map Grid.toRows)
private def box27034_14_gram439_right : Option (Grid 12) := box27034_14_gram439_rightRows.map Grid.ofRows
private theorem box27034_14_gram439_right_eq : splitChild? row27034Orientation.signs box27034_14_gram439_run0 0 0 0 11 (139638479733341) true = box27034_14_gram439_right := by decide +kernel

private def box27034_14_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram439_left.bind (run row27034Orientation.signs 5 0x63106143634161b0b140))).map Grid.toRows)
private def box27034_14_gram440_run0 : Option (Grid 12) := box27034_14_gram440_run0Rows.map Grid.ofRows
private theorem box27034_14_gram440_run0_eq : (box27034_14_gram439_left.bind (run row27034Orientation.signs 5 0x63106143634161b0b140)) = box27034_14_gram440_run0 := by decide +kernel

private theorem box27034_14_gram440_run : box27034_14_gram439_left.bind (run row27034Orientation.signs 5 0x63106143634161b0b140) = box27034_14_gram440_run0 :=
  box27034_14_gram440_run0_eq

def box27034_14_gram440 : Tree 12 := .close 5 0x63106143634161b0b140
private theorem box27034_14_gram440_checked : box27034_14_gram440.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram439_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram440_run (by decide +kernel)

private def box27034_14_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram439_right.bind (run row27034Orientation.signs 6 0x642042b6423121b0b260b410))).map Grid.toRows)
private def box27034_14_gram441_run0 : Option (Grid 12) := box27034_14_gram441_run0Rows.map Grid.ofRows
private theorem box27034_14_gram441_run0_eq : (box27034_14_gram439_right.bind (run row27034Orientation.signs 6 0x642042b6423121b0b260b410)) = box27034_14_gram441_run0 := by decide +kernel

private theorem box27034_14_gram441_run : box27034_14_gram439_right.bind (run row27034Orientation.signs 6 0x642042b6423121b0b260b410) = box27034_14_gram441_run0 :=
  box27034_14_gram441_run0_eq

def box27034_14_gram441 : Tree 12 := .close 6 0x642042b6423121b0b260b410
private theorem box27034_14_gram441_checked : box27034_14_gram441.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram439_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram441_run (by decide +kernel)

def box27034_14_gram439 : Tree 12 := .split 2 0xb4606340 0 11 (139638479733341) box27034_14_gram440 box27034_14_gram441
private theorem box27034_14_gram439_checked : box27034_14_gram439.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram438_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram439_run box27034_14_gram439_left_eq box27034_14_gram439_right_eq box27034_14_gram440_checked box27034_14_gram441_checked

private def box27034_14_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram438_right.bind (run row27034Orientation.signs 4 0x6043634163406140))).map Grid.toRows)
private def box27034_14_gram442_run0 : Option (Grid 12) := box27034_14_gram442_run0Rows.map Grid.ofRows
private theorem box27034_14_gram442_run0_eq : (box27034_14_gram438_right.bind (run row27034Orientation.signs 4 0x6043634163406140)) = box27034_14_gram442_run0 := by decide +kernel

private theorem box27034_14_gram442_run : box27034_14_gram438_right.bind (run row27034Orientation.signs 4 0x6043634163406140) = box27034_14_gram442_run0 :=
  box27034_14_gram442_run0_eq

def box27034_14_gram442 : Tree 12 := .close 4 0x6043634163406140
private theorem box27034_14_gram442_checked : box27034_14_gram442.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram438_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram442_run (by decide +kernel)

def box27034_14_gram438 : Tree 12 := .split 9 0x63204210321061b021b0b140b460b2606120 4 6 (-73916127129659) box27034_14_gram439 box27034_14_gram442
private theorem box27034_14_gram438_checked : box27034_14_gram438.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram436_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram438_run box27034_14_gram438_left_eq box27034_14_gram438_right_eq box27034_14_gram439_checked box27034_14_gram442_checked

def box27034_14_gram436 : Tree 12 := .split 3 0xb430b130b310 0 6 (73916127129659) box27034_14_gram437 box27034_14_gram438
private theorem box27034_14_gram436_checked : box27034_14_gram436.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram435_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram436_run box27034_14_gram436_left_eq box27034_14_gram436_right_eq box27034_14_gram437_checked box27034_14_gram438_checked

private def box27034_14_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram435_right.bind (run row27034Orientation.signs 9 0x1063614363b4b46363b061b0b430b130b310))).map Grid.toRows)
private def box27034_14_gram443_run0 : Option (Grid 12) := box27034_14_gram443_run0Rows.map Grid.ofRows
private theorem box27034_14_gram443_run0_eq : (box27034_14_gram435_right.bind (run row27034Orientation.signs 9 0x1063614363b4b46363b061b0b430b130b310)) = box27034_14_gram443_run0 := by decide +kernel

private theorem box27034_14_gram443_run : box27034_14_gram435_right.bind (run row27034Orientation.signs 9 0x1063614363b4b46363b061b0b430b130b310) = box27034_14_gram443_run0 :=
  box27034_14_gram443_run0_eq

def box27034_14_gram443 : Tree 12 := .close 9 0x1063614363b4b46363b061b0b430b130b310
private theorem box27034_14_gram443_checked : box27034_14_gram443.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram435_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram443_run (by decide +kernel)

def box27034_14_gram435 : Tree 12 := .split 1 0x6340 0 11 (162868793736396) box27034_14_gram436 box27034_14_gram443
private theorem box27034_14_gram435_checked : box27034_14_gram435.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram389_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram435_run box27034_14_gram435_left_eq box27034_14_gram435_right_eq box27034_14_gram436_checked box27034_14_gram443_checked

def box27034_14_gram389 : Tree 12 := .split 0 0x0 4 6 (-119053892000608) box27034_14_gram390 box27034_14_gram435
theorem box27034_14_gram389_checked : box27034_14_gram389.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram388_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram389_run box27034_14_gram389_left_eq box27034_14_gram389_right_eq box27034_14_gram390_checked box27034_14_gram435_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
