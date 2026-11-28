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
private def box27034_14_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram149_left.bind (run row27034Orientation.signs 1 0x9062))).map Grid.toRows)
private def box27034_14_gram150_run0 : Option (Grid 12) := box27034_14_gram150_run0Rows.map Grid.ofRows
private theorem box27034_14_gram150_run0_eq : (box27034_14_gram149_left.bind (run row27034Orientation.signs 1 0x9062)) = box27034_14_gram150_run0 := by decide +kernel

private theorem box27034_14_gram150_run : box27034_14_gram149_left.bind (run row27034Orientation.signs 1 0x9062) = box27034_14_gram150_run0 :=
  box27034_14_gram150_run0_eq

private def box27034_14_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram150_run0 0 0 4 6 (-119053892000608) false).map Grid.toRows)
private def box27034_14_gram150_left : Option (Grid 12) := box27034_14_gram150_leftRows.map Grid.ofRows
private theorem box27034_14_gram150_left_eq : splitChild? row27034Orientation.signs box27034_14_gram150_run0 0 0 4 6 (-119053892000608) false = box27034_14_gram150_left := by decide +kernel

private def box27034_14_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram150_run0 0 0 4 6 (-119053892000608) true).map Grid.toRows)
private def box27034_14_gram150_right : Option (Grid 12) := box27034_14_gram150_rightRows.map Grid.ofRows
private theorem box27034_14_gram150_right_eq : splitChild? row27034Orientation.signs box27034_14_gram150_run0 0 0 4 6 (-119053892000608) true = box27034_14_gram150_right := by decide +kernel

private def box27034_14_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram150_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_14_gram151_run0 : Option (Grid 12) := box27034_14_gram151_run0Rows.map Grid.ofRows
private theorem box27034_14_gram151_run0_eq : (box27034_14_gram150_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_14_gram151_run0 := by decide +kernel

private theorem box27034_14_gram151_run : box27034_14_gram150_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_14_gram151_run0 :=
  box27034_14_gram151_run0_eq

private def box27034_14_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram151_run0 0 0 0 11 (69947537724178) false).map Grid.toRows)
private def box27034_14_gram151_left : Option (Grid 12) := box27034_14_gram151_leftRows.map Grid.ofRows
private theorem box27034_14_gram151_left_eq : splitChild? row27034Orientation.signs box27034_14_gram151_run0 0 0 0 11 (69947537724178) false = box27034_14_gram151_left := by decide +kernel

private def box27034_14_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram151_run0 0 0 0 11 (69947537724178) true).map Grid.toRows)
private def box27034_14_gram151_right : Option (Grid 12) := box27034_14_gram151_rightRows.map Grid.ofRows
private theorem box27034_14_gram151_right_eq : splitChild? row27034Orientation.signs box27034_14_gram151_run0 0 0 0 11 (69947537724178) true = box27034_14_gram151_right := by decide +kernel

private def box27034_14_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram151_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_14_gram152_run0 : Option (Grid 12) := box27034_14_gram152_run0Rows.map Grid.ofRows
private theorem box27034_14_gram152_run0_eq : (box27034_14_gram151_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_14_gram152_run0 := by decide +kernel

private theorem box27034_14_gram152_run : box27034_14_gram151_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_14_gram152_run0 :=
  box27034_14_gram152_run0_eq

private def box27034_14_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram152_run0 0 0 0 6 (73916127129659) false).map Grid.toRows)
private def box27034_14_gram152_left : Option (Grid 12) := box27034_14_gram152_leftRows.map Grid.ofRows
private theorem box27034_14_gram152_left_eq : splitChild? row27034Orientation.signs box27034_14_gram152_run0 0 0 0 6 (73916127129659) false = box27034_14_gram152_left := by decide +kernel

private def box27034_14_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram152_run0 0 0 0 6 (73916127129659) true).map Grid.toRows)
private def box27034_14_gram152_right : Option (Grid 12) := box27034_14_gram152_rightRows.map Grid.ofRows
private theorem box27034_14_gram152_right_eq : splitChild? row27034Orientation.signs box27034_14_gram152_run0 0 0 0 6 (73916127129659) true = box27034_14_gram152_right := by decide +kernel

private def box27034_14_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram152_left.bind (run row27034Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box27034_14_gram153_run0 : Option (Grid 12) := box27034_14_gram153_run0Rows.map Grid.ofRows
private theorem box27034_14_gram153_run0_eq : (box27034_14_gram152_left.bind (run row27034Orientation.signs 1 0x90b6)) = box27034_14_gram153_run0 := by decide +kernel

private theorem box27034_14_gram153_run : box27034_14_gram152_left.bind (run row27034Orientation.signs 1 0x90b6) = box27034_14_gram153_run0 :=
  box27034_14_gram153_run0_eq

private def box27034_14_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram153_run0 0 0 4 6 (-164191656871557) false).map Grid.toRows)
private def box27034_14_gram153_left : Option (Grid 12) := box27034_14_gram153_leftRows.map Grid.ofRows
private theorem box27034_14_gram153_left_eq : splitChild? row27034Orientation.signs box27034_14_gram153_run0 0 0 4 6 (-164191656871557) false = box27034_14_gram153_left := by decide +kernel

private def box27034_14_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram153_run0 0 0 4 6 (-164191656871557) true).map Grid.toRows)
private def box27034_14_gram153_right : Option (Grid 12) := box27034_14_gram153_rightRows.map Grid.ofRows
private theorem box27034_14_gram153_right_eq : splitChild? row27034Orientation.signs box27034_14_gram153_run0 0 0 4 6 (-164191656871557) true = box27034_14_gram153_right := by decide +kernel

private def box27034_14_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram153_left.bind (run row27034Orientation.signs 8 0xb496b940904393b4b964b340b496b460))).map Grid.toRows)
private def box27034_14_gram154_run0 : Option (Grid 12) := box27034_14_gram154_run0Rows.map Grid.ofRows
private theorem box27034_14_gram154_run0_eq : (box27034_14_gram153_left.bind (run row27034Orientation.signs 8 0xb496b940904393b4b964b340b496b460)) = box27034_14_gram154_run0 := by decide +kernel

private theorem box27034_14_gram154_run : box27034_14_gram153_left.bind (run row27034Orientation.signs 8 0xb496b940904393b4b964b340b496b460) = box27034_14_gram154_run0 :=
  box27034_14_gram154_run0_eq

def box27034_14_gram154 : Tree 12 := .close 8 0xb496b940904393b4b964b340b496b460
private theorem box27034_14_gram154_checked : box27034_14_gram154.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram153_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram154_run (by decide +kernel)

private def box27034_14_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram153_right.bind (run row27034Orientation.signs 14 0xb094b964b0649043b46064b9b49693b4b964b460b34064b964b0b460))).map Grid.toRows)
private def box27034_14_gram155_run0 : Option (Grid 12) := box27034_14_gram155_run0Rows.map Grid.ofRows
private theorem box27034_14_gram155_run0_eq : (box27034_14_gram153_right.bind (run row27034Orientation.signs 14 0xb094b964b0649043b46064b9b49693b4b964b460b34064b964b0b460)) = box27034_14_gram155_run0 := by decide +kernel

private theorem box27034_14_gram155_run : box27034_14_gram153_right.bind (run row27034Orientation.signs 14 0xb094b964b0649043b46064b9b49693b4b964b460b34064b964b0b460) = box27034_14_gram155_run0 :=
  box27034_14_gram155_run0_eq

def box27034_14_gram155 : Tree 12 := .close 14 0xb094b964b0649043b46064b9b49693b4b964b460b34064b964b0b460
private theorem box27034_14_gram155_checked : box27034_14_gram155.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram153_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram155_run (by decide +kernel)

def box27034_14_gram153 : Tree 12 := .split 1 0x90b6 4 6 (-164191656871557) box27034_14_gram154 box27034_14_gram155
private theorem box27034_14_gram153_checked : box27034_14_gram153.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram152_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram153_run box27034_14_gram153_left_eq box27034_14_gram153_right_eq box27034_14_gram154_checked box27034_14_gram155_checked

private theorem box27034_14_gram156_run : box27034_14_gram152_right.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram152_right :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram152_right

private def box27034_14_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram152_right 0 0 4 6 (-164191656871557) false).map Grid.toRows)
private def box27034_14_gram156_left : Option (Grid 12) := box27034_14_gram156_leftRows.map Grid.ofRows
private theorem box27034_14_gram156_left_eq : splitChild? row27034Orientation.signs box27034_14_gram152_right 0 0 4 6 (-164191656871557) false = box27034_14_gram156_left := by decide +kernel

private def box27034_14_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram152_right 0 0 4 6 (-164191656871557) true).map Grid.toRows)
private def box27034_14_gram156_right : Option (Grid 12) := box27034_14_gram156_rightRows.map Grid.ofRows
private theorem box27034_14_gram156_right_eq : splitChild? row27034Orientation.signs box27034_14_gram152_right 0 0 4 6 (-164191656871557) true = box27034_14_gram156_right := by decide +kernel

private def box27034_14_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram156_left.bind (run row27034Orientation.signs 2 0xb4964260))).map Grid.toRows)
private def box27034_14_gram157_run0 : Option (Grid 12) := box27034_14_gram157_run0Rows.map Grid.ofRows
private theorem box27034_14_gram157_run0_eq : (box27034_14_gram156_left.bind (run row27034Orientation.signs 2 0xb4964260)) = box27034_14_gram157_run0 := by decide +kernel

private theorem box27034_14_gram157_run : box27034_14_gram156_left.bind (run row27034Orientation.signs 2 0xb4964260) = box27034_14_gram157_run0 :=
  box27034_14_gram157_run0_eq

private def box27034_14_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram157_run0 0 0 0 11 (46717223721123) false).map Grid.toRows)
private def box27034_14_gram157_left : Option (Grid 12) := box27034_14_gram157_leftRows.map Grid.ofRows
private theorem box27034_14_gram157_left_eq : splitChild? row27034Orientation.signs box27034_14_gram157_run0 0 0 0 11 (46717223721123) false = box27034_14_gram157_left := by decide +kernel

private def box27034_14_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram157_run0 0 0 0 11 (46717223721123) true).map Grid.toRows)
private def box27034_14_gram157_right : Option (Grid 12) := box27034_14_gram157_rightRows.map Grid.ofRows
private theorem box27034_14_gram157_right_eq : splitChild? row27034Orientation.signs box27034_14_gram157_run0 0 0 0 11 (46717223721123) true = box27034_14_gram157_right := by decide +kernel

private def box27034_14_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram157_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_14_gram158_run0 : Option (Grid 12) := box27034_14_gram158_run0Rows.map Grid.ofRows
private theorem box27034_14_gram158_run0_eq : (box27034_14_gram157_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_14_gram158_run0 := by decide +kernel

private theorem box27034_14_gram158_run : box27034_14_gram157_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_14_gram158_run0 :=
  box27034_14_gram158_run0_eq

private def box27034_14_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram158_run0 0 0 0 6 (96485009565133) false).map Grid.toRows)
private def box27034_14_gram158_left : Option (Grid 12) := box27034_14_gram158_leftRows.map Grid.ofRows
private theorem box27034_14_gram158_left_eq : splitChild? row27034Orientation.signs box27034_14_gram158_run0 0 0 0 6 (96485009565133) false = box27034_14_gram158_left := by decide +kernel

private def box27034_14_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram158_run0 0 0 0 6 (96485009565133) true).map Grid.toRows)
private def box27034_14_gram158_right : Option (Grid 12) := box27034_14_gram158_rightRows.map Grid.ofRows
private theorem box27034_14_gram158_right_eq : splitChild? row27034Orientation.signs box27034_14_gram158_run0 0 0 0 6 (96485009565133) true = box27034_14_gram158_right := by decide +kernel

private def box27034_14_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram158_left.bind (run row27034Orientation.signs 3 0x90b6b460b260))).map Grid.toRows)
private def box27034_14_gram159_run0 : Option (Grid 12) := box27034_14_gram159_run0Rows.map Grid.ofRows
private theorem box27034_14_gram159_run0_eq : (box27034_14_gram158_left.bind (run row27034Orientation.signs 3 0x90b6b460b260)) = box27034_14_gram159_run0 := by decide +kernel

private theorem box27034_14_gram159_run : box27034_14_gram158_left.bind (run row27034Orientation.signs 3 0x90b6b460b260) = box27034_14_gram159_run0 :=
  box27034_14_gram159_run0_eq

private def box27034_14_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram159_run0 0 0 4 6 (-186760539307032) false).map Grid.toRows)
private def box27034_14_gram159_left : Option (Grid 12) := box27034_14_gram159_leftRows.map Grid.ofRows
private theorem box27034_14_gram159_left_eq : splitChild? row27034Orientation.signs box27034_14_gram159_run0 0 0 4 6 (-186760539307032) false = box27034_14_gram159_left := by decide +kernel

private def box27034_14_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram159_run0 0 0 4 6 (-186760539307032) true).map Grid.toRows)
private def box27034_14_gram159_right : Option (Grid 12) := box27034_14_gram159_rightRows.map Grid.ofRows
private theorem box27034_14_gram159_right_eq : splitChild? row27034Orientation.signs box27034_14_gram159_run0 0 0 4 6 (-186760539307032) true = box27034_14_gram159_right := by decide +kernel

private def box27034_14_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram159_left.bind (run row27034Orientation.signs 6 0x6420429692b4b96442b0b496))).map Grid.toRows)
private def box27034_14_gram160_run0 : Option (Grid 12) := box27034_14_gram160_run0Rows.map Grid.ofRows
private theorem box27034_14_gram160_run0_eq : (box27034_14_gram159_left.bind (run row27034Orientation.signs 6 0x6420429692b4b96442b0b496)) = box27034_14_gram160_run0 := by decide +kernel

private theorem box27034_14_gram160_run : box27034_14_gram159_left.bind (run row27034Orientation.signs 6 0x6420429692b4b96442b0b496) = box27034_14_gram160_run0 :=
  box27034_14_gram160_run0_eq

def box27034_14_gram160 : Tree 12 := .close 6 0x6420429692b4b96442b0b496
private theorem box27034_14_gram160_checked : box27034_14_gram160.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram159_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram160_run (by decide +kernel)

private def box27034_14_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram159_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460))).map Grid.toRows)
private def box27034_14_gram161_run0 : Option (Grid 12) := box27034_14_gram161_run0Rows.map Grid.ofRows
private theorem box27034_14_gram161_run0_eq : (box27034_14_gram159_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460)) = box27034_14_gram161_run0 := by decide +kernel

private theorem box27034_14_gram161_run : box27034_14_gram159_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460) = box27034_14_gram161_run0 :=
  box27034_14_gram161_run0_eq

def box27034_14_gram161 : Tree 12 := .close 6 0x209692b490b4b96442b0b460
private theorem box27034_14_gram161_checked : box27034_14_gram161.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram159_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram161_run (by decide +kernel)

def box27034_14_gram159 : Tree 12 := .split 3 0x90b6b460b260 4 6 (-186760539307032) box27034_14_gram160 box27034_14_gram161
private theorem box27034_14_gram159_checked : box27034_14_gram159.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram158_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram159_run box27034_14_gram159_left_eq box27034_14_gram159_right_eq box27034_14_gram160_checked box27034_14_gram161_checked

private def box27034_14_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram158_right.bind (run row27034Orientation.signs 3 0x90b642b0b260))).map Grid.toRows)
private def box27034_14_gram162_run0 : Option (Grid 12) := box27034_14_gram162_run0Rows.map Grid.ofRows
private theorem box27034_14_gram162_run0_eq : (box27034_14_gram158_right.bind (run row27034Orientation.signs 3 0x90b642b0b260)) = box27034_14_gram162_run0 := by decide +kernel

private theorem box27034_14_gram162_run : box27034_14_gram158_right.bind (run row27034Orientation.signs 3 0x90b642b0b260) = box27034_14_gram162_run0 :=
  box27034_14_gram162_run0_eq

private def box27034_14_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram162_run0 0 0 4 6 (-186760539307032) false).map Grid.toRows)
private def box27034_14_gram162_left : Option (Grid 12) := box27034_14_gram162_leftRows.map Grid.ofRows
private theorem box27034_14_gram162_left_eq : splitChild? row27034Orientation.signs box27034_14_gram162_run0 0 0 4 6 (-186760539307032) false = box27034_14_gram162_left := by decide +kernel

private def box27034_14_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram162_run0 0 0 4 6 (-186760539307032) true).map Grid.toRows)
private def box27034_14_gram162_right : Option (Grid 12) := box27034_14_gram162_rightRows.map Grid.ofRows
private theorem box27034_14_gram162_right_eq : splitChild? row27034Orientation.signs box27034_14_gram162_run0 0 0 4 6 (-186760539307032) true = box27034_14_gram162_right := by decide +kernel

private def box27034_14_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram162_left.bind (run row27034Orientation.signs 11 0xb240429692b4b964423121b0b14092b6b496b964b460))).map Grid.toRows)
private def box27034_14_gram163_run0 : Option (Grid 12) := box27034_14_gram163_run0Rows.map Grid.ofRows
private theorem box27034_14_gram163_run0_eq : (box27034_14_gram162_left.bind (run row27034Orientation.signs 11 0xb240429692b4b964423121b0b14092b6b496b964b460)) = box27034_14_gram163_run0 := by decide +kernel

private theorem box27034_14_gram163_run : box27034_14_gram162_left.bind (run row27034Orientation.signs 11 0xb240429692b4b964423121b0b14092b6b496b964b460) = box27034_14_gram163_run0 :=
  box27034_14_gram163_run0_eq

def box27034_14_gram163 : Tree 12 := .close 11 0xb240429692b4b964423121b0b14092b6b496b964b460
private theorem box27034_14_gram163_checked : box27034_14_gram163.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram162_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram163_run (by decide +kernel)

private def box27034_14_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram162_right.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460))).map Grid.toRows)
private def box27034_14_gram164_run0 : Option (Grid 12) := box27034_14_gram164_run0Rows.map Grid.ofRows
private theorem box27034_14_gram164_run0_eq : (box27034_14_gram162_right.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460)) = box27034_14_gram164_run0 := by decide +kernel

private theorem box27034_14_gram164_run : box27034_14_gram162_right.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460) = box27034_14_gram164_run0 :=
  box27034_14_gram164_run0_eq

def box27034_14_gram164 : Tree 12 := .close 6 0xb960b92092b690b4b964b460
private theorem box27034_14_gram164_checked : box27034_14_gram164.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram162_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram164_run (by decide +kernel)

def box27034_14_gram162 : Tree 12 := .split 3 0x90b642b0b260 4 6 (-186760539307032) box27034_14_gram163 box27034_14_gram164
private theorem box27034_14_gram162_checked : box27034_14_gram162.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram158_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram162_run box27034_14_gram162_left_eq box27034_14_gram162_right_eq box27034_14_gram163_checked box27034_14_gram164_checked

def box27034_14_gram158 : Tree 12 := .split 1 0xb410 0 6 (96485009565133) box27034_14_gram159 box27034_14_gram162
private theorem box27034_14_gram158_checked : box27034_14_gram158.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram157_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram158_run box27034_14_gram158_left_eq box27034_14_gram158_right_eq box27034_14_gram159_checked box27034_14_gram162_checked

private def box27034_14_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram157_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_14_gram165_run0 : Option (Grid 12) := box27034_14_gram165_run0Rows.map Grid.ofRows
private theorem box27034_14_gram165_run0_eq : (box27034_14_gram157_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_14_gram165_run0 := by decide +kernel

private theorem box27034_14_gram165_run : box27034_14_gram157_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_14_gram165_run0 :=
  box27034_14_gram165_run0_eq

private def box27034_14_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram165_run0 0 0 0 6 (96485009565133) false).map Grid.toRows)
private def box27034_14_gram165_left : Option (Grid 12) := box27034_14_gram165_leftRows.map Grid.ofRows
private theorem box27034_14_gram165_left_eq : splitChild? row27034Orientation.signs box27034_14_gram165_run0 0 0 0 6 (96485009565133) false = box27034_14_gram165_left := by decide +kernel

private def box27034_14_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram165_run0 0 0 0 6 (96485009565133) true).map Grid.toRows)
private def box27034_14_gram165_right : Option (Grid 12) := box27034_14_gram165_rightRows.map Grid.ofRows
private theorem box27034_14_gram165_right_eq : splitChild? row27034Orientation.signs box27034_14_gram165_run0 0 0 0 6 (96485009565133) true = box27034_14_gram165_right := by decide +kernel

private def box27034_14_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram165_left.bind (run row27034Orientation.signs 4 0x90b642b0b460b260))).map Grid.toRows)
private def box27034_14_gram166_run0 : Option (Grid 12) := box27034_14_gram166_run0Rows.map Grid.ofRows
private theorem box27034_14_gram166_run0_eq : (box27034_14_gram165_left.bind (run row27034Orientation.signs 4 0x90b642b0b460b260)) = box27034_14_gram166_run0 := by decide +kernel

private theorem box27034_14_gram166_run : box27034_14_gram165_left.bind (run row27034Orientation.signs 4 0x90b642b0b460b260) = box27034_14_gram166_run0 :=
  box27034_14_gram166_run0_eq

private def box27034_14_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram166_run0 0 0 4 6 (-186760539307032) false).map Grid.toRows)
private def box27034_14_gram166_left : Option (Grid 12) := box27034_14_gram166_leftRows.map Grid.ofRows
private theorem box27034_14_gram166_left_eq : splitChild? row27034Orientation.signs box27034_14_gram166_run0 0 0 4 6 (-186760539307032) false = box27034_14_gram166_left := by decide +kernel

private def box27034_14_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram166_run0 0 0 4 6 (-186760539307032) true).map Grid.toRows)
private def box27034_14_gram166_right : Option (Grid 12) := box27034_14_gram166_rightRows.map Grid.ofRows
private theorem box27034_14_gram166_right_eq : splitChild? row27034Orientation.signs box27034_14_gram166_run0 0 0 4 6 (-186760539307032) true = box27034_14_gram166_right := by decide +kernel

private def box27034_14_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram166_left.bind (run row27034Orientation.signs 6 0x6420429692b4b964b4964260))).map Grid.toRows)
private def box27034_14_gram167_run0 : Option (Grid 12) := box27034_14_gram167_run0Rows.map Grid.ofRows
private theorem box27034_14_gram167_run0_eq : (box27034_14_gram166_left.bind (run row27034Orientation.signs 6 0x6420429692b4b964b4964260)) = box27034_14_gram167_run0 := by decide +kernel

private theorem box27034_14_gram167_run : box27034_14_gram166_left.bind (run row27034Orientation.signs 6 0x6420429692b4b964b4964260) = box27034_14_gram167_run0 :=
  box27034_14_gram167_run0_eq

def box27034_14_gram167 : Tree 12 := .close 6 0x6420429692b4b964b4964260
private theorem box27034_14_gram167_checked : box27034_14_gram167.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram166_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram167_run (by decide +kernel)

private def box27034_14_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram166_right.bind (run row27034Orientation.signs 3 0xb094b964b460))).map Grid.toRows)
private def box27034_14_gram168_run0 : Option (Grid 12) := box27034_14_gram168_run0Rows.map Grid.ofRows
private theorem box27034_14_gram168_run0_eq : (box27034_14_gram166_right.bind (run row27034Orientation.signs 3 0xb094b964b460)) = box27034_14_gram168_run0 := by decide +kernel

private theorem box27034_14_gram168_run : box27034_14_gram166_right.bind (run row27034Orientation.signs 3 0xb094b964b460) = box27034_14_gram168_run0 :=
  box27034_14_gram168_run0_eq

def box27034_14_gram168 : Tree 12 := .close 3 0xb094b964b460
private theorem box27034_14_gram168_checked : box27034_14_gram168.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram166_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram168_run (by decide +kernel)

def box27034_14_gram166 : Tree 12 := .split 4 0x90b642b0b460b260 4 6 (-186760539307032) box27034_14_gram167 box27034_14_gram168
private theorem box27034_14_gram166_checked : box27034_14_gram166.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram165_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram166_run box27034_14_gram166_left_eq box27034_14_gram166_right_eq box27034_14_gram167_checked box27034_14_gram168_checked

private def box27034_14_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram165_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_14_gram169_run0 : Option (Grid 12) := box27034_14_gram169_run0Rows.map Grid.ofRows
private theorem box27034_14_gram169_run0_eq : (box27034_14_gram165_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_14_gram169_run0 := by decide +kernel

private theorem box27034_14_gram169_run : box27034_14_gram165_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_14_gram169_run0 :=
  box27034_14_gram169_run0_eq

private def box27034_14_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram169_run0 0 0 4 6 (-186760539307032) false).map Grid.toRows)
private def box27034_14_gram169_left : Option (Grid 12) := box27034_14_gram169_leftRows.map Grid.ofRows
private theorem box27034_14_gram169_left_eq : splitChild? row27034Orientation.signs box27034_14_gram169_run0 0 0 4 6 (-186760539307032) false = box27034_14_gram169_left := by decide +kernel

private def box27034_14_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram169_run0 0 0 4 6 (-186760539307032) true).map Grid.toRows)
private def box27034_14_gram169_right : Option (Grid 12) := box27034_14_gram169_rightRows.map Grid.ofRows
private theorem box27034_14_gram169_right_eq : splitChild? row27034Orientation.signs box27034_14_gram169_run0 0 0 4 6 (-186760539307032) true = box27034_14_gram169_right := by decide +kernel

private def box27034_14_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram169_left.bind (run row27034Orientation.signs 17 0x41b0b490b190b940b0949143906292b090b4b96493649063b49663949364b4606340))).map Grid.toRows)
private def box27034_14_gram170_run0 : Option (Grid 12) := box27034_14_gram170_run0Rows.map Grid.ofRows
private theorem box27034_14_gram170_run0_eq : (box27034_14_gram169_left.bind (run row27034Orientation.signs 17 0x41b0b490b190b940b0949143906292b090b4b96493649063b49663949364b4606340)) = box27034_14_gram170_run0 := by decide +kernel

private theorem box27034_14_gram170_run : box27034_14_gram169_left.bind (run row27034Orientation.signs 17 0x41b0b490b190b940b0949143906292b090b4b96493649063b49663949364b4606340) = box27034_14_gram170_run0 :=
  box27034_14_gram170_run0_eq

def box27034_14_gram170 : Tree 12 := .close 17 0x41b0b490b190b940b0949143906292b090b4b96493649063b49663949364b4606340
private theorem box27034_14_gram170_checked : box27034_14_gram170.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram169_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram170_run (by decide +kernel)

private def box27034_14_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram169_right.bind (run row27034Orientation.signs 5 0x429692b4b96442b0b460))).map Grid.toRows)
private def box27034_14_gram171_run0 : Option (Grid 12) := box27034_14_gram171_run0Rows.map Grid.ofRows
private theorem box27034_14_gram171_run0_eq : (box27034_14_gram169_right.bind (run row27034Orientation.signs 5 0x429692b4b96442b0b460)) = box27034_14_gram171_run0 := by decide +kernel

private theorem box27034_14_gram171_run : box27034_14_gram169_right.bind (run row27034Orientation.signs 5 0x429692b4b96442b0b460) = box27034_14_gram171_run0 :=
  box27034_14_gram171_run0_eq

def box27034_14_gram171 : Tree 12 := .close 5 0x429692b4b96442b0b460
private theorem box27034_14_gram171_checked : box27034_14_gram171.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram169_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram171_run (by decide +kernel)

def box27034_14_gram169 : Tree 12 := .split 1 0xb260 4 6 (-186760539307032) box27034_14_gram170 box27034_14_gram171
private theorem box27034_14_gram169_checked : box27034_14_gram169.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram165_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram169_run box27034_14_gram169_left_eq box27034_14_gram169_right_eq box27034_14_gram170_checked box27034_14_gram171_checked

def box27034_14_gram165 : Tree 12 := .split 1 0xb410 0 6 (96485009565133) box27034_14_gram166 box27034_14_gram169
private theorem box27034_14_gram165_checked : box27034_14_gram165.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram157_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram165_run box27034_14_gram165_left_eq box27034_14_gram165_right_eq box27034_14_gram166_checked box27034_14_gram169_checked

def box27034_14_gram157 : Tree 12 := .split 2 0xb4964260 0 11 (46717223721123) box27034_14_gram158 box27034_14_gram165
private theorem box27034_14_gram157_checked : box27034_14_gram157.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram156_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram157_run box27034_14_gram157_left_eq box27034_14_gram157_right_eq box27034_14_gram158_checked box27034_14_gram165_checked

private theorem box27034_14_gram172_run : box27034_14_gram156_right.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram156_right :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram156_right

private def box27034_14_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram156_right 0 0 0 11 (46717223721123) false).map Grid.toRows)
private def box27034_14_gram172_left : Option (Grid 12) := box27034_14_gram172_leftRows.map Grid.ofRows
private theorem box27034_14_gram172_left_eq : splitChild? row27034Orientation.signs box27034_14_gram156_right 0 0 0 11 (46717223721123) false = box27034_14_gram172_left := by decide +kernel

private def box27034_14_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram156_right 0 0 0 11 (46717223721123) true).map Grid.toRows)
private def box27034_14_gram172_right : Option (Grid 12) := box27034_14_gram172_rightRows.map Grid.ofRows
private theorem box27034_14_gram172_right_eq : splitChild? row27034Orientation.signs box27034_14_gram156_right 0 0 0 11 (46717223721123) true = box27034_14_gram172_right := by decide +kernel

private def box27034_14_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram172_left.bind (run row27034Orientation.signs 16 0x936463406350504165b054b0504154b0504154b0504154b050b1b340b140b460))).map Grid.toRows)
private def box27034_14_gram173_run0 : Option (Grid 12) := box27034_14_gram173_run0Rows.map Grid.ofRows
private theorem box27034_14_gram173_run0_eq : (box27034_14_gram172_left.bind (run row27034Orientation.signs 16 0x936463406350504165b054b0504154b0504154b0504154b050b1b340b140b460)) = box27034_14_gram173_run0 := by decide +kernel

private theorem box27034_14_gram173_run : box27034_14_gram172_left.bind (run row27034Orientation.signs 16 0x936463406350504165b054b0504154b0504154b0504154b050b1b340b140b460) = box27034_14_gram173_run0 :=
  box27034_14_gram173_run0_eq

private def box27034_14_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram173_run0 0 0 0 6 (96485009565133) false).map Grid.toRows)
private def box27034_14_gram173_left : Option (Grid 12) := box27034_14_gram173_leftRows.map Grid.ofRows
private theorem box27034_14_gram173_left_eq : splitChild? row27034Orientation.signs box27034_14_gram173_run0 0 0 0 6 (96485009565133) false = box27034_14_gram173_left := by decide +kernel

private def box27034_14_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram173_run0 0 0 0 6 (96485009565133) true).map Grid.toRows)
private def box27034_14_gram173_right : Option (Grid 12) := box27034_14_gram173_rightRows.map Grid.ofRows
private theorem box27034_14_gram173_right_eq : splitChild? row27034Orientation.signs box27034_14_gram173_run0 0 0 0 6 (96485009565133) true = box27034_14_gram173_right := by decide +kernel

private def box27034_14_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram173_left.bind (run row27034Orientation.signs 8 0x429692b3b96332b0b34042b0b460b260))).map Grid.toRows)
private def box27034_14_gram174_run0 : Option (Grid 12) := box27034_14_gram174_run0Rows.map Grid.ofRows
private theorem box27034_14_gram174_run0_eq : (box27034_14_gram173_left.bind (run row27034Orientation.signs 8 0x429692b3b96332b0b34042b0b460b260)) = box27034_14_gram174_run0 := by decide +kernel

private theorem box27034_14_gram174_run : box27034_14_gram173_left.bind (run row27034Orientation.signs 8 0x429692b3b96332b0b34042b0b460b260) = box27034_14_gram174_run0 :=
  box27034_14_gram174_run0_eq

def box27034_14_gram174 : Tree 12 := .close 8 0x429692b3b96332b0b34042b0b460b260
private theorem box27034_14_gram174_checked : box27034_14_gram174.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram173_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram174_run (by decide +kernel)

private def box27034_14_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram173_right.bind (run row27034Orientation.signs 9 0x60426420429692b3b96342b032b0b2606340))).map Grid.toRows)
private def box27034_14_gram175_run0 : Option (Grid 12) := box27034_14_gram175_run0Rows.map Grid.ofRows
private theorem box27034_14_gram175_run0_eq : (box27034_14_gram173_right.bind (run row27034Orientation.signs 9 0x60426420429692b3b96342b032b0b2606340)) = box27034_14_gram175_run0 := by decide +kernel

private theorem box27034_14_gram175_run : box27034_14_gram173_right.bind (run row27034Orientation.signs 9 0x60426420429692b3b96342b032b0b2606340) = box27034_14_gram175_run0 :=
  box27034_14_gram175_run0_eq

def box27034_14_gram175 : Tree 12 := .close 9 0x60426420429692b3b96342b032b0b2606340
private theorem box27034_14_gram175_checked : box27034_14_gram175.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram173_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram175_run (by decide +kernel)

def box27034_14_gram173 : Tree 12 := .split 16 0x936463406350504165b054b0504154b0504154b0504154b050b1b340b140b460 0 6 (96485009565133) box27034_14_gram174 box27034_14_gram175
private theorem box27034_14_gram173_checked : box27034_14_gram173.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram172_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram173_run box27034_14_gram173_left_eq box27034_14_gram173_right_eq box27034_14_gram174_checked box27034_14_gram175_checked

private def box27034_14_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram172_right.bind (run row27034Orientation.signs 10 0x936463406350504165b054b050b1b340b140b460))).map Grid.toRows)
private def box27034_14_gram176_run0 : Option (Grid 12) := box27034_14_gram176_run0Rows.map Grid.ofRows
private theorem box27034_14_gram176_run0_eq : (box27034_14_gram172_right.bind (run row27034Orientation.signs 10 0x936463406350504165b054b050b1b340b140b460)) = box27034_14_gram176_run0 := by decide +kernel

private theorem box27034_14_gram176_run : box27034_14_gram172_right.bind (run row27034Orientation.signs 10 0x936463406350504165b054b050b1b340b140b460) = box27034_14_gram176_run0 :=
  box27034_14_gram176_run0_eq

private def box27034_14_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram176_run0 0 0 0 6 (96485009565133) false).map Grid.toRows)
private def box27034_14_gram176_left : Option (Grid 12) := box27034_14_gram176_leftRows.map Grid.ofRows
private theorem box27034_14_gram176_left_eq : splitChild? row27034Orientation.signs box27034_14_gram176_run0 0 0 0 6 (96485009565133) false = box27034_14_gram176_left := by decide +kernel

private def box27034_14_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram176_run0 0 0 0 6 (96485009565133) true).map Grid.toRows)
private def box27034_14_gram176_right : Option (Grid 12) := box27034_14_gram176_rightRows.map Grid.ofRows
private theorem box27034_14_gram176_right_eq : splitChild? row27034Orientation.signs box27034_14_gram176_run0 0 0 0 6 (96485009565133) true = box27034_14_gram176_right := by decide +kernel

private def box27034_14_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram176_left.bind (run row27034Orientation.signs 9 0x429692b3b96364b042b032b0b460b2606340))).map Grid.toRows)
private def box27034_14_gram177_run0 : Option (Grid 12) := box27034_14_gram177_run0Rows.map Grid.ofRows
private theorem box27034_14_gram177_run0_eq : (box27034_14_gram176_left.bind (run row27034Orientation.signs 9 0x429692b3b96364b042b032b0b460b2606340)) = box27034_14_gram177_run0 := by decide +kernel

private theorem box27034_14_gram177_run : box27034_14_gram176_left.bind (run row27034Orientation.signs 9 0x429692b3b96364b042b032b0b460b2606340) = box27034_14_gram177_run0 :=
  box27034_14_gram177_run0_eq

def box27034_14_gram177 : Tree 12 := .close 9 0x429692b3b96364b042b032b0b460b2606340
private theorem box27034_14_gram177_checked : box27034_14_gram177.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram176_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram177_run (by decide +kernel)

private def box27034_14_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram176_right.bind (run row27034Orientation.signs 7 0x429692b3b96342b032b0b2606340))).map Grid.toRows)
private def box27034_14_gram178_run0 : Option (Grid 12) := box27034_14_gram178_run0Rows.map Grid.ofRows
private theorem box27034_14_gram178_run0_eq : (box27034_14_gram176_right.bind (run row27034Orientation.signs 7 0x429692b3b96342b032b0b2606340)) = box27034_14_gram178_run0 := by decide +kernel

private theorem box27034_14_gram178_run : box27034_14_gram176_right.bind (run row27034Orientation.signs 7 0x429692b3b96342b032b0b2606340) = box27034_14_gram178_run0 :=
  box27034_14_gram178_run0_eq

def box27034_14_gram178 : Tree 12 := .close 7 0x429692b3b96342b032b0b2606340
private theorem box27034_14_gram178_checked : box27034_14_gram178.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram176_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram178_run (by decide +kernel)

def box27034_14_gram176 : Tree 12 := .split 10 0x936463406350504165b054b050b1b340b140b460 0 6 (96485009565133) box27034_14_gram177 box27034_14_gram178
private theorem box27034_14_gram176_checked : box27034_14_gram176.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram172_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram176_run box27034_14_gram176_left_eq box27034_14_gram176_right_eq box27034_14_gram177_checked box27034_14_gram178_checked

def box27034_14_gram172 : Tree 12 := .split 0 0x0 0 11 (46717223721123) box27034_14_gram173 box27034_14_gram176
private theorem box27034_14_gram172_checked : box27034_14_gram172.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram156_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram172_run box27034_14_gram172_left_eq box27034_14_gram172_right_eq box27034_14_gram173_checked box27034_14_gram176_checked

def box27034_14_gram156 : Tree 12 := .split 0 0x0 4 6 (-164191656871557) box27034_14_gram157 box27034_14_gram172
private theorem box27034_14_gram156_checked : box27034_14_gram156.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram152_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram156_run box27034_14_gram156_left_eq box27034_14_gram156_right_eq box27034_14_gram157_checked box27034_14_gram172_checked

def box27034_14_gram152 : Tree 12 := .split 1 0xb410 0 6 (73916127129659) box27034_14_gram153 box27034_14_gram156
private theorem box27034_14_gram152_checked : box27034_14_gram152.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram151_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram152_run box27034_14_gram152_left_eq box27034_14_gram152_right_eq box27034_14_gram153_checked box27034_14_gram156_checked

private theorem box27034_14_gram179_run : box27034_14_gram151_right.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram151_right :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram151_right

private def box27034_14_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram151_right 0 0 0 6 (73916127129659) false).map Grid.toRows)
private def box27034_14_gram179_left : Option (Grid 12) := box27034_14_gram179_leftRows.map Grid.ofRows
private theorem box27034_14_gram179_left_eq : splitChild? row27034Orientation.signs box27034_14_gram151_right 0 0 0 6 (73916127129659) false = box27034_14_gram179_left := by decide +kernel

private def box27034_14_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram151_right 0 0 0 6 (73916127129659) true).map Grid.toRows)
private def box27034_14_gram179_right : Option (Grid 12) := box27034_14_gram179_rightRows.map Grid.ofRows
private theorem box27034_14_gram179_right_eq : splitChild? row27034Orientation.signs box27034_14_gram151_right 0 0 0 6 (73916127129659) true = box27034_14_gram179_right := by decide +kernel

private theorem box27034_14_gram180_run : box27034_14_gram179_left.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram179_left :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram179_left

private def box27034_14_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram179_left 0 0 4 6 (-164191656871557) false).map Grid.toRows)
private def box27034_14_gram180_left : Option (Grid 12) := box27034_14_gram180_leftRows.map Grid.ofRows
private theorem box27034_14_gram180_left_eq : splitChild? row27034Orientation.signs box27034_14_gram179_left 0 0 4 6 (-164191656871557) false = box27034_14_gram180_left := by decide +kernel

private def box27034_14_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram179_left 0 0 4 6 (-164191656871557) true).map Grid.toRows)
private def box27034_14_gram180_right : Option (Grid 12) := box27034_14_gram180_rightRows.map Grid.ofRows
private theorem box27034_14_gram180_right_eq : splitChild? row27034Orientation.signs box27034_14_gram179_left 0 0 4 6 (-164191656871557) true = box27034_14_gram180_right := by decide +kernel

private def box27034_14_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram180_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_14_gram181_run0 : Option (Grid 12) := box27034_14_gram181_run0Rows.map Grid.ofRows
private theorem box27034_14_gram181_run0_eq : (box27034_14_gram180_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_14_gram181_run0 := by decide +kernel

private theorem box27034_14_gram181_run : box27034_14_gram180_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_14_gram181_run0 :=
  box27034_14_gram181_run0_eq

private def box27034_14_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram181_run0 0 0 0 11 (93177851727232) false).map Grid.toRows)
private def box27034_14_gram181_left : Option (Grid 12) := box27034_14_gram181_leftRows.map Grid.ofRows
private theorem box27034_14_gram181_left_eq : splitChild? row27034Orientation.signs box27034_14_gram181_run0 0 0 0 11 (93177851727232) false = box27034_14_gram181_left := by decide +kernel

private def box27034_14_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram181_run0 0 0 0 11 (93177851727232) true).map Grid.toRows)
private def box27034_14_gram181_right : Option (Grid 12) := box27034_14_gram181_rightRows.map Grid.ofRows
private theorem box27034_14_gram181_right_eq : splitChild? row27034Orientation.signs box27034_14_gram181_run0 0 0 0 11 (93177851727232) true = box27034_14_gram181_right := by decide +kernel

private def box27034_14_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram181_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_14_gram182_run0 : Option (Grid 12) := box27034_14_gram182_run0Rows.map Grid.ofRows
private theorem box27034_14_gram182_run0_eq : (box27034_14_gram181_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_14_gram182_run0 := by decide +kernel

private theorem box27034_14_gram182_run : box27034_14_gram181_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_14_gram182_run0 :=
  box27034_14_gram182_run0_eq

private def box27034_14_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram182_run0 0 0 0 6 (51347244694184) false).map Grid.toRows)
private def box27034_14_gram182_left : Option (Grid 12) := box27034_14_gram182_leftRows.map Grid.ofRows
private theorem box27034_14_gram182_left_eq : splitChild? row27034Orientation.signs box27034_14_gram182_run0 0 0 0 6 (51347244694184) false = box27034_14_gram182_left := by decide +kernel

private def box27034_14_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram182_run0 0 0 0 6 (51347244694184) true).map Grid.toRows)
private def box27034_14_gram182_right : Option (Grid 12) := box27034_14_gram182_rightRows.map Grid.ofRows
private theorem box27034_14_gram182_right_eq : splitChild? row27034Orientation.signs box27034_14_gram182_run0 0 0 0 6 (51347244694184) true = box27034_14_gram182_right := by decide +kernel

private def box27034_14_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram182_left.bind (run row27034Orientation.signs 3 0xb49664b0b460))).map Grid.toRows)
private def box27034_14_gram183_run0 : Option (Grid 12) := box27034_14_gram183_run0Rows.map Grid.ofRows
private theorem box27034_14_gram183_run0_eq : (box27034_14_gram182_left.bind (run row27034Orientation.signs 3 0xb49664b0b460)) = box27034_14_gram183_run0 := by decide +kernel

private theorem box27034_14_gram183_run : box27034_14_gram182_left.bind (run row27034Orientation.signs 3 0xb49664b0b460) = box27034_14_gram183_run0 :=
  box27034_14_gram183_run0_eq

def box27034_14_gram183 : Tree 12 := .close 3 0xb49664b0b460
private theorem box27034_14_gram183_checked : box27034_14_gram183.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram182_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram183_run (by decide +kernel)

private def box27034_14_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram182_right.bind (run row27034Orientation.signs 6 0xb06464b9b496b96464b0b460))).map Grid.toRows)
private def box27034_14_gram184_run0 : Option (Grid 12) := box27034_14_gram184_run0Rows.map Grid.ofRows
private theorem box27034_14_gram184_run0_eq : (box27034_14_gram182_right.bind (run row27034Orientation.signs 6 0xb06464b9b496b96464b0b460)) = box27034_14_gram184_run0 := by decide +kernel

private theorem box27034_14_gram184_run : box27034_14_gram182_right.bind (run row27034Orientation.signs 6 0xb06464b9b496b96464b0b460) = box27034_14_gram184_run0 :=
  box27034_14_gram184_run0_eq

def box27034_14_gram184 : Tree 12 := .close 6 0xb06464b9b496b96464b0b460
private theorem box27034_14_gram184_checked : box27034_14_gram184.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram182_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram184_run (by decide +kernel)

def box27034_14_gram182 : Tree 12 := .split 1 0xb410 0 6 (51347244694184) box27034_14_gram183 box27034_14_gram184
private theorem box27034_14_gram182_checked : box27034_14_gram182.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram181_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram182_run box27034_14_gram182_left_eq box27034_14_gram182_right_eq box27034_14_gram183_checked box27034_14_gram184_checked

private def box27034_14_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram181_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_14_gram185_run0 : Option (Grid 12) := box27034_14_gram185_run0Rows.map Grid.ofRows
private theorem box27034_14_gram185_run0_eq : (box27034_14_gram181_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_14_gram185_run0 := by decide +kernel

private theorem box27034_14_gram185_run : box27034_14_gram181_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_14_gram185_run0 :=
  box27034_14_gram185_run0_eq

private def box27034_14_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram185_run0 0 0 0 6 (51347244694184) false).map Grid.toRows)
private def box27034_14_gram185_left : Option (Grid 12) := box27034_14_gram185_leftRows.map Grid.ofRows
private theorem box27034_14_gram185_left_eq : splitChild? row27034Orientation.signs box27034_14_gram185_run0 0 0 0 6 (51347244694184) false = box27034_14_gram185_left := by decide +kernel

private def box27034_14_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram185_run0 0 0 0 6 (51347244694184) true).map Grid.toRows)
private def box27034_14_gram185_right : Option (Grid 12) := box27034_14_gram185_rightRows.map Grid.ofRows
private theorem box27034_14_gram185_right_eq : splitChild? row27034Orientation.signs box27034_14_gram185_run0 0 0 0 6 (51347244694184) true = box27034_14_gram185_right := by decide +kernel

private theorem box27034_14_gram186_run : box27034_14_gram185_left.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram185_left :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram185_left

private def box27034_14_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram185_left 0 0 4 6 (-186760539307032) false).map Grid.toRows)
private def box27034_14_gram186_left : Option (Grid 12) := box27034_14_gram186_leftRows.map Grid.ofRows
private theorem box27034_14_gram186_left_eq : splitChild? row27034Orientation.signs box27034_14_gram185_left 0 0 4 6 (-186760539307032) false = box27034_14_gram186_left := by decide +kernel

private def box27034_14_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram185_left 0 0 4 6 (-186760539307032) true).map Grid.toRows)
private def box27034_14_gram186_right : Option (Grid 12) := box27034_14_gram186_rightRows.map Grid.ofRows
private theorem box27034_14_gram186_right_eq : splitChild? row27034Orientation.signs box27034_14_gram185_left 0 0 4 6 (-186760539307032) true = box27034_14_gram186_right := by decide +kernel

private def box27034_14_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram186_left.bind (run row27034Orientation.signs 3 0x64b0b460b496))).map Grid.toRows)
private def box27034_14_gram187_run0 : Option (Grid 12) := box27034_14_gram187_run0Rows.map Grid.ofRows
private theorem box27034_14_gram187_run0_eq : (box27034_14_gram186_left.bind (run row27034Orientation.signs 3 0x64b0b460b496)) = box27034_14_gram187_run0 := by decide +kernel

private theorem box27034_14_gram187_run : box27034_14_gram186_left.bind (run row27034Orientation.signs 3 0x64b0b460b496) = box27034_14_gram187_run0 :=
  box27034_14_gram187_run0_eq

def box27034_14_gram187 : Tree 12 := .close 3 0x64b0b460b496
private theorem box27034_14_gram187_checked : box27034_14_gram187.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram186_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram187_run (by decide +kernel)

private def box27034_14_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram186_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_14_gram188_run0 : Option (Grid 12) := box27034_14_gram188_run0Rows.map Grid.ofRows
private theorem box27034_14_gram188_run0_eq : (box27034_14_gram186_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_14_gram188_run0 := by decide +kernel

private theorem box27034_14_gram188_run : box27034_14_gram186_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_14_gram188_run0 :=
  box27034_14_gram188_run0_eq

def box27034_14_gram188 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_14_gram188_checked : box27034_14_gram188.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram186_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram188_run (by decide +kernel)

def box27034_14_gram186 : Tree 12 := .split 0 0x0 4 6 (-186760539307032) box27034_14_gram187 box27034_14_gram188
private theorem box27034_14_gram186_checked : box27034_14_gram186.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram185_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram186_run box27034_14_gram186_left_eq box27034_14_gram186_right_eq box27034_14_gram187_checked box27034_14_gram188_checked

private theorem box27034_14_gram189_run : box27034_14_gram185_right.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram185_right :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram185_right

private def box27034_14_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram185_right 0 0 4 6 (-186760539307032) false).map Grid.toRows)
private def box27034_14_gram189_left : Option (Grid 12) := box27034_14_gram189_leftRows.map Grid.ofRows
private theorem box27034_14_gram189_left_eq : splitChild? row27034Orientation.signs box27034_14_gram185_right 0 0 4 6 (-186760539307032) false = box27034_14_gram189_left := by decide +kernel

private def box27034_14_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram185_right 0 0 4 6 (-186760539307032) true).map Grid.toRows)
private def box27034_14_gram189_right : Option (Grid 12) := box27034_14_gram189_rightRows.map Grid.ofRows
private theorem box27034_14_gram189_right_eq : splitChild? row27034Orientation.signs box27034_14_gram185_right 0 0 4 6 (-186760539307032) true = box27034_14_gram189_right := by decide +kernel

private def box27034_14_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram189_left.bind (run row27034Orientation.signs 3 0xb041b460b496))).map Grid.toRows)
private def box27034_14_gram190_run0 : Option (Grid 12) := box27034_14_gram190_run0Rows.map Grid.ofRows
private theorem box27034_14_gram190_run0_eq : (box27034_14_gram189_left.bind (run row27034Orientation.signs 3 0xb041b460b496)) = box27034_14_gram190_run0 := by decide +kernel

private theorem box27034_14_gram190_run : box27034_14_gram189_left.bind (run row27034Orientation.signs 3 0xb041b460b496) = box27034_14_gram190_run0 :=
  box27034_14_gram190_run0_eq

def box27034_14_gram190 : Tree 12 := .close 3 0xb041b460b496
private theorem box27034_14_gram190_checked : box27034_14_gram190.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram189_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram190_run (by decide +kernel)

private def box27034_14_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram189_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_14_gram191_run0 : Option (Grid 12) := box27034_14_gram191_run0Rows.map Grid.ofRows
private theorem box27034_14_gram191_run0_eq : (box27034_14_gram189_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_14_gram191_run0 := by decide +kernel

private theorem box27034_14_gram191_run : box27034_14_gram189_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_14_gram191_run0 :=
  box27034_14_gram191_run0_eq

def box27034_14_gram191 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_14_gram191_checked : box27034_14_gram191.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram189_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram191_run (by decide +kernel)

def box27034_14_gram189 : Tree 12 := .split 0 0x0 4 6 (-186760539307032) box27034_14_gram190 box27034_14_gram191
private theorem box27034_14_gram189_checked : box27034_14_gram189.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram185_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram189_run box27034_14_gram189_left_eq box27034_14_gram189_right_eq box27034_14_gram190_checked box27034_14_gram191_checked

def box27034_14_gram185 : Tree 12 := .split 1 0xb410 0 6 (51347244694184) box27034_14_gram186 box27034_14_gram189
private theorem box27034_14_gram185_checked : box27034_14_gram185.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram181_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram185_run box27034_14_gram185_left_eq box27034_14_gram185_right_eq box27034_14_gram186_checked box27034_14_gram189_checked

def box27034_14_gram181 : Tree 12 := .split 1 0xb496 0 11 (93177851727232) box27034_14_gram182 box27034_14_gram185
private theorem box27034_14_gram181_checked : box27034_14_gram181.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram180_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram181_run box27034_14_gram181_left_eq box27034_14_gram181_right_eq box27034_14_gram182_checked box27034_14_gram185_checked

private theorem box27034_14_gram192_run : box27034_14_gram180_right.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram180_right :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram180_right

private def box27034_14_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram180_right 0 0 0 11 (93177851727232) false).map Grid.toRows)
private def box27034_14_gram192_left : Option (Grid 12) := box27034_14_gram192_leftRows.map Grid.ofRows
private theorem box27034_14_gram192_left_eq : splitChild? row27034Orientation.signs box27034_14_gram180_right 0 0 0 11 (93177851727232) false = box27034_14_gram192_left := by decide +kernel

private def box27034_14_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram180_right 0 0 0 11 (93177851727232) true).map Grid.toRows)
private def box27034_14_gram192_right : Option (Grid 12) := box27034_14_gram192_rightRows.map Grid.ofRows
private theorem box27034_14_gram192_right_eq : splitChild? row27034Orientation.signs box27034_14_gram180_right 0 0 0 11 (93177851727232) true = box27034_14_gram192_right := by decide +kernel

private def box27034_14_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram192_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_14_gram193_run0 : Option (Grid 12) := box27034_14_gram193_run0Rows.map Grid.ofRows
private theorem box27034_14_gram193_run0_eq : (box27034_14_gram192_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_14_gram193_run0 := by decide +kernel

private theorem box27034_14_gram193_run : box27034_14_gram192_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_14_gram193_run0 :=
  box27034_14_gram193_run0_eq

private def box27034_14_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram193_run0 0 0 0 6 (51347244694184) false).map Grid.toRows)
private def box27034_14_gram193_left : Option (Grid 12) := box27034_14_gram193_leftRows.map Grid.ofRows
private theorem box27034_14_gram193_left_eq : splitChild? row27034Orientation.signs box27034_14_gram193_run0 0 0 0 6 (51347244694184) false = box27034_14_gram193_left := by decide +kernel

private def box27034_14_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram193_run0 0 0 0 6 (51347244694184) true).map Grid.toRows)
private def box27034_14_gram193_right : Option (Grid 12) := box27034_14_gram193_rightRows.map Grid.ofRows
private theorem box27034_14_gram193_right_eq : splitChild? row27034Orientation.signs box27034_14_gram193_run0 0 0 0 6 (51347244694184) true = box27034_14_gram193_right := by decide +kernel

private def box27034_14_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram193_left.bind (run row27034Orientation.signs 3 0xb49664b0b460))).map Grid.toRows)
private def box27034_14_gram194_run0 : Option (Grid 12) := box27034_14_gram194_run0Rows.map Grid.ofRows
private theorem box27034_14_gram194_run0_eq : (box27034_14_gram193_left.bind (run row27034Orientation.signs 3 0xb49664b0b460)) = box27034_14_gram194_run0 := by decide +kernel

private theorem box27034_14_gram194_run : box27034_14_gram193_left.bind (run row27034Orientation.signs 3 0xb49664b0b460) = box27034_14_gram194_run0 :=
  box27034_14_gram194_run0_eq

def box27034_14_gram194 : Tree 12 := .close 3 0xb49664b0b460
private theorem box27034_14_gram194_checked : box27034_14_gram194.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram193_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram194_run (by decide +kernel)

private def box27034_14_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram193_right.bind (run row27034Orientation.signs 4 0x40b6b49664b0b460))).map Grid.toRows)
private def box27034_14_gram195_run0 : Option (Grid 12) := box27034_14_gram195_run0Rows.map Grid.ofRows
private theorem box27034_14_gram195_run0_eq : (box27034_14_gram193_right.bind (run row27034Orientation.signs 4 0x40b6b49664b0b460)) = box27034_14_gram195_run0 := by decide +kernel

private theorem box27034_14_gram195_run : box27034_14_gram193_right.bind (run row27034Orientation.signs 4 0x40b6b49664b0b460) = box27034_14_gram195_run0 :=
  box27034_14_gram195_run0_eq

def box27034_14_gram195 : Tree 12 := .close 4 0x40b6b49664b0b460
private theorem box27034_14_gram195_checked : box27034_14_gram195.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram193_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram195_run (by decide +kernel)

def box27034_14_gram193 : Tree 12 := .split 1 0xb410 0 6 (51347244694184) box27034_14_gram194 box27034_14_gram195
private theorem box27034_14_gram193_checked : box27034_14_gram193.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram192_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram193_run box27034_14_gram193_left_eq box27034_14_gram193_right_eq box27034_14_gram194_checked box27034_14_gram195_checked

private def box27034_14_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram192_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_14_gram196_run0 : Option (Grid 12) := box27034_14_gram196_run0Rows.map Grid.ofRows
private theorem box27034_14_gram196_run0_eq : (box27034_14_gram192_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_14_gram196_run0 := by decide +kernel

private theorem box27034_14_gram196_run : box27034_14_gram192_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_14_gram196_run0 :=
  box27034_14_gram196_run0_eq

private def box27034_14_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram196_run0 0 0 0 6 (51347244694184) false).map Grid.toRows)
private def box27034_14_gram196_left : Option (Grid 12) := box27034_14_gram196_leftRows.map Grid.ofRows
private theorem box27034_14_gram196_left_eq : splitChild? row27034Orientation.signs box27034_14_gram196_run0 0 0 0 6 (51347244694184) false = box27034_14_gram196_left := by decide +kernel

private def box27034_14_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram196_run0 0 0 0 6 (51347244694184) true).map Grid.toRows)
private def box27034_14_gram196_right : Option (Grid 12) := box27034_14_gram196_rightRows.map Grid.ofRows
private theorem box27034_14_gram196_right_eq : splitChild? row27034Orientation.signs box27034_14_gram196_run0 0 0 0 6 (51347244694184) true = box27034_14_gram196_right := by decide +kernel

private theorem box27034_14_gram197_run : box27034_14_gram196_left.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram196_left :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram196_left

private def box27034_14_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram196_left 0 0 4 6 (-141622774436083) false).map Grid.toRows)
private def box27034_14_gram197_left : Option (Grid 12) := box27034_14_gram197_leftRows.map Grid.ofRows
private theorem box27034_14_gram197_left_eq : splitChild? row27034Orientation.signs box27034_14_gram196_left 0 0 4 6 (-141622774436083) false = box27034_14_gram197_left := by decide +kernel

private def box27034_14_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram196_left 0 0 4 6 (-141622774436083) true).map Grid.toRows)
private def box27034_14_gram197_right : Option (Grid 12) := box27034_14_gram197_rightRows.map Grid.ofRows
private theorem box27034_14_gram197_right_eq : splitChild? row27034Orientation.signs box27034_14_gram196_left 0 0 4 6 (-141622774436083) true = box27034_14_gram197_right := by decide +kernel

private def box27034_14_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram197_left.bind (run row27034Orientation.signs 3 0x64b0b460b496))).map Grid.toRows)
private def box27034_14_gram198_run0 : Option (Grid 12) := box27034_14_gram198_run0Rows.map Grid.ofRows
private theorem box27034_14_gram198_run0_eq : (box27034_14_gram197_left.bind (run row27034Orientation.signs 3 0x64b0b460b496)) = box27034_14_gram198_run0 := by decide +kernel

private theorem box27034_14_gram198_run : box27034_14_gram197_left.bind (run row27034Orientation.signs 3 0x64b0b460b496) = box27034_14_gram198_run0 :=
  box27034_14_gram198_run0_eq

def box27034_14_gram198 : Tree 12 := .close 3 0x64b0b460b496
private theorem box27034_14_gram198_checked : box27034_14_gram198.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram197_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram198_run (by decide +kernel)

private def box27034_14_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram197_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_14_gram199_run0 : Option (Grid 12) := box27034_14_gram199_run0Rows.map Grid.ofRows
private theorem box27034_14_gram199_run0_eq : (box27034_14_gram197_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_14_gram199_run0 := by decide +kernel

private theorem box27034_14_gram199_run : box27034_14_gram197_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_14_gram199_run0 :=
  box27034_14_gram199_run0_eq

def box27034_14_gram199 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_14_gram199_checked : box27034_14_gram199.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram197_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram199_run (by decide +kernel)

def box27034_14_gram197 : Tree 12 := .split 0 0x0 4 6 (-141622774436083) box27034_14_gram198 box27034_14_gram199
private theorem box27034_14_gram197_checked : box27034_14_gram197.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram196_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram197_run box27034_14_gram197_left_eq box27034_14_gram197_right_eq box27034_14_gram198_checked box27034_14_gram199_checked

private theorem box27034_14_gram200_run : box27034_14_gram196_right.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram196_right :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram196_right

private def box27034_14_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram196_right 0 0 4 6 (-141622774436083) false).map Grid.toRows)
private def box27034_14_gram200_left : Option (Grid 12) := box27034_14_gram200_leftRows.map Grid.ofRows
private theorem box27034_14_gram200_left_eq : splitChild? row27034Orientation.signs box27034_14_gram196_right 0 0 4 6 (-141622774436083) false = box27034_14_gram200_left := by decide +kernel

private def box27034_14_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram196_right 0 0 4 6 (-141622774436083) true).map Grid.toRows)
private def box27034_14_gram200_right : Option (Grid 12) := box27034_14_gram200_rightRows.map Grid.ofRows
private theorem box27034_14_gram200_right_eq : splitChild? row27034Orientation.signs box27034_14_gram196_right 0 0 4 6 (-141622774436083) true = box27034_14_gram200_right := by decide +kernel

private def box27034_14_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram200_left.bind (run row27034Orientation.signs 3 0x64b0b460b496))).map Grid.toRows)
private def box27034_14_gram201_run0 : Option (Grid 12) := box27034_14_gram201_run0Rows.map Grid.ofRows
private theorem box27034_14_gram201_run0_eq : (box27034_14_gram200_left.bind (run row27034Orientation.signs 3 0x64b0b460b496)) = box27034_14_gram201_run0 := by decide +kernel

private theorem box27034_14_gram201_run : box27034_14_gram200_left.bind (run row27034Orientation.signs 3 0x64b0b460b496) = box27034_14_gram201_run0 :=
  box27034_14_gram201_run0_eq

def box27034_14_gram201 : Tree 12 := .close 3 0x64b0b460b496
private theorem box27034_14_gram201_checked : box27034_14_gram201.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram200_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram201_run (by decide +kernel)

private def box27034_14_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram200_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_14_gram202_run0 : Option (Grid 12) := box27034_14_gram202_run0Rows.map Grid.ofRows
private theorem box27034_14_gram202_run0_eq : (box27034_14_gram200_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_14_gram202_run0 := by decide +kernel

private theorem box27034_14_gram202_run : box27034_14_gram200_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_14_gram202_run0 :=
  box27034_14_gram202_run0_eq

def box27034_14_gram202 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_14_gram202_checked : box27034_14_gram202.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram200_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram202_run (by decide +kernel)

def box27034_14_gram200 : Tree 12 := .split 0 0x0 4 6 (-141622774436083) box27034_14_gram201 box27034_14_gram202
private theorem box27034_14_gram200_checked : box27034_14_gram200.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram196_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram200_run box27034_14_gram200_left_eq box27034_14_gram200_right_eq box27034_14_gram201_checked box27034_14_gram202_checked

def box27034_14_gram196 : Tree 12 := .split 1 0xb410 0 6 (51347244694184) box27034_14_gram197 box27034_14_gram200
private theorem box27034_14_gram196_checked : box27034_14_gram196.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram192_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram196_run box27034_14_gram196_left_eq box27034_14_gram196_right_eq box27034_14_gram197_checked box27034_14_gram200_checked

def box27034_14_gram192 : Tree 12 := .split 0 0x0 0 11 (93177851727232) box27034_14_gram193 box27034_14_gram196
private theorem box27034_14_gram192_checked : box27034_14_gram192.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram180_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram192_run box27034_14_gram192_left_eq box27034_14_gram192_right_eq box27034_14_gram193_checked box27034_14_gram196_checked

def box27034_14_gram180 : Tree 12 := .split 0 0x0 4 6 (-164191656871557) box27034_14_gram181 box27034_14_gram192
private theorem box27034_14_gram180_checked : box27034_14_gram180.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram179_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram180_run box27034_14_gram180_left_eq box27034_14_gram180_right_eq box27034_14_gram181_checked box27034_14_gram192_checked

private theorem box27034_14_gram203_run : box27034_14_gram179_right.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram179_right :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram179_right

private def box27034_14_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram179_right 0 0 4 6 (-164191656871557) false).map Grid.toRows)
private def box27034_14_gram203_left : Option (Grid 12) := box27034_14_gram203_leftRows.map Grid.ofRows
private theorem box27034_14_gram203_left_eq : splitChild? row27034Orientation.signs box27034_14_gram179_right 0 0 4 6 (-164191656871557) false = box27034_14_gram203_left := by decide +kernel

private def box27034_14_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram179_right 0 0 4 6 (-164191656871557) true).map Grid.toRows)
private def box27034_14_gram203_right : Option (Grid 12) := box27034_14_gram203_rightRows.map Grid.ofRows
private theorem box27034_14_gram203_right_eq : splitChild? row27034Orientation.signs box27034_14_gram179_right 0 0 4 6 (-164191656871557) true = box27034_14_gram203_right := by decide +kernel

private def box27034_14_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram203_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_14_gram204_run0 : Option (Grid 12) := box27034_14_gram204_run0Rows.map Grid.ofRows
private theorem box27034_14_gram204_run0_eq : (box27034_14_gram203_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_14_gram204_run0 := by decide +kernel

private theorem box27034_14_gram204_run : box27034_14_gram203_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_14_gram204_run0 :=
  box27034_14_gram204_run0_eq

private def box27034_14_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram204_run0 0 0 0 11 (93177851727232) false).map Grid.toRows)
private def box27034_14_gram204_left : Option (Grid 12) := box27034_14_gram204_leftRows.map Grid.ofRows
private theorem box27034_14_gram204_left_eq : splitChild? row27034Orientation.signs box27034_14_gram204_run0 0 0 0 11 (93177851727232) false = box27034_14_gram204_left := by decide +kernel

private def box27034_14_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram204_run0 0 0 0 11 (93177851727232) true).map Grid.toRows)
private def box27034_14_gram204_right : Option (Grid 12) := box27034_14_gram204_rightRows.map Grid.ofRows
private theorem box27034_14_gram204_right_eq : splitChild? row27034Orientation.signs box27034_14_gram204_run0 0 0 0 11 (93177851727232) true = box27034_14_gram204_right := by decide +kernel

private def box27034_14_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram204_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_14_gram205_run0 : Option (Grid 12) := box27034_14_gram205_run0Rows.map Grid.ofRows
private theorem box27034_14_gram205_run0_eq : (box27034_14_gram204_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_14_gram205_run0 := by decide +kernel

private theorem box27034_14_gram205_run : box27034_14_gram204_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_14_gram205_run0 :=
  box27034_14_gram205_run0_eq

private def box27034_14_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram205_run0 0 0 0 6 (96485009565133) false).map Grid.toRows)
private def box27034_14_gram205_left : Option (Grid 12) := box27034_14_gram205_leftRows.map Grid.ofRows
private theorem box27034_14_gram205_left_eq : splitChild? row27034Orientation.signs box27034_14_gram205_run0 0 0 0 6 (96485009565133) false = box27034_14_gram205_left := by decide +kernel

private def box27034_14_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram205_run0 0 0 0 6 (96485009565133) true).map Grid.toRows)
private def box27034_14_gram205_right : Option (Grid 12) := box27034_14_gram205_rightRows.map Grid.ofRows
private theorem box27034_14_gram205_right_eq : splitChild? row27034Orientation.signs box27034_14_gram205_run0 0 0 0 6 (96485009565133) true = box27034_14_gram205_right := by decide +kernel

private def box27034_14_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram205_left.bind (run row27034Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box27034_14_gram206_run0 : Option (Grid 12) := box27034_14_gram206_run0Rows.map Grid.ofRows
private theorem box27034_14_gram206_run0_eq : (box27034_14_gram205_left.bind (run row27034Orientation.signs 1 0x90b6)) = box27034_14_gram206_run0 := by decide +kernel

private theorem box27034_14_gram206_run : box27034_14_gram205_left.bind (run row27034Orientation.signs 1 0x90b6) = box27034_14_gram206_run0 :=
  box27034_14_gram206_run0_eq

private def box27034_14_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram206_run0 0 0 4 6 (-186760539307032) false).map Grid.toRows)
private def box27034_14_gram206_left : Option (Grid 12) := box27034_14_gram206_leftRows.map Grid.ofRows
private theorem box27034_14_gram206_left_eq : splitChild? row27034Orientation.signs box27034_14_gram206_run0 0 0 4 6 (-186760539307032) false = box27034_14_gram206_left := by decide +kernel

private def box27034_14_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram206_run0 0 0 4 6 (-186760539307032) true).map Grid.toRows)
private def box27034_14_gram206_right : Option (Grid 12) := box27034_14_gram206_rightRows.map Grid.ofRows
private theorem box27034_14_gram206_right_eq : splitChild? row27034Orientation.signs box27034_14_gram206_run0 0 0 4 6 (-186760539307032) true = box27034_14_gram206_right := by decide +kernel

private def box27034_14_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram206_left.bind (run row27034Orientation.signs 6 0xb964b94090b6b496b964b460))).map Grid.toRows)
private def box27034_14_gram207_run0 : Option (Grid 12) := box27034_14_gram207_run0Rows.map Grid.ofRows
private theorem box27034_14_gram207_run0_eq : (box27034_14_gram206_left.bind (run row27034Orientation.signs 6 0xb964b94090b6b496b964b460)) = box27034_14_gram207_run0 := by decide +kernel

private theorem box27034_14_gram207_run : box27034_14_gram206_left.bind (run row27034Orientation.signs 6 0xb964b94090b6b496b964b460) = box27034_14_gram207_run0 :=
  box27034_14_gram207_run0_eq

def box27034_14_gram207 : Tree 12 := .close 6 0xb964b94090b6b496b964b460
private theorem box27034_14_gram207_checked : box27034_14_gram207.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram206_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram207_run (by decide +kernel)

private def box27034_14_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram206_right.bind (run row27034Orientation.signs 3 0xb094b964b460))).map Grid.toRows)
private def box27034_14_gram208_run0 : Option (Grid 12) := box27034_14_gram208_run0Rows.map Grid.ofRows
private theorem box27034_14_gram208_run0_eq : (box27034_14_gram206_right.bind (run row27034Orientation.signs 3 0xb094b964b460)) = box27034_14_gram208_run0 := by decide +kernel

private theorem box27034_14_gram208_run : box27034_14_gram206_right.bind (run row27034Orientation.signs 3 0xb094b964b460) = box27034_14_gram208_run0 :=
  box27034_14_gram208_run0_eq

def box27034_14_gram208 : Tree 12 := .close 3 0xb094b964b460
private theorem box27034_14_gram208_checked : box27034_14_gram208.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram206_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram208_run (by decide +kernel)

def box27034_14_gram206 : Tree 12 := .split 1 0x90b6 4 6 (-186760539307032) box27034_14_gram207 box27034_14_gram208
private theorem box27034_14_gram206_checked : box27034_14_gram206.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram205_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram206_run box27034_14_gram206_left_eq box27034_14_gram206_right_eq box27034_14_gram207_checked box27034_14_gram208_checked

private def box27034_14_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram205_right.bind (run row27034Orientation.signs 2 0x90b6b260))).map Grid.toRows)
private def box27034_14_gram209_run0 : Option (Grid 12) := box27034_14_gram209_run0Rows.map Grid.ofRows
private theorem box27034_14_gram209_run0_eq : (box27034_14_gram205_right.bind (run row27034Orientation.signs 2 0x90b6b260)) = box27034_14_gram209_run0 := by decide +kernel

private theorem box27034_14_gram209_run : box27034_14_gram205_right.bind (run row27034Orientation.signs 2 0x90b6b260) = box27034_14_gram209_run0 :=
  box27034_14_gram209_run0_eq

private def box27034_14_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram209_run0 0 0 4 6 (-186760539307032) false).map Grid.toRows)
private def box27034_14_gram209_left : Option (Grid 12) := box27034_14_gram209_leftRows.map Grid.ofRows
private theorem box27034_14_gram209_left_eq : splitChild? row27034Orientation.signs box27034_14_gram209_run0 0 0 4 6 (-186760539307032) false = box27034_14_gram209_left := by decide +kernel

private def box27034_14_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram209_run0 0 0 4 6 (-186760539307032) true).map Grid.toRows)
private def box27034_14_gram209_right : Option (Grid 12) := box27034_14_gram209_rightRows.map Grid.ofRows
private theorem box27034_14_gram209_right_eq : splitChild? row27034Orientation.signs box27034_14_gram209_run0 0 0 4 6 (-186760539307032) true = box27034_14_gram209_right := by decide +kernel

private def box27034_14_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram209_left.bind (run row27034Orientation.signs 22 0x32403210429692643241423192b02140429690b492b3b96390634231b3103210936421b0b140b49663946340))).map Grid.toRows)
private def box27034_14_gram210_run0 : Option (Grid 12) := box27034_14_gram210_run0Rows.map Grid.ofRows
private theorem box27034_14_gram210_run0_eq : (box27034_14_gram209_left.bind (run row27034Orientation.signs 22 0x32403210429692643241423192b02140429690b492b3b96390634231b3103210936421b0b140b49663946340)) = box27034_14_gram210_run0 := by decide +kernel

private theorem box27034_14_gram210_run : box27034_14_gram209_left.bind (run row27034Orientation.signs 22 0x32403210429692643241423192b02140429690b492b3b96390634231b3103210936421b0b140b49663946340) = box27034_14_gram210_run0 :=
  box27034_14_gram210_run0_eq

def box27034_14_gram210 : Tree 12 := .close 22 0x32403210429692643241423192b02140429690b492b3b96390634231b3103210936421b0b140b49663946340
private theorem box27034_14_gram210_checked : box27034_14_gram210.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram209_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram210_run (by decide +kernel)

private def box27034_14_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram209_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460))).map Grid.toRows)
private def box27034_14_gram211_run0 : Option (Grid 12) := box27034_14_gram211_run0Rows.map Grid.ofRows
private theorem box27034_14_gram211_run0_eq : (box27034_14_gram209_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460)) = box27034_14_gram211_run0 := by decide +kernel

private theorem box27034_14_gram211_run : box27034_14_gram209_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460) = box27034_14_gram211_run0 :=
  box27034_14_gram211_run0_eq

def box27034_14_gram211 : Tree 12 := .close 6 0x209692b490b4b96442b0b460
private theorem box27034_14_gram211_checked : box27034_14_gram211.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram209_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram211_run (by decide +kernel)

def box27034_14_gram209 : Tree 12 := .split 2 0x90b6b260 4 6 (-186760539307032) box27034_14_gram210 box27034_14_gram211
private theorem box27034_14_gram209_checked : box27034_14_gram209.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram205_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram209_run box27034_14_gram209_left_eq box27034_14_gram209_right_eq box27034_14_gram210_checked box27034_14_gram211_checked

def box27034_14_gram205 : Tree 12 := .split 1 0xb410 0 6 (96485009565133) box27034_14_gram206 box27034_14_gram209
private theorem box27034_14_gram205_checked : box27034_14_gram205.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram204_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram205_run box27034_14_gram205_left_eq box27034_14_gram205_right_eq box27034_14_gram206_checked box27034_14_gram209_checked

private def box27034_14_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram204_right.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_14_gram212_run0 : Option (Grid 12) := box27034_14_gram212_run0Rows.map Grid.ofRows
private theorem box27034_14_gram212_run0_eq : (box27034_14_gram204_right.bind (run row27034Orientation.signs 1 0xb310)) = box27034_14_gram212_run0 := by decide +kernel

private theorem box27034_14_gram212_run : box27034_14_gram204_right.bind (run row27034Orientation.signs 1 0xb310) = box27034_14_gram212_run0 :=
  box27034_14_gram212_run0_eq

private def box27034_14_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram212_run0 0 0 0 6 (96485009565133) false).map Grid.toRows)
private def box27034_14_gram212_left : Option (Grid 12) := box27034_14_gram212_leftRows.map Grid.ofRows
private theorem box27034_14_gram212_left_eq : splitChild? row27034Orientation.signs box27034_14_gram212_run0 0 0 0 6 (96485009565133) false = box27034_14_gram212_left := by decide +kernel

private def box27034_14_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram212_run0 0 0 0 6 (96485009565133) true).map Grid.toRows)
private def box27034_14_gram212_right : Option (Grid 12) := box27034_14_gram212_rightRows.map Grid.ofRows
private theorem box27034_14_gram212_right_eq : splitChild? row27034Orientation.signs box27034_14_gram212_run0 0 0 0 6 (96485009565133) true = box27034_14_gram212_right := by decide +kernel

private def box27034_14_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram212_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_14_gram213_run0 : Option (Grid 12) := box27034_14_gram213_run0Rows.map Grid.ofRows
private theorem box27034_14_gram213_run0_eq : (box27034_14_gram212_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_14_gram213_run0 := by decide +kernel

private theorem box27034_14_gram213_run : box27034_14_gram212_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_14_gram213_run0 :=
  box27034_14_gram213_run0_eq

private def box27034_14_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram213_run0 0 0 4 6 (-186760539307032) false).map Grid.toRows)
private def box27034_14_gram213_left : Option (Grid 12) := box27034_14_gram213_leftRows.map Grid.ofRows
private theorem box27034_14_gram213_left_eq : splitChild? row27034Orientation.signs box27034_14_gram213_run0 0 0 4 6 (-186760539307032) false = box27034_14_gram213_left := by decide +kernel

private def box27034_14_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram213_run0 0 0 4 6 (-186760539307032) true).map Grid.toRows)
private def box27034_14_gram213_right : Option (Grid 12) := box27034_14_gram213_rightRows.map Grid.ofRows
private theorem box27034_14_gram213_right_eq : splitChild? row27034Orientation.signs box27034_14_gram213_run0 0 0 4 6 (-186760539307032) true = box27034_14_gram213_right := by decide +kernel

private def box27034_14_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram213_left.bind (run row27034Orientation.signs 16 0x90649062923190319130321090b6b96391439043936421b06340b140b4966394))).map Grid.toRows)
private def box27034_14_gram214_run0 : Option (Grid 12) := box27034_14_gram214_run0Rows.map Grid.ofRows
private theorem box27034_14_gram214_run0_eq : (box27034_14_gram213_left.bind (run row27034Orientation.signs 16 0x90649062923190319130321090b6b96391439043936421b06340b140b4966394)) = box27034_14_gram214_run0 := by decide +kernel

private theorem box27034_14_gram214_run : box27034_14_gram213_left.bind (run row27034Orientation.signs 16 0x90649062923190319130321090b6b96391439043936421b06340b140b4966394) = box27034_14_gram214_run0 :=
  box27034_14_gram214_run0_eq

def box27034_14_gram214 : Tree 12 := .close 16 0x90649062923190319130321090b6b96391439043936421b06340b140b4966394
private theorem box27034_14_gram214_checked : box27034_14_gram214.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram213_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram214_run (by decide +kernel)

private def box27034_14_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram213_right.bind (run row27034Orientation.signs 4 0xb460b064b4636340))).map Grid.toRows)
private def box27034_14_gram215_run0 : Option (Grid 12) := box27034_14_gram215_run0Rows.map Grid.ofRows
private theorem box27034_14_gram215_run0_eq : (box27034_14_gram213_right.bind (run row27034Orientation.signs 4 0xb460b064b4636340)) = box27034_14_gram215_run0 := by decide +kernel

private theorem box27034_14_gram215_run : box27034_14_gram213_right.bind (run row27034Orientation.signs 4 0xb460b064b4636340) = box27034_14_gram215_run0 :=
  box27034_14_gram215_run0_eq

def box27034_14_gram215 : Tree 12 := .close 4 0xb460b064b4636340
private theorem box27034_14_gram215_checked : box27034_14_gram215.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram213_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram215_run (by decide +kernel)

def box27034_14_gram213 : Tree 12 := .split 1 0xb260 4 6 (-186760539307032) box27034_14_gram214 box27034_14_gram215
private theorem box27034_14_gram213_checked : box27034_14_gram213.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram212_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram213_run box27034_14_gram213_left_eq box27034_14_gram213_right_eq box27034_14_gram214_checked box27034_14_gram215_checked

private def box27034_14_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram212_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_14_gram216_run0 : Option (Grid 12) := box27034_14_gram216_run0Rows.map Grid.ofRows
private theorem box27034_14_gram216_run0_eq : (box27034_14_gram212_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_14_gram216_run0 := by decide +kernel

private theorem box27034_14_gram216_run : box27034_14_gram212_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_14_gram216_run0 :=
  box27034_14_gram216_run0_eq

private def box27034_14_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram216_run0 0 0 4 6 (-186760539307032) false).map Grid.toRows)
private def box27034_14_gram216_left : Option (Grid 12) := box27034_14_gram216_leftRows.map Grid.ofRows
private theorem box27034_14_gram216_left_eq : splitChild? row27034Orientation.signs box27034_14_gram216_run0 0 0 4 6 (-186760539307032) false = box27034_14_gram216_left := by decide +kernel

private def box27034_14_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram216_run0 0 0 4 6 (-186760539307032) true).map Grid.toRows)
private def box27034_14_gram216_right : Option (Grid 12) := box27034_14_gram216_rightRows.map Grid.ofRows
private theorem box27034_14_gram216_right_eq : splitChild? row27034Orientation.signs box27034_14_gram216_run0 0 0 4 6 (-186760539307032) true = box27034_14_gram216_right := by decide +kernel

private def box27034_14_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram216_left.bind (run row27034Orientation.signs 21 0x3240321042963241923191b0214090b6429692b3b9639063914342313210936421b0b140b49663946340))).map Grid.toRows)
private def box27034_14_gram217_run0 : Option (Grid 12) := box27034_14_gram217_run0Rows.map Grid.ofRows
private theorem box27034_14_gram217_run0_eq : (box27034_14_gram216_left.bind (run row27034Orientation.signs 21 0x3240321042963241923191b0214090b6429692b3b9639063914342313210936421b0b140b49663946340)) = box27034_14_gram217_run0 := by decide +kernel

private theorem box27034_14_gram217_run : box27034_14_gram216_left.bind (run row27034Orientation.signs 21 0x3240321042963241923191b0214090b6429692b3b9639063914342313210936421b0b140b49663946340) = box27034_14_gram217_run0 :=
  box27034_14_gram217_run0_eq

def box27034_14_gram217 : Tree 12 := .close 21 0x3240321042963241923191b0214090b6429692b3b9639063914342313210936421b0b140b49663946340
private theorem box27034_14_gram217_checked : box27034_14_gram217.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram216_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram217_run (by decide +kernel)

private def box27034_14_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram216_right.bind (run row27034Orientation.signs 9 0x209692b490b4b96442b0b46090b6b4636340))).map Grid.toRows)
private def box27034_14_gram218_run0 : Option (Grid 12) := box27034_14_gram218_run0Rows.map Grid.ofRows
private theorem box27034_14_gram218_run0_eq : (box27034_14_gram216_right.bind (run row27034Orientation.signs 9 0x209692b490b4b96442b0b46090b6b4636340)) = box27034_14_gram218_run0 := by decide +kernel

private theorem box27034_14_gram218_run : box27034_14_gram216_right.bind (run row27034Orientation.signs 9 0x209692b490b4b96442b0b46090b6b4636340) = box27034_14_gram218_run0 :=
  box27034_14_gram218_run0_eq

def box27034_14_gram218 : Tree 12 := .close 9 0x209692b490b4b96442b0b46090b6b4636340
private theorem box27034_14_gram218_checked : box27034_14_gram218.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram216_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram218_run (by decide +kernel)

def box27034_14_gram216 : Tree 12 := .split 1 0xb260 4 6 (-186760539307032) box27034_14_gram217 box27034_14_gram218
private theorem box27034_14_gram216_checked : box27034_14_gram216.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram212_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram216_run box27034_14_gram216_left_eq box27034_14_gram216_right_eq box27034_14_gram217_checked box27034_14_gram218_checked

def box27034_14_gram212 : Tree 12 := .split 1 0xb310 0 6 (96485009565133) box27034_14_gram213 box27034_14_gram216
private theorem box27034_14_gram212_checked : box27034_14_gram212.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram204_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram212_run box27034_14_gram212_left_eq box27034_14_gram212_right_eq box27034_14_gram213_checked box27034_14_gram216_checked

def box27034_14_gram204 : Tree 12 := .split 2 0xb4966394 0 11 (93177851727232) box27034_14_gram205 box27034_14_gram212
private theorem box27034_14_gram204_checked : box27034_14_gram204.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram203_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram204_run box27034_14_gram204_left_eq box27034_14_gram204_right_eq box27034_14_gram205_checked box27034_14_gram212_checked

private theorem box27034_14_gram219_run : box27034_14_gram203_right.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram203_right :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram203_right

private def box27034_14_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram203_right 0 0 0 11 (93177851727232) false).map Grid.toRows)
private def box27034_14_gram219_left : Option (Grid 12) := box27034_14_gram219_leftRows.map Grid.ofRows
private theorem box27034_14_gram219_left_eq : splitChild? row27034Orientation.signs box27034_14_gram203_right 0 0 0 11 (93177851727232) false = box27034_14_gram219_left := by decide +kernel

private def box27034_14_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram203_right 0 0 0 11 (93177851727232) true).map Grid.toRows)
private def box27034_14_gram219_right : Option (Grid 12) := box27034_14_gram219_rightRows.map Grid.ofRows
private theorem box27034_14_gram219_right_eq : splitChild? row27034Orientation.signs box27034_14_gram203_right 0 0 0 11 (93177851727232) true = box27034_14_gram219_right := by decide +kernel

private def box27034_14_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram219_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_14_gram220_run0 : Option (Grid 12) := box27034_14_gram220_run0Rows.map Grid.ofRows
private theorem box27034_14_gram220_run0_eq : (box27034_14_gram219_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_14_gram220_run0 := by decide +kernel

private theorem box27034_14_gram220_run : box27034_14_gram219_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_14_gram220_run0 :=
  box27034_14_gram220_run0_eq

private def box27034_14_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram220_run0 0 0 0 6 (96485009565133) false).map Grid.toRows)
private def box27034_14_gram220_left : Option (Grid 12) := box27034_14_gram220_leftRows.map Grid.ofRows
private theorem box27034_14_gram220_left_eq : splitChild? row27034Orientation.signs box27034_14_gram220_run0 0 0 0 6 (96485009565133) false = box27034_14_gram220_left := by decide +kernel

private def box27034_14_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram220_run0 0 0 0 6 (96485009565133) true).map Grid.toRows)
private def box27034_14_gram220_right : Option (Grid 12) := box27034_14_gram220_rightRows.map Grid.ofRows
private theorem box27034_14_gram220_right_eq : splitChild? row27034Orientation.signs box27034_14_gram220_run0 0 0 0 6 (96485009565133) true = box27034_14_gram220_right := by decide +kernel

private def box27034_14_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram220_left.bind (run row27034Orientation.signs 10 0xb96464b0b460b94064b990b6b496b96464b0b460))).map Grid.toRows)
private def box27034_14_gram221_run0 : Option (Grid 12) := box27034_14_gram221_run0Rows.map Grid.ofRows
private theorem box27034_14_gram221_run0_eq : (box27034_14_gram220_left.bind (run row27034Orientation.signs 10 0xb96464b0b460b94064b990b6b496b96464b0b460)) = box27034_14_gram221_run0 := by decide +kernel

private theorem box27034_14_gram221_run : box27034_14_gram220_left.bind (run row27034Orientation.signs 10 0xb96464b0b460b94064b990b6b496b96464b0b460) = box27034_14_gram221_run0 :=
  box27034_14_gram221_run0_eq

def box27034_14_gram221 : Tree 12 := .close 10 0xb96464b0b460b94064b990b6b496b96464b0b460
private theorem box27034_14_gram221_checked : box27034_14_gram221.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram220_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram221_run (by decide +kernel)

private def box27034_14_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram220_right.bind (run row27034Orientation.signs 12 0x429692b3b9636340936463b0b340324063b442b0b460b260))).map Grid.toRows)
private def box27034_14_gram222_run0 : Option (Grid 12) := box27034_14_gram222_run0Rows.map Grid.ofRows
private theorem box27034_14_gram222_run0_eq : (box27034_14_gram220_right.bind (run row27034Orientation.signs 12 0x429692b3b9636340936463b0b340324063b442b0b460b260)) = box27034_14_gram222_run0 := by decide +kernel

private theorem box27034_14_gram222_run : box27034_14_gram220_right.bind (run row27034Orientation.signs 12 0x429692b3b9636340936463b0b340324063b442b0b460b260) = box27034_14_gram222_run0 :=
  box27034_14_gram222_run0_eq

def box27034_14_gram222 : Tree 12 := .close 12 0x429692b3b9636340936463b0b340324063b442b0b460b260
private theorem box27034_14_gram222_checked : box27034_14_gram222.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram220_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram222_run (by decide +kernel)

def box27034_14_gram220 : Tree 12 := .split 1 0xb410 0 6 (96485009565133) box27034_14_gram221 box27034_14_gram222
private theorem box27034_14_gram220_checked : box27034_14_gram220.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram219_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram220_run box27034_14_gram220_left_eq box27034_14_gram220_right_eq box27034_14_gram221_checked box27034_14_gram222_checked

private def box27034_14_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram219_right.bind (run row27034Orientation.signs 6 0x4210321021b0b260b130b310))).map Grid.toRows)
private def box27034_14_gram223_run0 : Option (Grid 12) := box27034_14_gram223_run0Rows.map Grid.ofRows
private theorem box27034_14_gram223_run0_eq : (box27034_14_gram219_right.bind (run row27034Orientation.signs 6 0x4210321021b0b260b130b310)) = box27034_14_gram223_run0 := by decide +kernel

private theorem box27034_14_gram223_run : box27034_14_gram219_right.bind (run row27034Orientation.signs 6 0x4210321021b0b260b130b310) = box27034_14_gram223_run0 :=
  box27034_14_gram223_run0_eq

private def box27034_14_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram223_run0 0 0 0 6 (96485009565133) false).map Grid.toRows)
private def box27034_14_gram223_left : Option (Grid 12) := box27034_14_gram223_leftRows.map Grid.ofRows
private theorem box27034_14_gram223_left_eq : splitChild? row27034Orientation.signs box27034_14_gram223_run0 0 0 0 6 (96485009565133) false = box27034_14_gram223_left := by decide +kernel

private def box27034_14_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram223_run0 0 0 0 6 (96485009565133) true).map Grid.toRows)
private def box27034_14_gram223_right : Option (Grid 12) := box27034_14_gram223_rightRows.map Grid.ofRows
private theorem box27034_14_gram223_right_eq : splitChild? row27034Orientation.signs box27034_14_gram223_run0 0 0 0 6 (96485009565133) true = box27034_14_gram223_right := by decide +kernel

private def box27034_14_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram223_left.bind (run row27034Orientation.signs 1 0x61b0))).map Grid.toRows)
private def box27034_14_gram224_run0 : Option (Grid 12) := box27034_14_gram224_run0Rows.map Grid.ofRows
private theorem box27034_14_gram224_run0_eq : (box27034_14_gram223_left.bind (run row27034Orientation.signs 1 0x61b0)) = box27034_14_gram224_run0 := by decide +kernel

private theorem box27034_14_gram224_run : box27034_14_gram223_left.bind (run row27034Orientation.signs 1 0x61b0) = box27034_14_gram224_run0 :=
  box27034_14_gram224_run0_eq

private def box27034_14_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram224_run0 0 0 4 6 (-141622774436083) false).map Grid.toRows)
private def box27034_14_gram224_left : Option (Grid 12) := box27034_14_gram224_leftRows.map Grid.ofRows
private theorem box27034_14_gram224_left_eq : splitChild? row27034Orientation.signs box27034_14_gram224_run0 0 0 4 6 (-141622774436083) false = box27034_14_gram224_left := by decide +kernel

private def box27034_14_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram224_run0 0 0 4 6 (-141622774436083) true).map Grid.toRows)
private def box27034_14_gram224_right : Option (Grid 12) := box27034_14_gram224_rightRows.map Grid.ofRows
private theorem box27034_14_gram224_right_eq : splitChild? row27034Orientation.signs box27034_14_gram224_run0 0 0 4 6 (-141622774436083) true = box27034_14_gram224_right := by decide +kernel

private def box27034_14_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram224_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394))).map Grid.toRows)
private def box27034_14_gram225_run0 : Option (Grid 12) := box27034_14_gram225_run0Rows.map Grid.ofRows
private theorem box27034_14_gram225_run0_eq : (box27034_14_gram224_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394)) = box27034_14_gram225_run0 := by decide +kernel

private theorem box27034_14_gram225_run : box27034_14_gram224_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394) = box27034_14_gram225_run0 :=
  box27034_14_gram225_run0_eq

def box27034_14_gram225 : Tree 12 := .close 5 0xb064b4636340b4966394
private theorem box27034_14_gram225_checked : box27034_14_gram225.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram224_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram225_run (by decide +kernel)

private def box27034_14_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram224_right.bind (run row27034Orientation.signs 6 0xb064b4636340631061436340))).map Grid.toRows)
private def box27034_14_gram226_run0 : Option (Grid 12) := box27034_14_gram226_run0Rows.map Grid.ofRows
private theorem box27034_14_gram226_run0_eq : (box27034_14_gram224_right.bind (run row27034Orientation.signs 6 0xb064b4636340631061436340)) = box27034_14_gram226_run0 := by decide +kernel

private theorem box27034_14_gram226_run : box27034_14_gram224_right.bind (run row27034Orientation.signs 6 0xb064b4636340631061436340) = box27034_14_gram226_run0 :=
  box27034_14_gram226_run0_eq

def box27034_14_gram226 : Tree 12 := .close 6 0xb064b4636340631061436340
private theorem box27034_14_gram226_checked : box27034_14_gram226.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram224_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram226_run (by decide +kernel)

def box27034_14_gram224 : Tree 12 := .split 1 0x61b0 4 6 (-141622774436083) box27034_14_gram225 box27034_14_gram226
private theorem box27034_14_gram224_checked : box27034_14_gram224.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram223_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram224_run box27034_14_gram224_left_eq box27034_14_gram224_right_eq box27034_14_gram225_checked box27034_14_gram226_checked

private def box27034_14_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram223_right.bind (run row27034Orientation.signs 6 0x6310423161b021b0b2606120))).map Grid.toRows)
private def box27034_14_gram227_run0 : Option (Grid 12) := box27034_14_gram227_run0Rows.map Grid.ofRows
private theorem box27034_14_gram227_run0_eq : (box27034_14_gram223_right.bind (run row27034Orientation.signs 6 0x6310423161b021b0b2606120)) = box27034_14_gram227_run0 := by decide +kernel

private theorem box27034_14_gram227_run : box27034_14_gram223_right.bind (run row27034Orientation.signs 6 0x6310423161b021b0b2606120) = box27034_14_gram227_run0 :=
  box27034_14_gram227_run0_eq

private def box27034_14_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram227_run0 0 0 4 6 (-141622774436083) false).map Grid.toRows)
private def box27034_14_gram227_left : Option (Grid 12) := box27034_14_gram227_leftRows.map Grid.ofRows
private theorem box27034_14_gram227_left_eq : splitChild? row27034Orientation.signs box27034_14_gram227_run0 0 0 4 6 (-141622774436083) false = box27034_14_gram227_left := by decide +kernel

private def box27034_14_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram227_run0 0 0 4 6 (-141622774436083) true).map Grid.toRows)
private def box27034_14_gram227_right : Option (Grid 12) := box27034_14_gram227_rightRows.map Grid.ofRows
private theorem box27034_14_gram227_right_eq : splitChild? row27034Orientation.signs box27034_14_gram227_run0 0 0 4 6 (-141622774436083) true = box27034_14_gram227_right := by decide +kernel

private def box27034_14_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram227_left.bind (run row27034Orientation.signs 16 0x926492b3b96364b042b0b460b260b3409364b064b46363403240b49663944260))).map Grid.toRows)
private def box27034_14_gram228_run0 : Option (Grid 12) := box27034_14_gram228_run0Rows.map Grid.ofRows
private theorem box27034_14_gram228_run0_eq : (box27034_14_gram227_left.bind (run row27034Orientation.signs 16 0x926492b3b96364b042b0b460b260b3409364b064b46363403240b49663944260)) = box27034_14_gram228_run0 := by decide +kernel

private theorem box27034_14_gram228_run : box27034_14_gram227_left.bind (run row27034Orientation.signs 16 0x926492b3b96364b042b0b460b260b3409364b064b46363403240b49663944260) = box27034_14_gram228_run0 :=
  box27034_14_gram228_run0_eq

def box27034_14_gram228 : Tree 12 := .close 16 0x926492b3b96364b042b0b460b260b3409364b064b46363403240b49663944260
private theorem box27034_14_gram228_checked : box27034_14_gram228.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram227_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram228_run (by decide +kernel)

private def box27034_14_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram227_right.bind (run row27034Orientation.signs 16 0x90649053904350b1954164b054b0b460b160b43090b6b9649364b46361436340))).map Grid.toRows)
private def box27034_14_gram229_run0 : Option (Grid 12) := box27034_14_gram229_run0Rows.map Grid.ofRows
private theorem box27034_14_gram229_run0_eq : (box27034_14_gram227_right.bind (run row27034Orientation.signs 16 0x90649053904350b1954164b054b0b460b160b43090b6b9649364b46361436340)) = box27034_14_gram229_run0 := by decide +kernel

private theorem box27034_14_gram229_run : box27034_14_gram227_right.bind (run row27034Orientation.signs 16 0x90649053904350b1954164b054b0b460b160b43090b6b9649364b46361436340) = box27034_14_gram229_run0 :=
  box27034_14_gram229_run0_eq

def box27034_14_gram229 : Tree 12 := .close 16 0x90649053904350b1954164b054b0b460b160b43090b6b9649364b46361436340
private theorem box27034_14_gram229_checked : box27034_14_gram229.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram227_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram229_run (by decide +kernel)

def box27034_14_gram227 : Tree 12 := .split 6 0x6310423161b021b0b2606120 4 6 (-141622774436083) box27034_14_gram228 box27034_14_gram229
private theorem box27034_14_gram227_checked : box27034_14_gram227.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram223_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram227_run box27034_14_gram227_left_eq box27034_14_gram227_right_eq box27034_14_gram228_checked box27034_14_gram229_checked

def box27034_14_gram223 : Tree 12 := .split 6 0x4210321021b0b260b130b310 0 6 (96485009565133) box27034_14_gram224 box27034_14_gram227
private theorem box27034_14_gram223_checked : box27034_14_gram223.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram219_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram223_run box27034_14_gram223_left_eq box27034_14_gram223_right_eq box27034_14_gram224_checked box27034_14_gram227_checked

def box27034_14_gram219 : Tree 12 := .split 0 0x0 0 11 (93177851727232) box27034_14_gram220 box27034_14_gram223
private theorem box27034_14_gram219_checked : box27034_14_gram219.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram203_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram219_run box27034_14_gram219_left_eq box27034_14_gram219_right_eq box27034_14_gram220_checked box27034_14_gram223_checked

def box27034_14_gram203 : Tree 12 := .split 0 0x0 4 6 (-164191656871557) box27034_14_gram204 box27034_14_gram219
private theorem box27034_14_gram203_checked : box27034_14_gram203.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram179_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram203_run box27034_14_gram203_left_eq box27034_14_gram203_right_eq box27034_14_gram204_checked box27034_14_gram219_checked

def box27034_14_gram179 : Tree 12 := .split 0 0x0 0 6 (73916127129659) box27034_14_gram180 box27034_14_gram203
private theorem box27034_14_gram179_checked : box27034_14_gram179.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram151_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram179_run box27034_14_gram179_left_eq box27034_14_gram179_right_eq box27034_14_gram180_checked box27034_14_gram203_checked

def box27034_14_gram151 : Tree 12 := .split 2 0xb4966394 0 11 (69947537724178) box27034_14_gram152 box27034_14_gram179
private theorem box27034_14_gram151_checked : box27034_14_gram151.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram150_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram151_run box27034_14_gram151_left_eq box27034_14_gram151_right_eq box27034_14_gram152_checked box27034_14_gram179_checked

private theorem box27034_14_gram230_run : box27034_14_gram150_right.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram150_right :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram150_right

private def box27034_14_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram150_right 0 0 0 11 (69947537724178) false).map Grid.toRows)
private def box27034_14_gram230_left : Option (Grid 12) := box27034_14_gram230_leftRows.map Grid.ofRows
private theorem box27034_14_gram230_left_eq : splitChild? row27034Orientation.signs box27034_14_gram150_right 0 0 0 11 (69947537724178) false = box27034_14_gram230_left := by decide +kernel

private def box27034_14_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram150_right 0 0 0 11 (69947537724178) true).map Grid.toRows)
private def box27034_14_gram230_right : Option (Grid 12) := box27034_14_gram230_rightRows.map Grid.ofRows
private theorem box27034_14_gram230_right_eq : splitChild? row27034Orientation.signs box27034_14_gram150_right 0 0 0 11 (69947537724178) true = box27034_14_gram230_right := by decide +kernel

private def box27034_14_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram230_left.bind (run row27034Orientation.signs 3 0xb430b130b310))).map Grid.toRows)
private def box27034_14_gram231_run0 : Option (Grid 12) := box27034_14_gram231_run0Rows.map Grid.ofRows
private theorem box27034_14_gram231_run0_eq : (box27034_14_gram230_left.bind (run row27034Orientation.signs 3 0xb430b130b310)) = box27034_14_gram231_run0 := by decide +kernel

private theorem box27034_14_gram231_run : box27034_14_gram230_left.bind (run row27034Orientation.signs 3 0xb430b130b310) = box27034_14_gram231_run0 :=
  box27034_14_gram231_run0_eq

private def box27034_14_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram231_run0 0 0 0 6 (73916127129659) false).map Grid.toRows)
private def box27034_14_gram231_left : Option (Grid 12) := box27034_14_gram231_leftRows.map Grid.ofRows
private theorem box27034_14_gram231_left_eq : splitChild? row27034Orientation.signs box27034_14_gram231_run0 0 0 0 6 (73916127129659) false = box27034_14_gram231_left := by decide +kernel

private def box27034_14_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram231_run0 0 0 0 6 (73916127129659) true).map Grid.toRows)
private def box27034_14_gram231_right : Option (Grid 12) := box27034_14_gram231_rightRows.map Grid.ofRows
private theorem box27034_14_gram231_right_eq : splitChild? row27034Orientation.signs box27034_14_gram231_run0 0 0 0 6 (73916127129659) true = box27034_14_gram231_right := by decide +kernel

private def box27034_14_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram231_left.bind (run row27034Orientation.signs 22 0x60b5b054504154b0b4506540504154b0b460b41050b1b1606140614363406310614363106143634061406320))).map Grid.toRows)
private def box27034_14_gram232_run0 : Option (Grid 12) := box27034_14_gram232_run0Rows.map Grid.ofRows
private theorem box27034_14_gram232_run0_eq : (box27034_14_gram231_left.bind (run row27034Orientation.signs 22 0x60b5b054504154b0b4506540504154b0b460b41050b1b1606140614363406310614363106143634061406320)) = box27034_14_gram232_run0 := by decide +kernel

private theorem box27034_14_gram232_run : box27034_14_gram231_left.bind (run row27034Orientation.signs 22 0x60b5b054504154b0b4506540504154b0b460b41050b1b1606140614363406310614363106143634061406320) = box27034_14_gram232_run0 :=
  box27034_14_gram232_run0_eq

def box27034_14_gram232 : Tree 12 := .close 22 0x60b5b054504154b0b4506540504154b0b460b41050b1b1606140614363406310614363106143634061406320
private theorem box27034_14_gram232_checked : box27034_14_gram232.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram231_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram232_run (by decide +kernel)

private def box27034_14_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram231_right.bind (run row27034Orientation.signs 2 0x61406320))).map Grid.toRows)
private def box27034_14_gram233_run0 : Option (Grid 12) := box27034_14_gram233_run0Rows.map Grid.ofRows
private theorem box27034_14_gram233_run0_eq : (box27034_14_gram231_right.bind (run row27034Orientation.signs 2 0x61406320)) = box27034_14_gram233_run0 := by decide +kernel

private theorem box27034_14_gram233_run : box27034_14_gram231_right.bind (run row27034Orientation.signs 2 0x61406320) = box27034_14_gram233_run0 :=
  box27034_14_gram233_run0_eq

private def box27034_14_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram233_run0 0 0 4 6 (-73916127129659) false).map Grid.toRows)
private def box27034_14_gram233_left : Option (Grid 12) := box27034_14_gram233_leftRows.map Grid.ofRows
private theorem box27034_14_gram233_left_eq : splitChild? row27034Orientation.signs box27034_14_gram233_run0 0 0 4 6 (-73916127129659) false = box27034_14_gram233_left := by decide +kernel

private def box27034_14_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram233_run0 0 0 4 6 (-73916127129659) true).map Grid.toRows)
private def box27034_14_gram233_right : Option (Grid 12) := box27034_14_gram233_rightRows.map Grid.ofRows
private theorem box27034_14_gram233_right_eq : splitChild? row27034Orientation.signs box27034_14_gram233_run0 0 0 4 6 (-73916127129659) true = box27034_14_gram233_right := by decide +kernel

private theorem box27034_14_gram234_run : box27034_14_gram233_left.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram233_left :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram233_left

private def box27034_14_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram233_left 0 0 0 11 (46717223721123) false).map Grid.toRows)
private def box27034_14_gram234_left : Option (Grid 12) := box27034_14_gram234_leftRows.map Grid.ofRows
private theorem box27034_14_gram234_left_eq : splitChild? row27034Orientation.signs box27034_14_gram233_left 0 0 0 11 (46717223721123) false = box27034_14_gram234_left := by decide +kernel

private def box27034_14_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram233_left 0 0 0 11 (46717223721123) true).map Grid.toRows)
private def box27034_14_gram234_right : Option (Grid 12) := box27034_14_gram234_rightRows.map Grid.ofRows
private theorem box27034_14_gram234_right_eq : splitChild? row27034Orientation.signs box27034_14_gram233_left 0 0 0 11 (46717223721123) true = box27034_14_gram234_right := by decide +kernel

private def box27034_14_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram234_left.bind (run row27034Orientation.signs 21 0x6420429692b3b96364b042b0b4509364504154b06340631050b132b061b0b340b140b460b260b130b410))).map Grid.toRows)
private def box27034_14_gram235_run0 : Option (Grid 12) := box27034_14_gram235_run0Rows.map Grid.ofRows
private theorem box27034_14_gram235_run0_eq : (box27034_14_gram234_left.bind (run row27034Orientation.signs 21 0x6420429692b3b96364b042b0b4509364504154b06340631050b132b061b0b340b140b460b260b130b410)) = box27034_14_gram235_run0 := by decide +kernel

private theorem box27034_14_gram235_run : box27034_14_gram234_left.bind (run row27034Orientation.signs 21 0x6420429692b3b96364b042b0b4509364504154b06340631050b132b061b0b340b140b460b260b130b410) = box27034_14_gram235_run0 :=
  box27034_14_gram235_run0_eq

def box27034_14_gram235 : Tree 12 := .close 21 0x6420429692b3b96364b042b0b4509364504154b06340631050b132b061b0b340b140b460b260b130b410
private theorem box27034_14_gram235_checked : box27034_14_gram235.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram234_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram235_run (by decide +kernel)

private def box27034_14_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram234_right.bind (run row27034Orientation.signs 18 0x429692b364b042b0b450936450b350b132b0b3406340b14063b4b964b460b260b430b410))).map Grid.toRows)
private def box27034_14_gram236_run0 : Option (Grid 12) := box27034_14_gram236_run0Rows.map Grid.ofRows
private theorem box27034_14_gram236_run0_eq : (box27034_14_gram234_right.bind (run row27034Orientation.signs 18 0x429692b364b042b0b450936450b350b132b0b3406340b14063b4b964b460b260b430b410)) = box27034_14_gram236_run0 := by decide +kernel

private theorem box27034_14_gram236_run : box27034_14_gram234_right.bind (run row27034Orientation.signs 18 0x429692b364b042b0b450936450b350b132b0b3406340b14063b4b964b460b260b430b410) = box27034_14_gram236_run0 :=
  box27034_14_gram236_run0_eq

def box27034_14_gram236 : Tree 12 := .close 18 0x429692b364b042b0b450936450b350b132b0b3406340b14063b4b964b460b260b430b410
private theorem box27034_14_gram236_checked : box27034_14_gram236.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram234_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram236_run (by decide +kernel)

def box27034_14_gram234 : Tree 12 := .split 0 0x0 0 11 (46717223721123) box27034_14_gram235 box27034_14_gram236
private theorem box27034_14_gram234_checked : box27034_14_gram234.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram233_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram234_run box27034_14_gram234_left_eq box27034_14_gram234_right_eq box27034_14_gram235_checked box27034_14_gram236_checked

private def box27034_14_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram233_right.bind (run row27034Orientation.signs 19 0xb05454b350b3b451504154b0b340b140b04350b1b460b1606140b46361436340631061436340))).map Grid.toRows)
private def box27034_14_gram237_run0 : Option (Grid 12) := box27034_14_gram237_run0Rows.map Grid.ofRows
private theorem box27034_14_gram237_run0_eq : (box27034_14_gram233_right.bind (run row27034Orientation.signs 19 0xb05454b350b3b451504154b0b340b140b04350b1b460b1606140b46361436340631061436340)) = box27034_14_gram237_run0 := by decide +kernel

private theorem box27034_14_gram237_run : box27034_14_gram233_right.bind (run row27034Orientation.signs 19 0xb05454b350b3b451504154b0b340b140b04350b1b460b1606140b46361436340631061436340) = box27034_14_gram237_run0 :=
  box27034_14_gram237_run0_eq

def box27034_14_gram237 : Tree 12 := .close 19 0xb05454b350b3b451504154b0b340b140b04350b1b460b1606140b46361436340631061436340
private theorem box27034_14_gram237_checked : box27034_14_gram237.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram233_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram237_run (by decide +kernel)

def box27034_14_gram233 : Tree 12 := .split 2 0x61406320 4 6 (-73916127129659) box27034_14_gram234 box27034_14_gram237
private theorem box27034_14_gram233_checked : box27034_14_gram233.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram231_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram233_run box27034_14_gram233_left_eq box27034_14_gram233_right_eq box27034_14_gram234_checked box27034_14_gram237_checked

def box27034_14_gram231 : Tree 12 := .split 3 0xb430b130b310 0 6 (73916127129659) box27034_14_gram232 box27034_14_gram233
private theorem box27034_14_gram231_checked : box27034_14_gram231.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram230_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram231_run box27034_14_gram231_left_eq box27034_14_gram231_right_eq box27034_14_gram232_checked box27034_14_gram233_checked

private def box27034_14_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram230_right.bind (run row27034Orientation.signs 1 0xb430))).map Grid.toRows)
private def box27034_14_gram238_run0 : Option (Grid 12) := box27034_14_gram238_run0Rows.map Grid.ofRows
private theorem box27034_14_gram238_run0_eq : (box27034_14_gram230_right.bind (run row27034Orientation.signs 1 0xb430)) = box27034_14_gram238_run0 := by decide +kernel

private theorem box27034_14_gram238_run : box27034_14_gram230_right.bind (run row27034Orientation.signs 1 0xb430) = box27034_14_gram238_run0 :=
  box27034_14_gram238_run0_eq

private def box27034_14_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram238_run0 0 0 0 6 (73916127129659) false).map Grid.toRows)
private def box27034_14_gram238_left : Option (Grid 12) := box27034_14_gram238_leftRows.map Grid.ofRows
private theorem box27034_14_gram238_left_eq : splitChild? row27034Orientation.signs box27034_14_gram238_run0 0 0 0 6 (73916127129659) false = box27034_14_gram238_left := by decide +kernel

private def box27034_14_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram238_run0 0 0 0 6 (73916127129659) true).map Grid.toRows)
private def box27034_14_gram238_right : Option (Grid 12) := box27034_14_gram238_rightRows.map Grid.ofRows
private theorem box27034_14_gram238_right_eq : splitChild? row27034Orientation.signs box27034_14_gram238_run0 0 0 0 6 (73916127129659) true = box27034_14_gram238_right := by decide +kernel

private def box27034_14_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram238_left.bind (run row27034Orientation.signs 15 0xb064b043b460b410b160614061436340631061436310614361b063406320))).map Grid.toRows)
private def box27034_14_gram239_run0 : Option (Grid 12) := box27034_14_gram239_run0Rows.map Grid.ofRows
private theorem box27034_14_gram239_run0_eq : (box27034_14_gram238_left.bind (run row27034Orientation.signs 15 0xb064b043b460b410b160614061436340631061436310614361b063406320)) = box27034_14_gram239_run0 := by decide +kernel

private theorem box27034_14_gram239_run : box27034_14_gram238_left.bind (run row27034Orientation.signs 15 0xb064b043b460b410b160614061436340631061436310614361b063406320) = box27034_14_gram239_run0 :=
  box27034_14_gram239_run0_eq

def box27034_14_gram239 : Tree 12 := .close 15 0xb064b043b460b410b160614061436340631061436310614361b063406320
private theorem box27034_14_gram239_checked : box27034_14_gram239.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram238_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram239_run (by decide +kernel)

private def box27034_14_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram238_right.bind (run row27034Orientation.signs 2 0x61406320))).map Grid.toRows)
private def box27034_14_gram240_run0 : Option (Grid 12) := box27034_14_gram240_run0Rows.map Grid.ofRows
private theorem box27034_14_gram240_run0_eq : (box27034_14_gram238_right.bind (run row27034Orientation.signs 2 0x61406320)) = box27034_14_gram240_run0 := by decide +kernel

private theorem box27034_14_gram240_run : box27034_14_gram238_right.bind (run row27034Orientation.signs 2 0x61406320) = box27034_14_gram240_run0 :=
  box27034_14_gram240_run0_eq

private def box27034_14_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram240_run0 0 0 4 6 (-73916127129659) false).map Grid.toRows)
private def box27034_14_gram240_left : Option (Grid 12) := box27034_14_gram240_leftRows.map Grid.ofRows
private theorem box27034_14_gram240_left_eq : splitChild? row27034Orientation.signs box27034_14_gram240_run0 0 0 4 6 (-73916127129659) false = box27034_14_gram240_left := by decide +kernel

private def box27034_14_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram240_run0 0 0 4 6 (-73916127129659) true).map Grid.toRows)
private def box27034_14_gram240_right : Option (Grid 12) := box27034_14_gram240_rightRows.map Grid.ofRows
private theorem box27034_14_gram240_right_eq : splitChild? row27034Orientation.signs box27034_14_gram240_run0 0 0 4 6 (-73916127129659) true = box27034_14_gram240_right := by decide +kernel

private theorem box27034_14_gram241_run : box27034_14_gram240_left.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram240_left :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram240_left

private def box27034_14_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram240_left 0 0 0 11 (93177851727232) false).map Grid.toRows)
private def box27034_14_gram241_left : Option (Grid 12) := box27034_14_gram241_leftRows.map Grid.ofRows
private theorem box27034_14_gram241_left_eq : splitChild? row27034Orientation.signs box27034_14_gram240_left 0 0 0 11 (93177851727232) false = box27034_14_gram241_left := by decide +kernel

private def box27034_14_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram240_left 0 0 0 11 (93177851727232) true).map Grid.toRows)
private def box27034_14_gram241_right : Option (Grid 12) := box27034_14_gram241_rightRows.map Grid.ofRows
private theorem box27034_14_gram241_right_eq : splitChild? row27034Orientation.signs box27034_14_gram240_left 0 0 0 11 (93177851727232) true = box27034_14_gram241_right := by decide +kernel

private def box27034_14_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram241_left.bind (run row27034Orientation.signs 2 0xb430b410))).map Grid.toRows)
private def box27034_14_gram242_run0 : Option (Grid 12) := box27034_14_gram242_run0Rows.map Grid.ofRows
private theorem box27034_14_gram242_run0_eq : (box27034_14_gram241_left.bind (run row27034Orientation.signs 2 0xb430b410)) = box27034_14_gram242_run0 := by decide +kernel

private theorem box27034_14_gram242_run : box27034_14_gram241_left.bind (run row27034Orientation.signs 2 0xb430b410) = box27034_14_gram242_run0 :=
  box27034_14_gram242_run0_eq

private def box27034_14_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram242_run0 0 0 0 6 (96485009565133) false).map Grid.toRows)
private def box27034_14_gram242_left : Option (Grid 12) := box27034_14_gram242_leftRows.map Grid.ofRows
private theorem box27034_14_gram242_left_eq : splitChild? row27034Orientation.signs box27034_14_gram242_run0 0 0 0 6 (96485009565133) false = box27034_14_gram242_left := by decide +kernel

private def box27034_14_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram242_run0 0 0 0 6 (96485009565133) true).map Grid.toRows)
private def box27034_14_gram242_right : Option (Grid 12) := box27034_14_gram242_rightRows.map Grid.ofRows
private theorem box27034_14_gram242_right_eq : splitChild? row27034Orientation.signs box27034_14_gram242_run0 0 0 0 6 (96485009565133) true = box27034_14_gram242_right := by decide +kernel

private def box27034_14_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram242_left.bind (run row27034Orientation.signs 2 0xb043b460))).map Grid.toRows)
private def box27034_14_gram243_run0 : Option (Grid 12) := box27034_14_gram243_run0Rows.map Grid.ofRows
private theorem box27034_14_gram243_run0_eq : (box27034_14_gram242_left.bind (run row27034Orientation.signs 2 0xb043b460)) = box27034_14_gram243_run0 := by decide +kernel

private theorem box27034_14_gram243_run : box27034_14_gram242_left.bind (run row27034Orientation.signs 2 0xb043b460) = box27034_14_gram243_run0 :=
  box27034_14_gram243_run0_eq

def box27034_14_gram243 : Tree 12 := .close 2 0xb043b460
private theorem box27034_14_gram243_checked : box27034_14_gram243.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram242_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram243_run (by decide +kernel)

private def box27034_14_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram242_right.bind (run row27034Orientation.signs 7 0xb294b964926464b042b0b460b260))).map Grid.toRows)
private def box27034_14_gram244_run0 : Option (Grid 12) := box27034_14_gram244_run0Rows.map Grid.ofRows
private theorem box27034_14_gram244_run0_eq : (box27034_14_gram242_right.bind (run row27034Orientation.signs 7 0xb294b964926464b042b0b460b260)) = box27034_14_gram244_run0 := by decide +kernel

private theorem box27034_14_gram244_run : box27034_14_gram242_right.bind (run row27034Orientation.signs 7 0xb294b964926464b042b0b460b260) = box27034_14_gram244_run0 :=
  box27034_14_gram244_run0_eq

def box27034_14_gram244 : Tree 12 := .close 7 0xb294b964926464b042b0b460b260
private theorem box27034_14_gram244_checked : box27034_14_gram244.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram242_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram244_run (by decide +kernel)

def box27034_14_gram242 : Tree 12 := .split 2 0xb430b410 0 6 (96485009565133) box27034_14_gram243 box27034_14_gram244
private theorem box27034_14_gram242_checked : box27034_14_gram242.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram241_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram242_run box27034_14_gram242_left_eq box27034_14_gram242_right_eq box27034_14_gram243_checked box27034_14_gram244_checked

private def box27034_14_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram241_right.bind (run row27034Orientation.signs 4 0x64b0b460b430b410))).map Grid.toRows)
private def box27034_14_gram245_run0 : Option (Grid 12) := box27034_14_gram245_run0Rows.map Grid.ofRows
private theorem box27034_14_gram245_run0_eq : (box27034_14_gram241_right.bind (run row27034Orientation.signs 4 0x64b0b460b430b410)) = box27034_14_gram245_run0 := by decide +kernel

private theorem box27034_14_gram245_run : box27034_14_gram241_right.bind (run row27034Orientation.signs 4 0x64b0b460b430b410) = box27034_14_gram245_run0 :=
  box27034_14_gram245_run0_eq

def box27034_14_gram245 : Tree 12 := .close 4 0x64b0b460b430b410
private theorem box27034_14_gram245_checked : box27034_14_gram245.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram241_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram245_run (by decide +kernel)

def box27034_14_gram241 : Tree 12 := .split 0 0x0 0 11 (93177851727232) box27034_14_gram242 box27034_14_gram245
private theorem box27034_14_gram241_checked : box27034_14_gram241.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram240_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram241_run box27034_14_gram241_left_eq box27034_14_gram241_right_eq box27034_14_gram242_checked box27034_14_gram245_checked

private def box27034_14_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram240_right.bind (run row27034Orientation.signs 7 0x643161b0b14063106143b4606340))).map Grid.toRows)
private def box27034_14_gram246_run0 : Option (Grid 12) := box27034_14_gram246_run0Rows.map Grid.ofRows
private theorem box27034_14_gram246_run0_eq : (box27034_14_gram240_right.bind (run row27034Orientation.signs 7 0x643161b0b14063106143b4606340)) = box27034_14_gram246_run0 := by decide +kernel

private theorem box27034_14_gram246_run : box27034_14_gram240_right.bind (run row27034Orientation.signs 7 0x643161b0b14063106143b4606340) = box27034_14_gram246_run0 :=
  box27034_14_gram246_run0_eq

def box27034_14_gram246 : Tree 12 := .close 7 0x643161b0b14063106143b4606340
private theorem box27034_14_gram246_checked : box27034_14_gram246.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram240_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram246_run (by decide +kernel)

def box27034_14_gram240 : Tree 12 := .split 2 0x61406320 4 6 (-73916127129659) box27034_14_gram241 box27034_14_gram246
private theorem box27034_14_gram240_checked : box27034_14_gram240.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram238_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram240_run box27034_14_gram240_left_eq box27034_14_gram240_right_eq box27034_14_gram241_checked box27034_14_gram246_checked

def box27034_14_gram238 : Tree 12 := .split 1 0xb430 0 6 (73916127129659) box27034_14_gram239 box27034_14_gram240
private theorem box27034_14_gram238_checked : box27034_14_gram238.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram230_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram238_run box27034_14_gram238_left_eq box27034_14_gram238_right_eq box27034_14_gram239_checked box27034_14_gram240_checked

def box27034_14_gram230 : Tree 12 := .split 0 0x0 0 11 (69947537724178) box27034_14_gram231 box27034_14_gram238
private theorem box27034_14_gram230_checked : box27034_14_gram230.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram150_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram230_run box27034_14_gram230_left_eq box27034_14_gram230_right_eq box27034_14_gram231_checked box27034_14_gram238_checked

def box27034_14_gram150 : Tree 12 := .split 1 0x9062 4 6 (-119053892000608) box27034_14_gram151 box27034_14_gram230
theorem box27034_14_gram150_checked : box27034_14_gram150.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram149_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram150_run box27034_14_gram150_left_eq box27034_14_gram150_right_eq box27034_14_gram151_checked box27034_14_gram230_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
