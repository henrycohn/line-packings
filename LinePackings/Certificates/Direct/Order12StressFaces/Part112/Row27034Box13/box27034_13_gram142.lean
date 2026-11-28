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
private def box27034_13_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram141_left.bind (run row27034Orientation.signs 1 0x6320))).map Grid.toRows)
private def box27034_13_gram142_run0 : Option (Grid 12) := box27034_13_gram142_run0Rows.map Grid.ofRows
private theorem box27034_13_gram142_run0_eq : (box27034_13_gram141_left.bind (run row27034Orientation.signs 1 0x6320)) = box27034_13_gram142_run0 := by decide +kernel

private theorem box27034_13_gram142_run : box27034_13_gram141_left.bind (run row27034Orientation.signs 1 0x6320) = box27034_13_gram142_run0 :=
  box27034_13_gram142_run0_eq

private def box27034_13_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram142_run0 0 0 4 6 (-118321138968951) false).map Grid.toRows)
private def box27034_13_gram142_left : Option (Grid 12) := box27034_13_gram142_leftRows.map Grid.ofRows
private theorem box27034_13_gram142_left_eq : splitChild? row27034Orientation.signs box27034_13_gram142_run0 0 0 4 6 (-118321138968951) false = box27034_13_gram142_left := by decide +kernel

private def box27034_13_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram142_run0 0 0 4 6 (-118321138968951) true).map Grid.toRows)
private def box27034_13_gram142_right : Option (Grid 12) := box27034_13_gram142_rightRows.map Grid.ofRows
private theorem box27034_13_gram142_right_eq : splitChild? row27034Orientation.signs box27034_13_gram142_run0 0 0 4 6 (-118321138968951) true = box27034_13_gram142_right := by decide +kernel

private def box27034_13_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram142_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_13_gram143_run0 : Option (Grid 12) := box27034_13_gram143_run0Rows.map Grid.ofRows
private theorem box27034_13_gram143_run0_eq : (box27034_13_gram142_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_13_gram143_run0 := by decide +kernel

private theorem box27034_13_gram143_run : box27034_13_gram142_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_13_gram143_run0 :=
  box27034_13_gram143_run0_eq

private def box27034_13_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram143_run0 0 0 0 11 (69250730031354) false).map Grid.toRows)
private def box27034_13_gram143_left : Option (Grid 12) := box27034_13_gram143_leftRows.map Grid.ofRows
private theorem box27034_13_gram143_left_eq : splitChild? row27034Orientation.signs box27034_13_gram143_run0 0 0 0 11 (69250730031354) false = box27034_13_gram143_left := by decide +kernel

private def box27034_13_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram143_run0 0 0 0 11 (69250730031354) true).map Grid.toRows)
private def box27034_13_gram143_right : Option (Grid 12) := box27034_13_gram143_rightRows.map Grid.ofRows
private theorem box27034_13_gram143_right_eq : splitChild? row27034Orientation.signs box27034_13_gram143_run0 0 0 0 11 (69250730031354) true = box27034_13_gram143_right := by decide +kernel

private def box27034_13_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram143_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_13_gram144_run0 : Option (Grid 12) := box27034_13_gram144_run0Rows.map Grid.ofRows
private theorem box27034_13_gram144_run0_eq : (box27034_13_gram143_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_13_gram144_run0 := by decide +kernel

private theorem box27034_13_gram144_run : box27034_13_gram143_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_13_gram144_run0 :=
  box27034_13_gram144_run0_eq

private def box27034_13_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram144_run0 0 0 0 6 (73001715535639) false).map Grid.toRows)
private def box27034_13_gram144_left : Option (Grid 12) := box27034_13_gram144_leftRows.map Grid.ofRows
private theorem box27034_13_gram144_left_eq : splitChild? row27034Orientation.signs box27034_13_gram144_run0 0 0 0 6 (73001715535639) false = box27034_13_gram144_left := by decide +kernel

private def box27034_13_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram144_run0 0 0 0 6 (73001715535639) true).map Grid.toRows)
private def box27034_13_gram144_right : Option (Grid 12) := box27034_13_gram144_rightRows.map Grid.ofRows
private theorem box27034_13_gram144_right_eq : splitChild? row27034Orientation.signs box27034_13_gram144_run0 0 0 0 6 (73001715535639) true = box27034_13_gram144_right := by decide +kernel

private def box27034_13_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram144_left.bind (run row27034Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box27034_13_gram145_run0 : Option (Grid 12) := box27034_13_gram145_run0Rows.map Grid.ofRows
private theorem box27034_13_gram145_run0_eq : (box27034_13_gram144_left.bind (run row27034Orientation.signs 1 0x90b6)) = box27034_13_gram145_run0 := by decide +kernel

private theorem box27034_13_gram145_run : box27034_13_gram144_left.bind (run row27034Orientation.signs 1 0x90b6) = box27034_13_gram145_run0 :=
  box27034_13_gram145_run0_eq

private def box27034_13_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram145_run0 0 0 4 6 (-163640562402262) false).map Grid.toRows)
private def box27034_13_gram145_left : Option (Grid 12) := box27034_13_gram145_leftRows.map Grid.ofRows
private theorem box27034_13_gram145_left_eq : splitChild? row27034Orientation.signs box27034_13_gram145_run0 0 0 4 6 (-163640562402262) false = box27034_13_gram145_left := by decide +kernel

private def box27034_13_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram145_run0 0 0 4 6 (-163640562402262) true).map Grid.toRows)
private def box27034_13_gram145_right : Option (Grid 12) := box27034_13_gram145_rightRows.map Grid.ofRows
private theorem box27034_13_gram145_right_eq : splitChild? row27034Orientation.signs box27034_13_gram145_run0 0 0 4 6 (-163640562402262) true = box27034_13_gram145_right := by decide +kernel

private def box27034_13_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram145_left.bind (run row27034Orientation.signs 4 0xb496b940b496b460))).map Grid.toRows)
private def box27034_13_gram146_run0 : Option (Grid 12) := box27034_13_gram146_run0Rows.map Grid.ofRows
private theorem box27034_13_gram146_run0_eq : (box27034_13_gram145_left.bind (run row27034Orientation.signs 4 0xb496b940b496b460)) = box27034_13_gram146_run0 := by decide +kernel

private theorem box27034_13_gram146_run : box27034_13_gram145_left.bind (run row27034Orientation.signs 4 0xb496b940b496b460) = box27034_13_gram146_run0 :=
  box27034_13_gram146_run0_eq

def box27034_13_gram146 : Tree 12 := .close 4 0xb496b940b496b460
private theorem box27034_13_gram146_checked : box27034_13_gram146.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram145_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram146_run (by decide +kernel)

private def box27034_13_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram145_right.bind (run row27034Orientation.signs 15 0xb96464b0b460b94064b990b6b49660b4b96464b0b46064b9b49664b0b460))).map Grid.toRows)
private def box27034_13_gram147_run0 : Option (Grid 12) := box27034_13_gram147_run0Rows.map Grid.ofRows
private theorem box27034_13_gram147_run0_eq : (box27034_13_gram145_right.bind (run row27034Orientation.signs 15 0xb96464b0b460b94064b990b6b49660b4b96464b0b46064b9b49664b0b460)) = box27034_13_gram147_run0 := by decide +kernel

private theorem box27034_13_gram147_run : box27034_13_gram145_right.bind (run row27034Orientation.signs 15 0xb96464b0b460b94064b990b6b49660b4b96464b0b46064b9b49664b0b460) = box27034_13_gram147_run0 :=
  box27034_13_gram147_run0_eq

def box27034_13_gram147 : Tree 12 := .close 15 0xb96464b0b460b94064b990b6b49660b4b96464b0b46064b9b49664b0b460
private theorem box27034_13_gram147_checked : box27034_13_gram147.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram145_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram147_run (by decide +kernel)

def box27034_13_gram145 : Tree 12 := .split 1 0x90b6 4 6 (-163640562402262) box27034_13_gram146 box27034_13_gram147
private theorem box27034_13_gram145_checked : box27034_13_gram145.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram144_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram145_run box27034_13_gram145_left_eq box27034_13_gram145_right_eq box27034_13_gram146_checked box27034_13_gram147_checked

private theorem box27034_13_gram148_run : box27034_13_gram144_right.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram144_right :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram144_right

private def box27034_13_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram144_right 0 0 4 6 (-163640562402262) false).map Grid.toRows)
private def box27034_13_gram148_left : Option (Grid 12) := box27034_13_gram148_leftRows.map Grid.ofRows
private theorem box27034_13_gram148_left_eq : splitChild? row27034Orientation.signs box27034_13_gram144_right 0 0 4 6 (-163640562402262) false = box27034_13_gram148_left := by decide +kernel

private def box27034_13_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram144_right 0 0 4 6 (-163640562402262) true).map Grid.toRows)
private def box27034_13_gram148_right : Option (Grid 12) := box27034_13_gram148_rightRows.map Grid.ofRows
private theorem box27034_13_gram148_right_eq : splitChild? row27034Orientation.signs box27034_13_gram144_right 0 0 4 6 (-163640562402262) true = box27034_13_gram148_right := by decide +kernel

private def box27034_13_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram148_left.bind (run row27034Orientation.signs 2 0xb4964260))).map Grid.toRows)
private def box27034_13_gram149_run0 : Option (Grid 12) := box27034_13_gram149_run0Rows.map Grid.ofRows
private theorem box27034_13_gram149_run0_eq : (box27034_13_gram148_left.bind (run row27034Orientation.signs 2 0xb4964260)) = box27034_13_gram149_run0 := by decide +kernel

private theorem box27034_13_gram149_run : box27034_13_gram148_left.bind (run row27034Orientation.signs 2 0xb4964260) = box27034_13_gram149_run0 :=
  box27034_13_gram149_run0_eq

private def box27034_13_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram149_run0 0 0 0 11 (45965854063984) false).map Grid.toRows)
private def box27034_13_gram149_left : Option (Grid 12) := box27034_13_gram149_leftRows.map Grid.ofRows
private theorem box27034_13_gram149_left_eq : splitChild? row27034Orientation.signs box27034_13_gram149_run0 0 0 0 11 (45965854063984) false = box27034_13_gram149_left := by decide +kernel

private def box27034_13_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram149_run0 0 0 0 11 (45965854063984) true).map Grid.toRows)
private def box27034_13_gram149_right : Option (Grid 12) := box27034_13_gram149_rightRows.map Grid.ofRows
private theorem box27034_13_gram149_right_eq : splitChild? row27034Orientation.signs box27034_13_gram149_run0 0 0 0 11 (45965854063984) true = box27034_13_gram149_right := by decide +kernel

private def box27034_13_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram149_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_13_gram150_run0 : Option (Grid 12) := box27034_13_gram150_run0Rows.map Grid.ofRows
private theorem box27034_13_gram150_run0_eq : (box27034_13_gram149_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_13_gram150_run0 := by decide +kernel

private theorem box27034_13_gram150_run : box27034_13_gram149_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_13_gram150_run0 :=
  box27034_13_gram150_run0_eq

private def box27034_13_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram150_run0 0 0 0 6 (95661427252294) false).map Grid.toRows)
private def box27034_13_gram150_left : Option (Grid 12) := box27034_13_gram150_leftRows.map Grid.ofRows
private theorem box27034_13_gram150_left_eq : splitChild? row27034Orientation.signs box27034_13_gram150_run0 0 0 0 6 (95661427252294) false = box27034_13_gram150_left := by decide +kernel

private def box27034_13_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram150_run0 0 0 0 6 (95661427252294) true).map Grid.toRows)
private def box27034_13_gram150_right : Option (Grid 12) := box27034_13_gram150_rightRows.map Grid.ofRows
private theorem box27034_13_gram150_right_eq : splitChild? row27034Orientation.signs box27034_13_gram150_run0 0 0 0 6 (95661427252294) true = box27034_13_gram150_right := by decide +kernel

private def box27034_13_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram150_left.bind (run row27034Orientation.signs 3 0x90b6b460b260))).map Grid.toRows)
private def box27034_13_gram151_run0 : Option (Grid 12) := box27034_13_gram151_run0Rows.map Grid.ofRows
private theorem box27034_13_gram151_run0_eq : (box27034_13_gram150_left.bind (run row27034Orientation.signs 3 0x90b6b460b260)) = box27034_13_gram151_run0 := by decide +kernel

private theorem box27034_13_gram151_run : box27034_13_gram150_left.bind (run row27034Orientation.signs 3 0x90b6b460b260) = box27034_13_gram151_run0 :=
  box27034_13_gram151_run0_eq

private def box27034_13_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram151_run0 0 0 4 6 (-186300274118918) false).map Grid.toRows)
private def box27034_13_gram151_left : Option (Grid 12) := box27034_13_gram151_leftRows.map Grid.ofRows
private theorem box27034_13_gram151_left_eq : splitChild? row27034Orientation.signs box27034_13_gram151_run0 0 0 4 6 (-186300274118918) false = box27034_13_gram151_left := by decide +kernel

private def box27034_13_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram151_run0 0 0 4 6 (-186300274118918) true).map Grid.toRows)
private def box27034_13_gram151_right : Option (Grid 12) := box27034_13_gram151_rightRows.map Grid.ofRows
private theorem box27034_13_gram151_right_eq : splitChild? row27034Orientation.signs box27034_13_gram151_run0 0 0 4 6 (-186300274118918) true = box27034_13_gram151_right := by decide +kernel

private def box27034_13_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram151_left.bind (run row27034Orientation.signs 5 0x429692b4b96442b0b496))).map Grid.toRows)
private def box27034_13_gram152_run0 : Option (Grid 12) := box27034_13_gram152_run0Rows.map Grid.ofRows
private theorem box27034_13_gram152_run0_eq : (box27034_13_gram151_left.bind (run row27034Orientation.signs 5 0x429692b4b96442b0b496)) = box27034_13_gram152_run0 := by decide +kernel

private theorem box27034_13_gram152_run : box27034_13_gram151_left.bind (run row27034Orientation.signs 5 0x429692b4b96442b0b496) = box27034_13_gram152_run0 :=
  box27034_13_gram152_run0_eq

def box27034_13_gram152 : Tree 12 := .close 5 0x429692b4b96442b0b496
private theorem box27034_13_gram152_checked : box27034_13_gram152.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram151_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram152_run (by decide +kernel)

private def box27034_13_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram151_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460))).map Grid.toRows)
private def box27034_13_gram153_run0 : Option (Grid 12) := box27034_13_gram153_run0Rows.map Grid.ofRows
private theorem box27034_13_gram153_run0_eq : (box27034_13_gram151_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460)) = box27034_13_gram153_run0 := by decide +kernel

private theorem box27034_13_gram153_run : box27034_13_gram151_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460) = box27034_13_gram153_run0 :=
  box27034_13_gram153_run0_eq

def box27034_13_gram153 : Tree 12 := .close 6 0x209692b490b4b96442b0b460
private theorem box27034_13_gram153_checked : box27034_13_gram153.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram151_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram153_run (by decide +kernel)

def box27034_13_gram151 : Tree 12 := .split 3 0x90b6b460b260 4 6 (-186300274118918) box27034_13_gram152 box27034_13_gram153
private theorem box27034_13_gram151_checked : box27034_13_gram151.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram150_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram151_run box27034_13_gram151_left_eq box27034_13_gram151_right_eq box27034_13_gram152_checked box27034_13_gram153_checked

private def box27034_13_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram150_right.bind (run row27034Orientation.signs 3 0x90b642b0b260))).map Grid.toRows)
private def box27034_13_gram154_run0 : Option (Grid 12) := box27034_13_gram154_run0Rows.map Grid.ofRows
private theorem box27034_13_gram154_run0_eq : (box27034_13_gram150_right.bind (run row27034Orientation.signs 3 0x90b642b0b260)) = box27034_13_gram154_run0 := by decide +kernel

private theorem box27034_13_gram154_run : box27034_13_gram150_right.bind (run row27034Orientation.signs 3 0x90b642b0b260) = box27034_13_gram154_run0 :=
  box27034_13_gram154_run0_eq

private def box27034_13_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram154_run0 0 0 4 6 (-186300274118918) false).map Grid.toRows)
private def box27034_13_gram154_left : Option (Grid 12) := box27034_13_gram154_leftRows.map Grid.ofRows
private theorem box27034_13_gram154_left_eq : splitChild? row27034Orientation.signs box27034_13_gram154_run0 0 0 4 6 (-186300274118918) false = box27034_13_gram154_left := by decide +kernel

private def box27034_13_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram154_run0 0 0 4 6 (-186300274118918) true).map Grid.toRows)
private def box27034_13_gram154_right : Option (Grid 12) := box27034_13_gram154_rightRows.map Grid.ofRows
private theorem box27034_13_gram154_right_eq : splitChild? row27034Orientation.signs box27034_13_gram154_run0 0 0 4 6 (-186300274118918) true = box27034_13_gram154_right := by decide +kernel

private def box27034_13_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram154_left.bind (run row27034Orientation.signs 11 0xb240429692b4b964423121b0b14092b6b496b964b460))).map Grid.toRows)
private def box27034_13_gram155_run0 : Option (Grid 12) := box27034_13_gram155_run0Rows.map Grid.ofRows
private theorem box27034_13_gram155_run0_eq : (box27034_13_gram154_left.bind (run row27034Orientation.signs 11 0xb240429692b4b964423121b0b14092b6b496b964b460)) = box27034_13_gram155_run0 := by decide +kernel

private theorem box27034_13_gram155_run : box27034_13_gram154_left.bind (run row27034Orientation.signs 11 0xb240429692b4b964423121b0b14092b6b496b964b460) = box27034_13_gram155_run0 :=
  box27034_13_gram155_run0_eq

def box27034_13_gram155 : Tree 12 := .close 11 0xb240429692b4b964423121b0b14092b6b496b964b460
private theorem box27034_13_gram155_checked : box27034_13_gram155.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram154_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram155_run (by decide +kernel)

private def box27034_13_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram154_right.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460))).map Grid.toRows)
private def box27034_13_gram156_run0 : Option (Grid 12) := box27034_13_gram156_run0Rows.map Grid.ofRows
private theorem box27034_13_gram156_run0_eq : (box27034_13_gram154_right.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460)) = box27034_13_gram156_run0 := by decide +kernel

private theorem box27034_13_gram156_run : box27034_13_gram154_right.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460) = box27034_13_gram156_run0 :=
  box27034_13_gram156_run0_eq

def box27034_13_gram156 : Tree 12 := .close 6 0xb960b92092b690b4b964b460
private theorem box27034_13_gram156_checked : box27034_13_gram156.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram154_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram156_run (by decide +kernel)

def box27034_13_gram154 : Tree 12 := .split 3 0x90b642b0b260 4 6 (-186300274118918) box27034_13_gram155 box27034_13_gram156
private theorem box27034_13_gram154_checked : box27034_13_gram154.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram150_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram154_run box27034_13_gram154_left_eq box27034_13_gram154_right_eq box27034_13_gram155_checked box27034_13_gram156_checked

def box27034_13_gram150 : Tree 12 := .split 1 0xb410 0 6 (95661427252294) box27034_13_gram151 box27034_13_gram154
private theorem box27034_13_gram150_checked : box27034_13_gram150.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram149_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram150_run box27034_13_gram150_left_eq box27034_13_gram150_right_eq box27034_13_gram151_checked box27034_13_gram154_checked

private def box27034_13_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram149_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_13_gram157_run0 : Option (Grid 12) := box27034_13_gram157_run0Rows.map Grid.ofRows
private theorem box27034_13_gram157_run0_eq : (box27034_13_gram149_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_13_gram157_run0 := by decide +kernel

private theorem box27034_13_gram157_run : box27034_13_gram149_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_13_gram157_run0 :=
  box27034_13_gram157_run0_eq

private def box27034_13_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram157_run0 0 0 0 6 (95661427252294) false).map Grid.toRows)
private def box27034_13_gram157_left : Option (Grid 12) := box27034_13_gram157_leftRows.map Grid.ofRows
private theorem box27034_13_gram157_left_eq : splitChild? row27034Orientation.signs box27034_13_gram157_run0 0 0 0 6 (95661427252294) false = box27034_13_gram157_left := by decide +kernel

private def box27034_13_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram157_run0 0 0 0 6 (95661427252294) true).map Grid.toRows)
private def box27034_13_gram157_right : Option (Grid 12) := box27034_13_gram157_rightRows.map Grid.ofRows
private theorem box27034_13_gram157_right_eq : splitChild? row27034Orientation.signs box27034_13_gram157_run0 0 0 0 6 (95661427252294) true = box27034_13_gram157_right := by decide +kernel

private def box27034_13_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram157_left.bind (run row27034Orientation.signs 3 0x90b6b460b260))).map Grid.toRows)
private def box27034_13_gram158_run0 : Option (Grid 12) := box27034_13_gram158_run0Rows.map Grid.ofRows
private theorem box27034_13_gram158_run0_eq : (box27034_13_gram157_left.bind (run row27034Orientation.signs 3 0x90b6b460b260)) = box27034_13_gram158_run0 := by decide +kernel

private theorem box27034_13_gram158_run : box27034_13_gram157_left.bind (run row27034Orientation.signs 3 0x90b6b460b260) = box27034_13_gram158_run0 :=
  box27034_13_gram158_run0_eq

private def box27034_13_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram158_run0 0 0 4 6 (-186300274118918) false).map Grid.toRows)
private def box27034_13_gram158_left : Option (Grid 12) := box27034_13_gram158_leftRows.map Grid.ofRows
private theorem box27034_13_gram158_left_eq : splitChild? row27034Orientation.signs box27034_13_gram158_run0 0 0 4 6 (-186300274118918) false = box27034_13_gram158_left := by decide +kernel

private def box27034_13_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram158_run0 0 0 4 6 (-186300274118918) true).map Grid.toRows)
private def box27034_13_gram158_right : Option (Grid 12) := box27034_13_gram158_rightRows.map Grid.ofRows
private theorem box27034_13_gram158_right_eq : splitChild? row27034Orientation.signs box27034_13_gram158_run0 0 0 4 6 (-186300274118918) true = box27034_13_gram158_right := by decide +kernel

private def box27034_13_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram158_left.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b496))).map Grid.toRows)
private def box27034_13_gram159_run0 : Option (Grid 12) := box27034_13_gram159_run0Rows.map Grid.ofRows
private theorem box27034_13_gram159_run0_eq : (box27034_13_gram158_left.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b496)) = box27034_13_gram159_run0 := by decide +kernel

private theorem box27034_13_gram159_run : box27034_13_gram158_left.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b496) = box27034_13_gram159_run0 :=
  box27034_13_gram159_run0_eq

def box27034_13_gram159 : Tree 12 := .close 6 0x209692b490b4b96442b0b496
private theorem box27034_13_gram159_checked : box27034_13_gram159.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram158_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram159_run (by decide +kernel)

private def box27034_13_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram158_right.bind (run row27034Orientation.signs 3 0xb094b964b460))).map Grid.toRows)
private def box27034_13_gram160_run0 : Option (Grid 12) := box27034_13_gram160_run0Rows.map Grid.ofRows
private theorem box27034_13_gram160_run0_eq : (box27034_13_gram158_right.bind (run row27034Orientation.signs 3 0xb094b964b460)) = box27034_13_gram160_run0 := by decide +kernel

private theorem box27034_13_gram160_run : box27034_13_gram158_right.bind (run row27034Orientation.signs 3 0xb094b964b460) = box27034_13_gram160_run0 :=
  box27034_13_gram160_run0_eq

def box27034_13_gram160 : Tree 12 := .close 3 0xb094b964b460
private theorem box27034_13_gram160_checked : box27034_13_gram160.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram158_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram160_run (by decide +kernel)

def box27034_13_gram158 : Tree 12 := .split 3 0x90b6b460b260 4 6 (-186300274118918) box27034_13_gram159 box27034_13_gram160
private theorem box27034_13_gram158_checked : box27034_13_gram158.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram157_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram158_run box27034_13_gram158_left_eq box27034_13_gram158_right_eq box27034_13_gram159_checked box27034_13_gram160_checked

private def box27034_13_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram157_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_13_gram161_run0 : Option (Grid 12) := box27034_13_gram161_run0Rows.map Grid.ofRows
private theorem box27034_13_gram161_run0_eq : (box27034_13_gram157_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_13_gram161_run0 := by decide +kernel

private theorem box27034_13_gram161_run : box27034_13_gram157_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_13_gram161_run0 :=
  box27034_13_gram161_run0_eq

private def box27034_13_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram161_run0 0 0 4 6 (-186300274118918) false).map Grid.toRows)
private def box27034_13_gram161_left : Option (Grid 12) := box27034_13_gram161_leftRows.map Grid.ofRows
private theorem box27034_13_gram161_left_eq : splitChild? row27034Orientation.signs box27034_13_gram161_run0 0 0 4 6 (-186300274118918) false = box27034_13_gram161_left := by decide +kernel

private def box27034_13_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram161_run0 0 0 4 6 (-186300274118918) true).map Grid.toRows)
private def box27034_13_gram161_right : Option (Grid 12) := box27034_13_gram161_rightRows.map Grid.ofRows
private theorem box27034_13_gram161_right_eq : splitChild? row27034Orientation.signs box27034_13_gram161_run0 0 0 4 6 (-186300274118918) true = box27034_13_gram161_right := by decide +kernel

private def box27034_13_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram161_left.bind (run row27034Orientation.signs 10 0x60949064906292b090b4b96490b6b496b964b460))).map Grid.toRows)
private def box27034_13_gram162_run0 : Option (Grid 12) := box27034_13_gram162_run0Rows.map Grid.ofRows
private theorem box27034_13_gram162_run0_eq : (box27034_13_gram161_left.bind (run row27034Orientation.signs 10 0x60949064906292b090b4b96490b6b496b964b460)) = box27034_13_gram162_run0 := by decide +kernel

private theorem box27034_13_gram162_run : box27034_13_gram161_left.bind (run row27034Orientation.signs 10 0x60949064906292b090b4b96490b6b496b964b460) = box27034_13_gram162_run0 :=
  box27034_13_gram162_run0_eq

def box27034_13_gram162 : Tree 12 := .close 10 0x60949064906292b090b4b96490b6b496b964b460
private theorem box27034_13_gram162_checked : box27034_13_gram162.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram161_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram162_run (by decide +kernel)

private def box27034_13_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram161_right.bind (run row27034Orientation.signs 5 0x429692b4b96442b0b460))).map Grid.toRows)
private def box27034_13_gram163_run0 : Option (Grid 12) := box27034_13_gram163_run0Rows.map Grid.ofRows
private theorem box27034_13_gram163_run0_eq : (box27034_13_gram161_right.bind (run row27034Orientation.signs 5 0x429692b4b96442b0b460)) = box27034_13_gram163_run0 := by decide +kernel

private theorem box27034_13_gram163_run : box27034_13_gram161_right.bind (run row27034Orientation.signs 5 0x429692b4b96442b0b460) = box27034_13_gram163_run0 :=
  box27034_13_gram163_run0_eq

def box27034_13_gram163 : Tree 12 := .close 5 0x429692b4b96442b0b460
private theorem box27034_13_gram163_checked : box27034_13_gram163.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram161_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram163_run (by decide +kernel)

def box27034_13_gram161 : Tree 12 := .split 1 0xb260 4 6 (-186300274118918) box27034_13_gram162 box27034_13_gram163
private theorem box27034_13_gram161_checked : box27034_13_gram161.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram157_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram161_run box27034_13_gram161_left_eq box27034_13_gram161_right_eq box27034_13_gram162_checked box27034_13_gram163_checked

def box27034_13_gram157 : Tree 12 := .split 1 0xb410 0 6 (95661427252294) box27034_13_gram158 box27034_13_gram161
private theorem box27034_13_gram157_checked : box27034_13_gram157.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram149_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram157_run box27034_13_gram157_left_eq box27034_13_gram157_right_eq box27034_13_gram158_checked box27034_13_gram161_checked

def box27034_13_gram149 : Tree 12 := .split 2 0xb4964260 0 11 (45965854063984) box27034_13_gram150 box27034_13_gram157
private theorem box27034_13_gram149_checked : box27034_13_gram149.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram148_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram149_run box27034_13_gram149_left_eq box27034_13_gram149_right_eq box27034_13_gram150_checked box27034_13_gram157_checked

private theorem box27034_13_gram164_run : box27034_13_gram148_right.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram148_right :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram148_right

private def box27034_13_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram148_right 0 0 0 11 (45965854063984) false).map Grid.toRows)
private def box27034_13_gram164_left : Option (Grid 12) := box27034_13_gram164_leftRows.map Grid.ofRows
private theorem box27034_13_gram164_left_eq : splitChild? row27034Orientation.signs box27034_13_gram148_right 0 0 0 11 (45965854063984) false = box27034_13_gram164_left := by decide +kernel

private def box27034_13_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram148_right 0 0 0 11 (45965854063984) true).map Grid.toRows)
private def box27034_13_gram164_right : Option (Grid 12) := box27034_13_gram164_rightRows.map Grid.ofRows
private theorem box27034_13_gram164_right_eq : splitChild? row27034Orientation.signs box27034_13_gram148_right 0 0 0 11 (45965854063984) true = box27034_13_gram164_right := by decide +kernel

private def box27034_13_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram164_left.bind (run row27034Orientation.signs 14 0x936463406350504165b054b0504154b0504154b050b1b340b140b460))).map Grid.toRows)
private def box27034_13_gram165_run0 : Option (Grid 12) := box27034_13_gram165_run0Rows.map Grid.ofRows
private theorem box27034_13_gram165_run0_eq : (box27034_13_gram164_left.bind (run row27034Orientation.signs 14 0x936463406350504165b054b0504154b0504154b050b1b340b140b460)) = box27034_13_gram165_run0 := by decide +kernel

private theorem box27034_13_gram165_run : box27034_13_gram164_left.bind (run row27034Orientation.signs 14 0x936463406350504165b054b0504154b0504154b050b1b340b140b460) = box27034_13_gram165_run0 :=
  box27034_13_gram165_run0_eq

private def box27034_13_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram165_run0 0 0 0 6 (95661427252294) false).map Grid.toRows)
private def box27034_13_gram165_left : Option (Grid 12) := box27034_13_gram165_leftRows.map Grid.ofRows
private theorem box27034_13_gram165_left_eq : splitChild? row27034Orientation.signs box27034_13_gram165_run0 0 0 0 6 (95661427252294) false = box27034_13_gram165_left := by decide +kernel

private def box27034_13_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram165_run0 0 0 0 6 (95661427252294) true).map Grid.toRows)
private def box27034_13_gram165_right : Option (Grid 12) := box27034_13_gram165_rightRows.map Grid.ofRows
private theorem box27034_13_gram165_right_eq : splitChild? row27034Orientation.signs box27034_13_gram165_run0 0 0 0 6 (95661427252294) true = box27034_13_gram165_right := by decide +kernel

private def box27034_13_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram165_left.bind (run row27034Orientation.signs 18 0x6294926492b3b96332b0b3406340b240b42064204296936492b3b96342b032b0b2606340))).map Grid.toRows)
private def box27034_13_gram166_run0 : Option (Grid 12) := box27034_13_gram166_run0Rows.map Grid.ofRows
private theorem box27034_13_gram166_run0_eq : (box27034_13_gram165_left.bind (run row27034Orientation.signs 18 0x6294926492b3b96332b0b3406340b240b42064204296936492b3b96342b032b0b2606340)) = box27034_13_gram166_run0 := by decide +kernel

private theorem box27034_13_gram166_run : box27034_13_gram165_left.bind (run row27034Orientation.signs 18 0x6294926492b3b96332b0b3406340b240b42064204296936492b3b96342b032b0b2606340) = box27034_13_gram166_run0 :=
  box27034_13_gram166_run0_eq

def box27034_13_gram166 : Tree 12 := .close 18 0x6294926492b3b96332b0b3406340b240b42064204296936492b3b96342b032b0b2606340
private theorem box27034_13_gram166_checked : box27034_13_gram166.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram165_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram166_run (by decide +kernel)

private def box27034_13_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram165_right.bind (run row27034Orientation.signs 8 0x6420429692b3b96342b032b0b2606340))).map Grid.toRows)
private def box27034_13_gram167_run0 : Option (Grid 12) := box27034_13_gram167_run0Rows.map Grid.ofRows
private theorem box27034_13_gram167_run0_eq : (box27034_13_gram165_right.bind (run row27034Orientation.signs 8 0x6420429692b3b96342b032b0b2606340)) = box27034_13_gram167_run0 := by decide +kernel

private theorem box27034_13_gram167_run : box27034_13_gram165_right.bind (run row27034Orientation.signs 8 0x6420429692b3b96342b032b0b2606340) = box27034_13_gram167_run0 :=
  box27034_13_gram167_run0_eq

def box27034_13_gram167 : Tree 12 := .close 8 0x6420429692b3b96342b032b0b2606340
private theorem box27034_13_gram167_checked : box27034_13_gram167.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram165_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram167_run (by decide +kernel)

def box27034_13_gram165 : Tree 12 := .split 14 0x936463406350504165b054b0504154b0504154b050b1b340b140b460 0 6 (95661427252294) box27034_13_gram166 box27034_13_gram167
private theorem box27034_13_gram165_checked : box27034_13_gram165.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram164_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram165_run box27034_13_gram165_left_eq box27034_13_gram165_right_eq box27034_13_gram166_checked box27034_13_gram167_checked

private def box27034_13_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram164_right.bind (run row27034Orientation.signs 10 0x936463406350504165b054b050b1b340b140b460))).map Grid.toRows)
private def box27034_13_gram168_run0 : Option (Grid 12) := box27034_13_gram168_run0Rows.map Grid.ofRows
private theorem box27034_13_gram168_run0_eq : (box27034_13_gram164_right.bind (run row27034Orientation.signs 10 0x936463406350504165b054b050b1b340b140b460)) = box27034_13_gram168_run0 := by decide +kernel

private theorem box27034_13_gram168_run : box27034_13_gram164_right.bind (run row27034Orientation.signs 10 0x936463406350504165b054b050b1b340b140b460) = box27034_13_gram168_run0 :=
  box27034_13_gram168_run0_eq

private def box27034_13_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram168_run0 0 0 0 6 (95661427252294) false).map Grid.toRows)
private def box27034_13_gram168_left : Option (Grid 12) := box27034_13_gram168_leftRows.map Grid.ofRows
private theorem box27034_13_gram168_left_eq : splitChild? row27034Orientation.signs box27034_13_gram168_run0 0 0 0 6 (95661427252294) false = box27034_13_gram168_left := by decide +kernel

private def box27034_13_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram168_run0 0 0 0 6 (95661427252294) true).map Grid.toRows)
private def box27034_13_gram168_right : Option (Grid 12) := box27034_13_gram168_rightRows.map Grid.ofRows
private theorem box27034_13_gram168_right_eq : splitChild? row27034Orientation.signs box27034_13_gram168_run0 0 0 0 6 (95661427252294) true = box27034_13_gram168_right := by decide +kernel

private def box27034_13_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram168_left.bind (run row27034Orientation.signs 7 0x429692b3b96342b032b0b2606340))).map Grid.toRows)
private def box27034_13_gram169_run0 : Option (Grid 12) := box27034_13_gram169_run0Rows.map Grid.ofRows
private theorem box27034_13_gram169_run0_eq : (box27034_13_gram168_left.bind (run row27034Orientation.signs 7 0x429692b3b96342b032b0b2606340)) = box27034_13_gram169_run0 := by decide +kernel

private theorem box27034_13_gram169_run : box27034_13_gram168_left.bind (run row27034Orientation.signs 7 0x429692b3b96342b032b0b2606340) = box27034_13_gram169_run0 :=
  box27034_13_gram169_run0_eq

def box27034_13_gram169 : Tree 12 := .close 7 0x429692b3b96342b032b0b2606340
private theorem box27034_13_gram169_checked : box27034_13_gram169.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram168_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram169_run (by decide +kernel)

private def box27034_13_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram168_right.bind (run row27034Orientation.signs 6 0x429692b3b96342b032b0b260))).map Grid.toRows)
private def box27034_13_gram170_run0 : Option (Grid 12) := box27034_13_gram170_run0Rows.map Grid.ofRows
private theorem box27034_13_gram170_run0_eq : (box27034_13_gram168_right.bind (run row27034Orientation.signs 6 0x429692b3b96342b032b0b260)) = box27034_13_gram170_run0 := by decide +kernel

private theorem box27034_13_gram170_run : box27034_13_gram168_right.bind (run row27034Orientation.signs 6 0x429692b3b96342b032b0b260) = box27034_13_gram170_run0 :=
  box27034_13_gram170_run0_eq

def box27034_13_gram170 : Tree 12 := .close 6 0x429692b3b96342b032b0b260
private theorem box27034_13_gram170_checked : box27034_13_gram170.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram168_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram170_run (by decide +kernel)

def box27034_13_gram168 : Tree 12 := .split 10 0x936463406350504165b054b050b1b340b140b460 0 6 (95661427252294) box27034_13_gram169 box27034_13_gram170
private theorem box27034_13_gram168_checked : box27034_13_gram168.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram164_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram168_run box27034_13_gram168_left_eq box27034_13_gram168_right_eq box27034_13_gram169_checked box27034_13_gram170_checked

def box27034_13_gram164 : Tree 12 := .split 0 0x0 0 11 (45965854063984) box27034_13_gram165 box27034_13_gram168
private theorem box27034_13_gram164_checked : box27034_13_gram164.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram148_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram164_run box27034_13_gram164_left_eq box27034_13_gram164_right_eq box27034_13_gram165_checked box27034_13_gram168_checked

def box27034_13_gram148 : Tree 12 := .split 0 0x0 4 6 (-163640562402262) box27034_13_gram149 box27034_13_gram164
private theorem box27034_13_gram148_checked : box27034_13_gram148.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram144_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram148_run box27034_13_gram148_left_eq box27034_13_gram148_right_eq box27034_13_gram149_checked box27034_13_gram164_checked

def box27034_13_gram144 : Tree 12 := .split 1 0xb410 0 6 (73001715535639) box27034_13_gram145 box27034_13_gram148
private theorem box27034_13_gram144_checked : box27034_13_gram144.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram143_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram144_run box27034_13_gram144_left_eq box27034_13_gram144_right_eq box27034_13_gram145_checked box27034_13_gram148_checked

private theorem box27034_13_gram171_run : box27034_13_gram143_right.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram143_right :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram143_right

private def box27034_13_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram143_right 0 0 0 6 (73001715535639) false).map Grid.toRows)
private def box27034_13_gram171_left : Option (Grid 12) := box27034_13_gram171_leftRows.map Grid.ofRows
private theorem box27034_13_gram171_left_eq : splitChild? row27034Orientation.signs box27034_13_gram143_right 0 0 0 6 (73001715535639) false = box27034_13_gram171_left := by decide +kernel

private def box27034_13_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram143_right 0 0 0 6 (73001715535639) true).map Grid.toRows)
private def box27034_13_gram171_right : Option (Grid 12) := box27034_13_gram171_rightRows.map Grid.ofRows
private theorem box27034_13_gram171_right_eq : splitChild? row27034Orientation.signs box27034_13_gram143_right 0 0 0 6 (73001715535639) true = box27034_13_gram171_right := by decide +kernel

private theorem box27034_13_gram172_run : box27034_13_gram171_left.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram171_left :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram171_left

private def box27034_13_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram171_left 0 0 4 6 (-163640562402262) false).map Grid.toRows)
private def box27034_13_gram172_left : Option (Grid 12) := box27034_13_gram172_leftRows.map Grid.ofRows
private theorem box27034_13_gram172_left_eq : splitChild? row27034Orientation.signs box27034_13_gram171_left 0 0 4 6 (-163640562402262) false = box27034_13_gram172_left := by decide +kernel

private def box27034_13_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram171_left 0 0 4 6 (-163640562402262) true).map Grid.toRows)
private def box27034_13_gram172_right : Option (Grid 12) := box27034_13_gram172_rightRows.map Grid.ofRows
private theorem box27034_13_gram172_right_eq : splitChild? row27034Orientation.signs box27034_13_gram171_left 0 0 4 6 (-163640562402262) true = box27034_13_gram172_right := by decide +kernel

private def box27034_13_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram172_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_13_gram173_run0 : Option (Grid 12) := box27034_13_gram173_run0Rows.map Grid.ofRows
private theorem box27034_13_gram173_run0_eq : (box27034_13_gram172_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_13_gram173_run0 := by decide +kernel

private theorem box27034_13_gram173_run : box27034_13_gram172_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_13_gram173_run0 :=
  box27034_13_gram173_run0_eq

private def box27034_13_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram173_run0 0 0 0 11 (92535605998724) false).map Grid.toRows)
private def box27034_13_gram173_left : Option (Grid 12) := box27034_13_gram173_leftRows.map Grid.ofRows
private theorem box27034_13_gram173_left_eq : splitChild? row27034Orientation.signs box27034_13_gram173_run0 0 0 0 11 (92535605998724) false = box27034_13_gram173_left := by decide +kernel

private def box27034_13_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram173_run0 0 0 0 11 (92535605998724) true).map Grid.toRows)
private def box27034_13_gram173_right : Option (Grid 12) := box27034_13_gram173_rightRows.map Grid.ofRows
private theorem box27034_13_gram173_right_eq : splitChild? row27034Orientation.signs box27034_13_gram173_run0 0 0 0 11 (92535605998724) true = box27034_13_gram173_right := by decide +kernel

private def box27034_13_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram173_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_13_gram174_run0 : Option (Grid 12) := box27034_13_gram174_run0Rows.map Grid.ofRows
private theorem box27034_13_gram174_run0_eq : (box27034_13_gram173_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_13_gram174_run0 := by decide +kernel

private theorem box27034_13_gram174_run : box27034_13_gram173_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_13_gram174_run0 :=
  box27034_13_gram174_run0_eq

private def box27034_13_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram174_run0 0 0 0 6 (50342003818983) false).map Grid.toRows)
private def box27034_13_gram174_left : Option (Grid 12) := box27034_13_gram174_leftRows.map Grid.ofRows
private theorem box27034_13_gram174_left_eq : splitChild? row27034Orientation.signs box27034_13_gram174_run0 0 0 0 6 (50342003818983) false = box27034_13_gram174_left := by decide +kernel

private def box27034_13_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram174_run0 0 0 0 6 (50342003818983) true).map Grid.toRows)
private def box27034_13_gram174_right : Option (Grid 12) := box27034_13_gram174_rightRows.map Grid.ofRows
private theorem box27034_13_gram174_right_eq : splitChild? row27034Orientation.signs box27034_13_gram174_run0 0 0 0 6 (50342003818983) true = box27034_13_gram174_right := by decide +kernel

private def box27034_13_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram174_left.bind (run row27034Orientation.signs 3 0xb49664b0b460))).map Grid.toRows)
private def box27034_13_gram175_run0 : Option (Grid 12) := box27034_13_gram175_run0Rows.map Grid.ofRows
private theorem box27034_13_gram175_run0_eq : (box27034_13_gram174_left.bind (run row27034Orientation.signs 3 0xb49664b0b460)) = box27034_13_gram175_run0 := by decide +kernel

private theorem box27034_13_gram175_run : box27034_13_gram174_left.bind (run row27034Orientation.signs 3 0xb49664b0b460) = box27034_13_gram175_run0 :=
  box27034_13_gram175_run0_eq

def box27034_13_gram175 : Tree 12 := .close 3 0xb49664b0b460
private theorem box27034_13_gram175_checked : box27034_13_gram175.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram174_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram175_run (by decide +kernel)

private def box27034_13_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram174_right.bind (run row27034Orientation.signs 6 0xb46064b9b496b96464b0b460))).map Grid.toRows)
private def box27034_13_gram176_run0 : Option (Grid 12) := box27034_13_gram176_run0Rows.map Grid.ofRows
private theorem box27034_13_gram176_run0_eq : (box27034_13_gram174_right.bind (run row27034Orientation.signs 6 0xb46064b9b496b96464b0b460)) = box27034_13_gram176_run0 := by decide +kernel

private theorem box27034_13_gram176_run : box27034_13_gram174_right.bind (run row27034Orientation.signs 6 0xb46064b9b496b96464b0b460) = box27034_13_gram176_run0 :=
  box27034_13_gram176_run0_eq

def box27034_13_gram176 : Tree 12 := .close 6 0xb46064b9b496b96464b0b460
private theorem box27034_13_gram176_checked : box27034_13_gram176.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram174_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram176_run (by decide +kernel)

def box27034_13_gram174 : Tree 12 := .split 1 0xb410 0 6 (50342003818983) box27034_13_gram175 box27034_13_gram176
private theorem box27034_13_gram174_checked : box27034_13_gram174.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram173_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram174_run box27034_13_gram174_left_eq box27034_13_gram174_right_eq box27034_13_gram175_checked box27034_13_gram176_checked

private def box27034_13_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram173_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_13_gram177_run0 : Option (Grid 12) := box27034_13_gram177_run0Rows.map Grid.ofRows
private theorem box27034_13_gram177_run0_eq : (box27034_13_gram173_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_13_gram177_run0 := by decide +kernel

private theorem box27034_13_gram177_run : box27034_13_gram173_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_13_gram177_run0 :=
  box27034_13_gram177_run0_eq

private def box27034_13_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram177_run0 0 0 0 6 (50342003818983) false).map Grid.toRows)
private def box27034_13_gram177_left : Option (Grid 12) := box27034_13_gram177_leftRows.map Grid.ofRows
private theorem box27034_13_gram177_left_eq : splitChild? row27034Orientation.signs box27034_13_gram177_run0 0 0 0 6 (50342003818983) false = box27034_13_gram177_left := by decide +kernel

private def box27034_13_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram177_run0 0 0 0 6 (50342003818983) true).map Grid.toRows)
private def box27034_13_gram177_right : Option (Grid 12) := box27034_13_gram177_rightRows.map Grid.ofRows
private theorem box27034_13_gram177_right_eq : splitChild? row27034Orientation.signs box27034_13_gram177_run0 0 0 0 6 (50342003818983) true = box27034_13_gram177_right := by decide +kernel

private theorem box27034_13_gram178_run : box27034_13_gram177_left.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram177_left :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram177_left

private def box27034_13_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram177_left 0 0 4 6 (-186300274118918) false).map Grid.toRows)
private def box27034_13_gram178_left : Option (Grid 12) := box27034_13_gram178_leftRows.map Grid.ofRows
private theorem box27034_13_gram178_left_eq : splitChild? row27034Orientation.signs box27034_13_gram177_left 0 0 4 6 (-186300274118918) false = box27034_13_gram178_left := by decide +kernel

private def box27034_13_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram177_left 0 0 4 6 (-186300274118918) true).map Grid.toRows)
private def box27034_13_gram178_right : Option (Grid 12) := box27034_13_gram178_rightRows.map Grid.ofRows
private theorem box27034_13_gram178_right_eq : splitChild? row27034Orientation.signs box27034_13_gram177_left 0 0 4 6 (-186300274118918) true = box27034_13_gram178_right := by decide +kernel

private def box27034_13_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram178_left.bind (run row27034Orientation.signs 3 0x64b0b460b496))).map Grid.toRows)
private def box27034_13_gram179_run0 : Option (Grid 12) := box27034_13_gram179_run0Rows.map Grid.ofRows
private theorem box27034_13_gram179_run0_eq : (box27034_13_gram178_left.bind (run row27034Orientation.signs 3 0x64b0b460b496)) = box27034_13_gram179_run0 := by decide +kernel

private theorem box27034_13_gram179_run : box27034_13_gram178_left.bind (run row27034Orientation.signs 3 0x64b0b460b496) = box27034_13_gram179_run0 :=
  box27034_13_gram179_run0_eq

def box27034_13_gram179 : Tree 12 := .close 3 0x64b0b460b496
private theorem box27034_13_gram179_checked : box27034_13_gram179.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram178_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram179_run (by decide +kernel)

private def box27034_13_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram178_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_13_gram180_run0 : Option (Grid 12) := box27034_13_gram180_run0Rows.map Grid.ofRows
private theorem box27034_13_gram180_run0_eq : (box27034_13_gram178_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_13_gram180_run0 := by decide +kernel

private theorem box27034_13_gram180_run : box27034_13_gram178_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_13_gram180_run0 :=
  box27034_13_gram180_run0_eq

def box27034_13_gram180 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_13_gram180_checked : box27034_13_gram180.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram178_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram180_run (by decide +kernel)

def box27034_13_gram178 : Tree 12 := .split 0 0x0 4 6 (-186300274118918) box27034_13_gram179 box27034_13_gram180
private theorem box27034_13_gram178_checked : box27034_13_gram178.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram177_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram178_run box27034_13_gram178_left_eq box27034_13_gram178_right_eq box27034_13_gram179_checked box27034_13_gram180_checked

private theorem box27034_13_gram181_run : box27034_13_gram177_right.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram177_right :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram177_right

private def box27034_13_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram177_right 0 0 4 6 (-186300274118918) false).map Grid.toRows)
private def box27034_13_gram181_left : Option (Grid 12) := box27034_13_gram181_leftRows.map Grid.ofRows
private theorem box27034_13_gram181_left_eq : splitChild? row27034Orientation.signs box27034_13_gram177_right 0 0 4 6 (-186300274118918) false = box27034_13_gram181_left := by decide +kernel

private def box27034_13_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram177_right 0 0 4 6 (-186300274118918) true).map Grid.toRows)
private def box27034_13_gram181_right : Option (Grid 12) := box27034_13_gram181_rightRows.map Grid.ofRows
private theorem box27034_13_gram181_right_eq : splitChild? row27034Orientation.signs box27034_13_gram177_right 0 0 4 6 (-186300274118918) true = box27034_13_gram181_right := by decide +kernel

private def box27034_13_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram181_left.bind (run row27034Orientation.signs 3 0xb041b460b496))).map Grid.toRows)
private def box27034_13_gram182_run0 : Option (Grid 12) := box27034_13_gram182_run0Rows.map Grid.ofRows
private theorem box27034_13_gram182_run0_eq : (box27034_13_gram181_left.bind (run row27034Orientation.signs 3 0xb041b460b496)) = box27034_13_gram182_run0 := by decide +kernel

private theorem box27034_13_gram182_run : box27034_13_gram181_left.bind (run row27034Orientation.signs 3 0xb041b460b496) = box27034_13_gram182_run0 :=
  box27034_13_gram182_run0_eq

def box27034_13_gram182 : Tree 12 := .close 3 0xb041b460b496
private theorem box27034_13_gram182_checked : box27034_13_gram182.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram181_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram182_run (by decide +kernel)

private def box27034_13_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram181_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_13_gram183_run0 : Option (Grid 12) := box27034_13_gram183_run0Rows.map Grid.ofRows
private theorem box27034_13_gram183_run0_eq : (box27034_13_gram181_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_13_gram183_run0 := by decide +kernel

private theorem box27034_13_gram183_run : box27034_13_gram181_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_13_gram183_run0 :=
  box27034_13_gram183_run0_eq

def box27034_13_gram183 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_13_gram183_checked : box27034_13_gram183.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram181_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram183_run (by decide +kernel)

def box27034_13_gram181 : Tree 12 := .split 0 0x0 4 6 (-186300274118918) box27034_13_gram182 box27034_13_gram183
private theorem box27034_13_gram181_checked : box27034_13_gram181.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram177_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram181_run box27034_13_gram181_left_eq box27034_13_gram181_right_eq box27034_13_gram182_checked box27034_13_gram183_checked

def box27034_13_gram177 : Tree 12 := .split 1 0xb410 0 6 (50342003818983) box27034_13_gram178 box27034_13_gram181
private theorem box27034_13_gram177_checked : box27034_13_gram177.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram173_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram177_run box27034_13_gram177_left_eq box27034_13_gram177_right_eq box27034_13_gram178_checked box27034_13_gram181_checked

def box27034_13_gram173 : Tree 12 := .split 1 0xb496 0 11 (92535605998724) box27034_13_gram174 box27034_13_gram177
private theorem box27034_13_gram173_checked : box27034_13_gram173.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram172_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram173_run box27034_13_gram173_left_eq box27034_13_gram173_right_eq box27034_13_gram174_checked box27034_13_gram177_checked

private theorem box27034_13_gram184_run : box27034_13_gram172_right.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram172_right :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram172_right

private def box27034_13_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram172_right 0 0 0 11 (92535605998724) false).map Grid.toRows)
private def box27034_13_gram184_left : Option (Grid 12) := box27034_13_gram184_leftRows.map Grid.ofRows
private theorem box27034_13_gram184_left_eq : splitChild? row27034Orientation.signs box27034_13_gram172_right 0 0 0 11 (92535605998724) false = box27034_13_gram184_left := by decide +kernel

private def box27034_13_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram172_right 0 0 0 11 (92535605998724) true).map Grid.toRows)
private def box27034_13_gram184_right : Option (Grid 12) := box27034_13_gram184_rightRows.map Grid.ofRows
private theorem box27034_13_gram184_right_eq : splitChild? row27034Orientation.signs box27034_13_gram172_right 0 0 0 11 (92535605998724) true = box27034_13_gram184_right := by decide +kernel

private def box27034_13_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram184_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_13_gram185_run0 : Option (Grid 12) := box27034_13_gram185_run0Rows.map Grid.ofRows
private theorem box27034_13_gram185_run0_eq : (box27034_13_gram184_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_13_gram185_run0 := by decide +kernel

private theorem box27034_13_gram185_run : box27034_13_gram184_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_13_gram185_run0 :=
  box27034_13_gram185_run0_eq

private def box27034_13_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram185_run0 0 0 0 6 (50342003818983) false).map Grid.toRows)
private def box27034_13_gram185_left : Option (Grid 12) := box27034_13_gram185_leftRows.map Grid.ofRows
private theorem box27034_13_gram185_left_eq : splitChild? row27034Orientation.signs box27034_13_gram185_run0 0 0 0 6 (50342003818983) false = box27034_13_gram185_left := by decide +kernel

private def box27034_13_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram185_run0 0 0 0 6 (50342003818983) true).map Grid.toRows)
private def box27034_13_gram185_right : Option (Grid 12) := box27034_13_gram185_rightRows.map Grid.ofRows
private theorem box27034_13_gram185_right_eq : splitChild? row27034Orientation.signs box27034_13_gram185_run0 0 0 0 6 (50342003818983) true = box27034_13_gram185_right := by decide +kernel

private def box27034_13_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram185_left.bind (run row27034Orientation.signs 3 0xb49664b0b460))).map Grid.toRows)
private def box27034_13_gram186_run0 : Option (Grid 12) := box27034_13_gram186_run0Rows.map Grid.ofRows
private theorem box27034_13_gram186_run0_eq : (box27034_13_gram185_left.bind (run row27034Orientation.signs 3 0xb49664b0b460)) = box27034_13_gram186_run0 := by decide +kernel

private theorem box27034_13_gram186_run : box27034_13_gram185_left.bind (run row27034Orientation.signs 3 0xb49664b0b460) = box27034_13_gram186_run0 :=
  box27034_13_gram186_run0_eq

def box27034_13_gram186 : Tree 12 := .close 3 0xb49664b0b460
private theorem box27034_13_gram186_checked : box27034_13_gram186.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram185_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram186_run (by decide +kernel)

private def box27034_13_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram185_right.bind (run row27034Orientation.signs 3 0xb49664b0b460))).map Grid.toRows)
private def box27034_13_gram187_run0 : Option (Grid 12) := box27034_13_gram187_run0Rows.map Grid.ofRows
private theorem box27034_13_gram187_run0_eq : (box27034_13_gram185_right.bind (run row27034Orientation.signs 3 0xb49664b0b460)) = box27034_13_gram187_run0 := by decide +kernel

private theorem box27034_13_gram187_run : box27034_13_gram185_right.bind (run row27034Orientation.signs 3 0xb49664b0b460) = box27034_13_gram187_run0 :=
  box27034_13_gram187_run0_eq

def box27034_13_gram187 : Tree 12 := .close 3 0xb49664b0b460
private theorem box27034_13_gram187_checked : box27034_13_gram187.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram185_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram187_run (by decide +kernel)

def box27034_13_gram185 : Tree 12 := .split 1 0xb410 0 6 (50342003818983) box27034_13_gram186 box27034_13_gram187
private theorem box27034_13_gram185_checked : box27034_13_gram185.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram184_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram185_run box27034_13_gram185_left_eq box27034_13_gram185_right_eq box27034_13_gram186_checked box27034_13_gram187_checked

private def box27034_13_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram184_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_13_gram188_run0 : Option (Grid 12) := box27034_13_gram188_run0Rows.map Grid.ofRows
private theorem box27034_13_gram188_run0_eq : (box27034_13_gram184_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_13_gram188_run0 := by decide +kernel

private theorem box27034_13_gram188_run : box27034_13_gram184_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_13_gram188_run0 :=
  box27034_13_gram188_run0_eq

private def box27034_13_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram188_run0 0 0 0 6 (50342003818983) false).map Grid.toRows)
private def box27034_13_gram188_left : Option (Grid 12) := box27034_13_gram188_leftRows.map Grid.ofRows
private theorem box27034_13_gram188_left_eq : splitChild? row27034Orientation.signs box27034_13_gram188_run0 0 0 0 6 (50342003818983) false = box27034_13_gram188_left := by decide +kernel

private def box27034_13_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram188_run0 0 0 0 6 (50342003818983) true).map Grid.toRows)
private def box27034_13_gram188_right : Option (Grid 12) := box27034_13_gram188_rightRows.map Grid.ofRows
private theorem box27034_13_gram188_right_eq : splitChild? row27034Orientation.signs box27034_13_gram188_run0 0 0 0 6 (50342003818983) true = box27034_13_gram188_right := by decide +kernel

private theorem box27034_13_gram189_run : box27034_13_gram188_left.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram188_left :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram188_left

private def box27034_13_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram188_left 0 0 4 6 (-140980850685607) false).map Grid.toRows)
private def box27034_13_gram189_left : Option (Grid 12) := box27034_13_gram189_leftRows.map Grid.ofRows
private theorem box27034_13_gram189_left_eq : splitChild? row27034Orientation.signs box27034_13_gram188_left 0 0 4 6 (-140980850685607) false = box27034_13_gram189_left := by decide +kernel

private def box27034_13_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram188_left 0 0 4 6 (-140980850685607) true).map Grid.toRows)
private def box27034_13_gram189_right : Option (Grid 12) := box27034_13_gram189_rightRows.map Grid.ofRows
private theorem box27034_13_gram189_right_eq : splitChild? row27034Orientation.signs box27034_13_gram188_left 0 0 4 6 (-140980850685607) true = box27034_13_gram189_right := by decide +kernel

private def box27034_13_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram189_left.bind (run row27034Orientation.signs 3 0x64b0b460b496))).map Grid.toRows)
private def box27034_13_gram190_run0 : Option (Grid 12) := box27034_13_gram190_run0Rows.map Grid.ofRows
private theorem box27034_13_gram190_run0_eq : (box27034_13_gram189_left.bind (run row27034Orientation.signs 3 0x64b0b460b496)) = box27034_13_gram190_run0 := by decide +kernel

private theorem box27034_13_gram190_run : box27034_13_gram189_left.bind (run row27034Orientation.signs 3 0x64b0b460b496) = box27034_13_gram190_run0 :=
  box27034_13_gram190_run0_eq

def box27034_13_gram190 : Tree 12 := .close 3 0x64b0b460b496
private theorem box27034_13_gram190_checked : box27034_13_gram190.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram189_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram190_run (by decide +kernel)

private def box27034_13_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram189_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_13_gram191_run0 : Option (Grid 12) := box27034_13_gram191_run0Rows.map Grid.ofRows
private theorem box27034_13_gram191_run0_eq : (box27034_13_gram189_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_13_gram191_run0 := by decide +kernel

private theorem box27034_13_gram191_run : box27034_13_gram189_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_13_gram191_run0 :=
  box27034_13_gram191_run0_eq

def box27034_13_gram191 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_13_gram191_checked : box27034_13_gram191.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram189_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram191_run (by decide +kernel)

def box27034_13_gram189 : Tree 12 := .split 0 0x0 4 6 (-140980850685607) box27034_13_gram190 box27034_13_gram191
private theorem box27034_13_gram189_checked : box27034_13_gram189.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram188_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram189_run box27034_13_gram189_left_eq box27034_13_gram189_right_eq box27034_13_gram190_checked box27034_13_gram191_checked

private theorem box27034_13_gram192_run : box27034_13_gram188_right.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram188_right :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram188_right

private def box27034_13_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram188_right 0 0 4 6 (-140980850685607) false).map Grid.toRows)
private def box27034_13_gram192_left : Option (Grid 12) := box27034_13_gram192_leftRows.map Grid.ofRows
private theorem box27034_13_gram192_left_eq : splitChild? row27034Orientation.signs box27034_13_gram188_right 0 0 4 6 (-140980850685607) false = box27034_13_gram192_left := by decide +kernel

private def box27034_13_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram188_right 0 0 4 6 (-140980850685607) true).map Grid.toRows)
private def box27034_13_gram192_right : Option (Grid 12) := box27034_13_gram192_rightRows.map Grid.ofRows
private theorem box27034_13_gram192_right_eq : splitChild? row27034Orientation.signs box27034_13_gram188_right 0 0 4 6 (-140980850685607) true = box27034_13_gram192_right := by decide +kernel

private def box27034_13_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram192_left.bind (run row27034Orientation.signs 3 0x64b0b460b496))).map Grid.toRows)
private def box27034_13_gram193_run0 : Option (Grid 12) := box27034_13_gram193_run0Rows.map Grid.ofRows
private theorem box27034_13_gram193_run0_eq : (box27034_13_gram192_left.bind (run row27034Orientation.signs 3 0x64b0b460b496)) = box27034_13_gram193_run0 := by decide +kernel

private theorem box27034_13_gram193_run : box27034_13_gram192_left.bind (run row27034Orientation.signs 3 0x64b0b460b496) = box27034_13_gram193_run0 :=
  box27034_13_gram193_run0_eq

def box27034_13_gram193 : Tree 12 := .close 3 0x64b0b460b496
private theorem box27034_13_gram193_checked : box27034_13_gram193.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram192_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram193_run (by decide +kernel)

private def box27034_13_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram192_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_13_gram194_run0 : Option (Grid 12) := box27034_13_gram194_run0Rows.map Grid.ofRows
private theorem box27034_13_gram194_run0_eq : (box27034_13_gram192_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_13_gram194_run0 := by decide +kernel

private theorem box27034_13_gram194_run : box27034_13_gram192_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_13_gram194_run0 :=
  box27034_13_gram194_run0_eq

def box27034_13_gram194 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_13_gram194_checked : box27034_13_gram194.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram192_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram194_run (by decide +kernel)

def box27034_13_gram192 : Tree 12 := .split 0 0x0 4 6 (-140980850685607) box27034_13_gram193 box27034_13_gram194
private theorem box27034_13_gram192_checked : box27034_13_gram192.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram188_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram192_run box27034_13_gram192_left_eq box27034_13_gram192_right_eq box27034_13_gram193_checked box27034_13_gram194_checked

def box27034_13_gram188 : Tree 12 := .split 1 0xb410 0 6 (50342003818983) box27034_13_gram189 box27034_13_gram192
private theorem box27034_13_gram188_checked : box27034_13_gram188.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram184_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram188_run box27034_13_gram188_left_eq box27034_13_gram188_right_eq box27034_13_gram189_checked box27034_13_gram192_checked

def box27034_13_gram184 : Tree 12 := .split 0 0x0 0 11 (92535605998724) box27034_13_gram185 box27034_13_gram188
private theorem box27034_13_gram184_checked : box27034_13_gram184.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram172_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram184_run box27034_13_gram184_left_eq box27034_13_gram184_right_eq box27034_13_gram185_checked box27034_13_gram188_checked

def box27034_13_gram172 : Tree 12 := .split 0 0x0 4 6 (-163640562402262) box27034_13_gram173 box27034_13_gram184
private theorem box27034_13_gram172_checked : box27034_13_gram172.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram171_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram172_run box27034_13_gram172_left_eq box27034_13_gram172_right_eq box27034_13_gram173_checked box27034_13_gram184_checked

private theorem box27034_13_gram195_run : box27034_13_gram171_right.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram171_right :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram171_right

private def box27034_13_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram171_right 0 0 4 6 (-163640562402262) false).map Grid.toRows)
private def box27034_13_gram195_left : Option (Grid 12) := box27034_13_gram195_leftRows.map Grid.ofRows
private theorem box27034_13_gram195_left_eq : splitChild? row27034Orientation.signs box27034_13_gram171_right 0 0 4 6 (-163640562402262) false = box27034_13_gram195_left := by decide +kernel

private def box27034_13_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram171_right 0 0 4 6 (-163640562402262) true).map Grid.toRows)
private def box27034_13_gram195_right : Option (Grid 12) := box27034_13_gram195_rightRows.map Grid.ofRows
private theorem box27034_13_gram195_right_eq : splitChild? row27034Orientation.signs box27034_13_gram171_right 0 0 4 6 (-163640562402262) true = box27034_13_gram195_right := by decide +kernel

private def box27034_13_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram195_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_13_gram196_run0 : Option (Grid 12) := box27034_13_gram196_run0Rows.map Grid.ofRows
private theorem box27034_13_gram196_run0_eq : (box27034_13_gram195_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_13_gram196_run0 := by decide +kernel

private theorem box27034_13_gram196_run : box27034_13_gram195_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_13_gram196_run0 :=
  box27034_13_gram196_run0_eq

private def box27034_13_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram196_run0 0 0 0 11 (92535605998724) false).map Grid.toRows)
private def box27034_13_gram196_left : Option (Grid 12) := box27034_13_gram196_leftRows.map Grid.ofRows
private theorem box27034_13_gram196_left_eq : splitChild? row27034Orientation.signs box27034_13_gram196_run0 0 0 0 11 (92535605998724) false = box27034_13_gram196_left := by decide +kernel

private def box27034_13_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram196_run0 0 0 0 11 (92535605998724) true).map Grid.toRows)
private def box27034_13_gram196_right : Option (Grid 12) := box27034_13_gram196_rightRows.map Grid.ofRows
private theorem box27034_13_gram196_right_eq : splitChild? row27034Orientation.signs box27034_13_gram196_run0 0 0 0 11 (92535605998724) true = box27034_13_gram196_right := by decide +kernel

private def box27034_13_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram196_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_13_gram197_run0 : Option (Grid 12) := box27034_13_gram197_run0Rows.map Grid.ofRows
private theorem box27034_13_gram197_run0_eq : (box27034_13_gram196_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_13_gram197_run0 := by decide +kernel

private theorem box27034_13_gram197_run : box27034_13_gram196_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_13_gram197_run0 :=
  box27034_13_gram197_run0_eq

private def box27034_13_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram197_run0 0 0 0 6 (95661427252294) false).map Grid.toRows)
private def box27034_13_gram197_left : Option (Grid 12) := box27034_13_gram197_leftRows.map Grid.ofRows
private theorem box27034_13_gram197_left_eq : splitChild? row27034Orientation.signs box27034_13_gram197_run0 0 0 0 6 (95661427252294) false = box27034_13_gram197_left := by decide +kernel

private def box27034_13_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram197_run0 0 0 0 6 (95661427252294) true).map Grid.toRows)
private def box27034_13_gram197_right : Option (Grid 12) := box27034_13_gram197_rightRows.map Grid.ofRows
private theorem box27034_13_gram197_right_eq : splitChild? row27034Orientation.signs box27034_13_gram197_run0 0 0 0 6 (95661427252294) true = box27034_13_gram197_right := by decide +kernel

private def box27034_13_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram197_left.bind (run row27034Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box27034_13_gram198_run0 : Option (Grid 12) := box27034_13_gram198_run0Rows.map Grid.ofRows
private theorem box27034_13_gram198_run0_eq : (box27034_13_gram197_left.bind (run row27034Orientation.signs 1 0x90b6)) = box27034_13_gram198_run0 := by decide +kernel

private theorem box27034_13_gram198_run : box27034_13_gram197_left.bind (run row27034Orientation.signs 1 0x90b6) = box27034_13_gram198_run0 :=
  box27034_13_gram198_run0_eq

private def box27034_13_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram198_run0 0 0 4 6 (-186300274118918) false).map Grid.toRows)
private def box27034_13_gram198_left : Option (Grid 12) := box27034_13_gram198_leftRows.map Grid.ofRows
private theorem box27034_13_gram198_left_eq : splitChild? row27034Orientation.signs box27034_13_gram198_run0 0 0 4 6 (-186300274118918) false = box27034_13_gram198_left := by decide +kernel

private def box27034_13_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram198_run0 0 0 4 6 (-186300274118918) true).map Grid.toRows)
private def box27034_13_gram198_right : Option (Grid 12) := box27034_13_gram198_rightRows.map Grid.ofRows
private theorem box27034_13_gram198_right_eq : splitChild? row27034Orientation.signs box27034_13_gram198_run0 0 0 4 6 (-186300274118918) true = box27034_13_gram198_right := by decide +kernel

private def box27034_13_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram198_left.bind (run row27034Orientation.signs 6 0xb964b94090b6b496b964b460))).map Grid.toRows)
private def box27034_13_gram199_run0 : Option (Grid 12) := box27034_13_gram199_run0Rows.map Grid.ofRows
private theorem box27034_13_gram199_run0_eq : (box27034_13_gram198_left.bind (run row27034Orientation.signs 6 0xb964b94090b6b496b964b460)) = box27034_13_gram199_run0 := by decide +kernel

private theorem box27034_13_gram199_run : box27034_13_gram198_left.bind (run row27034Orientation.signs 6 0xb964b94090b6b496b964b460) = box27034_13_gram199_run0 :=
  box27034_13_gram199_run0_eq

def box27034_13_gram199 : Tree 12 := .close 6 0xb964b94090b6b496b964b460
private theorem box27034_13_gram199_checked : box27034_13_gram199.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram198_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram199_run (by decide +kernel)

private def box27034_13_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram198_right.bind (run row27034Orientation.signs 3 0xb094b964b460))).map Grid.toRows)
private def box27034_13_gram200_run0 : Option (Grid 12) := box27034_13_gram200_run0Rows.map Grid.ofRows
private theorem box27034_13_gram200_run0_eq : (box27034_13_gram198_right.bind (run row27034Orientation.signs 3 0xb094b964b460)) = box27034_13_gram200_run0 := by decide +kernel

private theorem box27034_13_gram200_run : box27034_13_gram198_right.bind (run row27034Orientation.signs 3 0xb094b964b460) = box27034_13_gram200_run0 :=
  box27034_13_gram200_run0_eq

def box27034_13_gram200 : Tree 12 := .close 3 0xb094b964b460
private theorem box27034_13_gram200_checked : box27034_13_gram200.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram198_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram200_run (by decide +kernel)

def box27034_13_gram198 : Tree 12 := .split 1 0x90b6 4 6 (-186300274118918) box27034_13_gram199 box27034_13_gram200
private theorem box27034_13_gram198_checked : box27034_13_gram198.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram197_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram198_run box27034_13_gram198_left_eq box27034_13_gram198_right_eq box27034_13_gram199_checked box27034_13_gram200_checked

private def box27034_13_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram197_right.bind (run row27034Orientation.signs 2 0x90b6b260))).map Grid.toRows)
private def box27034_13_gram201_run0 : Option (Grid 12) := box27034_13_gram201_run0Rows.map Grid.ofRows
private theorem box27034_13_gram201_run0_eq : (box27034_13_gram197_right.bind (run row27034Orientation.signs 2 0x90b6b260)) = box27034_13_gram201_run0 := by decide +kernel

private theorem box27034_13_gram201_run : box27034_13_gram197_right.bind (run row27034Orientation.signs 2 0x90b6b260) = box27034_13_gram201_run0 :=
  box27034_13_gram201_run0_eq

private def box27034_13_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram201_run0 0 0 4 6 (-186300274118918) false).map Grid.toRows)
private def box27034_13_gram201_left : Option (Grid 12) := box27034_13_gram201_leftRows.map Grid.ofRows
private theorem box27034_13_gram201_left_eq : splitChild? row27034Orientation.signs box27034_13_gram201_run0 0 0 4 6 (-186300274118918) false = box27034_13_gram201_left := by decide +kernel

private def box27034_13_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram201_run0 0 0 4 6 (-186300274118918) true).map Grid.toRows)
private def box27034_13_gram201_right : Option (Grid 12) := box27034_13_gram201_rightRows.map Grid.ofRows
private theorem box27034_13_gram201_right_eq : splitChild? row27034Orientation.signs box27034_13_gram201_run0 0 0 4 6 (-186300274118918) true = box27034_13_gram201_right := by decide +kernel

private def box27034_13_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram201_left.bind (run row27034Orientation.signs 19 0x324032104296324192312140429692b3b96391434231b3103210936421b0b140b49663946340))).map Grid.toRows)
private def box27034_13_gram202_run0 : Option (Grid 12) := box27034_13_gram202_run0Rows.map Grid.ofRows
private theorem box27034_13_gram202_run0_eq : (box27034_13_gram201_left.bind (run row27034Orientation.signs 19 0x324032104296324192312140429692b3b96391434231b3103210936421b0b140b49663946340)) = box27034_13_gram202_run0 := by decide +kernel

private theorem box27034_13_gram202_run : box27034_13_gram201_left.bind (run row27034Orientation.signs 19 0x324032104296324192312140429692b3b96391434231b3103210936421b0b140b49663946340) = box27034_13_gram202_run0 :=
  box27034_13_gram202_run0_eq

def box27034_13_gram202 : Tree 12 := .close 19 0x324032104296324192312140429692b3b96391434231b3103210936421b0b140b49663946340
private theorem box27034_13_gram202_checked : box27034_13_gram202.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram201_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram202_run (by decide +kernel)

private def box27034_13_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram201_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460))).map Grid.toRows)
private def box27034_13_gram203_run0 : Option (Grid 12) := box27034_13_gram203_run0Rows.map Grid.ofRows
private theorem box27034_13_gram203_run0_eq : (box27034_13_gram201_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460)) = box27034_13_gram203_run0 := by decide +kernel

private theorem box27034_13_gram203_run : box27034_13_gram201_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460) = box27034_13_gram203_run0 :=
  box27034_13_gram203_run0_eq

def box27034_13_gram203 : Tree 12 := .close 6 0x209692b490b4b96442b0b460
private theorem box27034_13_gram203_checked : box27034_13_gram203.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram201_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram203_run (by decide +kernel)

def box27034_13_gram201 : Tree 12 := .split 2 0x90b6b260 4 6 (-186300274118918) box27034_13_gram202 box27034_13_gram203
private theorem box27034_13_gram201_checked : box27034_13_gram201.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram197_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram201_run box27034_13_gram201_left_eq box27034_13_gram201_right_eq box27034_13_gram202_checked box27034_13_gram203_checked

def box27034_13_gram197 : Tree 12 := .split 1 0xb410 0 6 (95661427252294) box27034_13_gram198 box27034_13_gram201
private theorem box27034_13_gram197_checked : box27034_13_gram197.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram196_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram197_run box27034_13_gram197_left_eq box27034_13_gram197_right_eq box27034_13_gram198_checked box27034_13_gram201_checked

private def box27034_13_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram196_right.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_13_gram204_run0 : Option (Grid 12) := box27034_13_gram204_run0Rows.map Grid.ofRows
private theorem box27034_13_gram204_run0_eq : (box27034_13_gram196_right.bind (run row27034Orientation.signs 1 0xb310)) = box27034_13_gram204_run0 := by decide +kernel

private theorem box27034_13_gram204_run : box27034_13_gram196_right.bind (run row27034Orientation.signs 1 0xb310) = box27034_13_gram204_run0 :=
  box27034_13_gram204_run0_eq

private def box27034_13_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram204_run0 0 0 0 6 (95661427252294) false).map Grid.toRows)
private def box27034_13_gram204_left : Option (Grid 12) := box27034_13_gram204_leftRows.map Grid.ofRows
private theorem box27034_13_gram204_left_eq : splitChild? row27034Orientation.signs box27034_13_gram204_run0 0 0 0 6 (95661427252294) false = box27034_13_gram204_left := by decide +kernel

private def box27034_13_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram204_run0 0 0 0 6 (95661427252294) true).map Grid.toRows)
private def box27034_13_gram204_right : Option (Grid 12) := box27034_13_gram204_rightRows.map Grid.ofRows
private theorem box27034_13_gram204_right_eq : splitChild? row27034Orientation.signs box27034_13_gram204_run0 0 0 0 6 (95661427252294) true = box27034_13_gram204_right := by decide +kernel

private def box27034_13_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram204_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_13_gram205_run0 : Option (Grid 12) := box27034_13_gram205_run0Rows.map Grid.ofRows
private theorem box27034_13_gram205_run0_eq : (box27034_13_gram204_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_13_gram205_run0 := by decide +kernel

private theorem box27034_13_gram205_run : box27034_13_gram204_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_13_gram205_run0 :=
  box27034_13_gram205_run0_eq

private def box27034_13_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram205_run0 0 0 4 6 (-186300274118918) false).map Grid.toRows)
private def box27034_13_gram205_left : Option (Grid 12) := box27034_13_gram205_leftRows.map Grid.ofRows
private theorem box27034_13_gram205_left_eq : splitChild? row27034Orientation.signs box27034_13_gram205_run0 0 0 4 6 (-186300274118918) false = box27034_13_gram205_left := by decide +kernel

private def box27034_13_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram205_run0 0 0 4 6 (-186300274118918) true).map Grid.toRows)
private def box27034_13_gram205_right : Option (Grid 12) := box27034_13_gram205_rightRows.map Grid.ofRows
private theorem box27034_13_gram205_right_eq : splitChild? row27034Orientation.signs box27034_13_gram205_run0 0 0 4 6 (-186300274118918) true = box27034_13_gram205_right := by decide +kernel

private def box27034_13_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram205_left.bind (run row27034Orientation.signs 13 0x9064906292319031321091439043936421b06340b140b4966394))).map Grid.toRows)
private def box27034_13_gram206_run0 : Option (Grid 12) := box27034_13_gram206_run0Rows.map Grid.ofRows
private theorem box27034_13_gram206_run0_eq : (box27034_13_gram205_left.bind (run row27034Orientation.signs 13 0x9064906292319031321091439043936421b06340b140b4966394)) = box27034_13_gram206_run0 := by decide +kernel

private theorem box27034_13_gram206_run : box27034_13_gram205_left.bind (run row27034Orientation.signs 13 0x9064906292319031321091439043936421b06340b140b4966394) = box27034_13_gram206_run0 :=
  box27034_13_gram206_run0_eq

def box27034_13_gram206 : Tree 12 := .close 13 0x9064906292319031321091439043936421b06340b140b4966394
private theorem box27034_13_gram206_checked : box27034_13_gram206.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram205_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram206_run (by decide +kernel)

private def box27034_13_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram205_right.bind (run row27034Orientation.signs 4 0xb460b064b4636340))).map Grid.toRows)
private def box27034_13_gram207_run0 : Option (Grid 12) := box27034_13_gram207_run0Rows.map Grid.ofRows
private theorem box27034_13_gram207_run0_eq : (box27034_13_gram205_right.bind (run row27034Orientation.signs 4 0xb460b064b4636340)) = box27034_13_gram207_run0 := by decide +kernel

private theorem box27034_13_gram207_run : box27034_13_gram205_right.bind (run row27034Orientation.signs 4 0xb460b064b4636340) = box27034_13_gram207_run0 :=
  box27034_13_gram207_run0_eq

def box27034_13_gram207 : Tree 12 := .close 4 0xb460b064b4636340
private theorem box27034_13_gram207_checked : box27034_13_gram207.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram205_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram207_run (by decide +kernel)

def box27034_13_gram205 : Tree 12 := .split 1 0xb260 4 6 (-186300274118918) box27034_13_gram206 box27034_13_gram207
private theorem box27034_13_gram205_checked : box27034_13_gram205.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram204_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram205_run box27034_13_gram205_left_eq box27034_13_gram205_right_eq box27034_13_gram206_checked box27034_13_gram207_checked

private def box27034_13_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram204_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_13_gram208_run0 : Option (Grid 12) := box27034_13_gram208_run0Rows.map Grid.ofRows
private theorem box27034_13_gram208_run0_eq : (box27034_13_gram204_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_13_gram208_run0 := by decide +kernel

private theorem box27034_13_gram208_run : box27034_13_gram204_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_13_gram208_run0 :=
  box27034_13_gram208_run0_eq

private def box27034_13_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram208_run0 0 0 4 6 (-186300274118918) false).map Grid.toRows)
private def box27034_13_gram208_left : Option (Grid 12) := box27034_13_gram208_leftRows.map Grid.ofRows
private theorem box27034_13_gram208_left_eq : splitChild? row27034Orientation.signs box27034_13_gram208_run0 0 0 4 6 (-186300274118918) false = box27034_13_gram208_left := by decide +kernel

private def box27034_13_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram208_run0 0 0 4 6 (-186300274118918) true).map Grid.toRows)
private def box27034_13_gram208_right : Option (Grid 12) := box27034_13_gram208_rightRows.map Grid.ofRows
private theorem box27034_13_gram208_right_eq : splitChild? row27034Orientation.signs box27034_13_gram208_run0 0 0 4 6 (-186300274118918) true = box27034_13_gram208_right := by decide +kernel

private def box27034_13_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram208_left.bind (run row27034Orientation.signs 20 0x32404296926432419231423191b090b6429692b3b963906391433210936421b0b140b49663946340))).map Grid.toRows)
private def box27034_13_gram209_run0 : Option (Grid 12) := box27034_13_gram209_run0Rows.map Grid.ofRows
private theorem box27034_13_gram209_run0_eq : (box27034_13_gram208_left.bind (run row27034Orientation.signs 20 0x32404296926432419231423191b090b6429692b3b963906391433210936421b0b140b49663946340)) = box27034_13_gram209_run0 := by decide +kernel

private theorem box27034_13_gram209_run : box27034_13_gram208_left.bind (run row27034Orientation.signs 20 0x32404296926432419231423191b090b6429692b3b963906391433210936421b0b140b49663946340) = box27034_13_gram209_run0 :=
  box27034_13_gram209_run0_eq

def box27034_13_gram209 : Tree 12 := .close 20 0x32404296926432419231423191b090b6429692b3b963906391433210936421b0b140b49663946340
private theorem box27034_13_gram209_checked : box27034_13_gram209.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram208_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram209_run (by decide +kernel)

private def box27034_13_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram208_right.bind (run row27034Orientation.signs 9 0xb094b9649063b46090b6b9649364b4636340))).map Grid.toRows)
private def box27034_13_gram210_run0 : Option (Grid 12) := box27034_13_gram210_run0Rows.map Grid.ofRows
private theorem box27034_13_gram210_run0_eq : (box27034_13_gram208_right.bind (run row27034Orientation.signs 9 0xb094b9649063b46090b6b9649364b4636340)) = box27034_13_gram210_run0 := by decide +kernel

private theorem box27034_13_gram210_run : box27034_13_gram208_right.bind (run row27034Orientation.signs 9 0xb094b9649063b46090b6b9649364b4636340) = box27034_13_gram210_run0 :=
  box27034_13_gram210_run0_eq

def box27034_13_gram210 : Tree 12 := .close 9 0xb094b9649063b46090b6b9649364b4636340
private theorem box27034_13_gram210_checked : box27034_13_gram210.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram208_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram210_run (by decide +kernel)

def box27034_13_gram208 : Tree 12 := .split 1 0xb260 4 6 (-186300274118918) box27034_13_gram209 box27034_13_gram210
private theorem box27034_13_gram208_checked : box27034_13_gram208.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram204_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram208_run box27034_13_gram208_left_eq box27034_13_gram208_right_eq box27034_13_gram209_checked box27034_13_gram210_checked

def box27034_13_gram204 : Tree 12 := .split 1 0xb310 0 6 (95661427252294) box27034_13_gram205 box27034_13_gram208
private theorem box27034_13_gram204_checked : box27034_13_gram204.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram196_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram204_run box27034_13_gram204_left_eq box27034_13_gram204_right_eq box27034_13_gram205_checked box27034_13_gram208_checked

def box27034_13_gram196 : Tree 12 := .split 2 0xb4966394 0 11 (92535605998724) box27034_13_gram197 box27034_13_gram204
private theorem box27034_13_gram196_checked : box27034_13_gram196.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram195_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram196_run box27034_13_gram196_left_eq box27034_13_gram196_right_eq box27034_13_gram197_checked box27034_13_gram204_checked

private theorem box27034_13_gram211_run : box27034_13_gram195_right.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram195_right :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram195_right

private def box27034_13_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram195_right 0 0 0 11 (92535605998724) false).map Grid.toRows)
private def box27034_13_gram211_left : Option (Grid 12) := box27034_13_gram211_leftRows.map Grid.ofRows
private theorem box27034_13_gram211_left_eq : splitChild? row27034Orientation.signs box27034_13_gram195_right 0 0 0 11 (92535605998724) false = box27034_13_gram211_left := by decide +kernel

private def box27034_13_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram195_right 0 0 0 11 (92535605998724) true).map Grid.toRows)
private def box27034_13_gram211_right : Option (Grid 12) := box27034_13_gram211_rightRows.map Grid.ofRows
private theorem box27034_13_gram211_right_eq : splitChild? row27034Orientation.signs box27034_13_gram195_right 0 0 0 11 (92535605998724) true = box27034_13_gram211_right := by decide +kernel

private def box27034_13_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram211_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_13_gram212_run0 : Option (Grid 12) := box27034_13_gram212_run0Rows.map Grid.ofRows
private theorem box27034_13_gram212_run0_eq : (box27034_13_gram211_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_13_gram212_run0 := by decide +kernel

private theorem box27034_13_gram212_run : box27034_13_gram211_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_13_gram212_run0 :=
  box27034_13_gram212_run0_eq

private def box27034_13_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram212_run0 0 0 0 6 (95661427252294) false).map Grid.toRows)
private def box27034_13_gram212_left : Option (Grid 12) := box27034_13_gram212_leftRows.map Grid.ofRows
private theorem box27034_13_gram212_left_eq : splitChild? row27034Orientation.signs box27034_13_gram212_run0 0 0 0 6 (95661427252294) false = box27034_13_gram212_left := by decide +kernel

private def box27034_13_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram212_run0 0 0 0 6 (95661427252294) true).map Grid.toRows)
private def box27034_13_gram212_right : Option (Grid 12) := box27034_13_gram212_rightRows.map Grid.ofRows
private theorem box27034_13_gram212_right_eq : splitChild? row27034Orientation.signs box27034_13_gram212_run0 0 0 0 6 (95661427252294) true = box27034_13_gram212_right := by decide +kernel

private def box27034_13_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram212_left.bind (run row27034Orientation.signs 9 0xb96464b0b94064b990b6b496b96464b0b460))).map Grid.toRows)
private def box27034_13_gram213_run0 : Option (Grid 12) := box27034_13_gram213_run0Rows.map Grid.ofRows
private theorem box27034_13_gram213_run0_eq : (box27034_13_gram212_left.bind (run row27034Orientation.signs 9 0xb96464b0b94064b990b6b496b96464b0b460)) = box27034_13_gram213_run0 := by decide +kernel

private theorem box27034_13_gram213_run : box27034_13_gram212_left.bind (run row27034Orientation.signs 9 0xb96464b0b94064b990b6b496b96464b0b460) = box27034_13_gram213_run0 :=
  box27034_13_gram213_run0_eq

def box27034_13_gram213 : Tree 12 := .close 9 0xb96464b0b94064b990b6b496b96464b0b460
private theorem box27034_13_gram213_checked : box27034_13_gram213.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram212_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram213_run (by decide +kernel)

private def box27034_13_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram212_right.bind (run row27034Orientation.signs 11 0x429692b3b340b964936463b432b442b0b460b2606340))).map Grid.toRows)
private def box27034_13_gram214_run0 : Option (Grid 12) := box27034_13_gram214_run0Rows.map Grid.ofRows
private theorem box27034_13_gram214_run0_eq : (box27034_13_gram212_right.bind (run row27034Orientation.signs 11 0x429692b3b340b964936463b432b442b0b460b2606340)) = box27034_13_gram214_run0 := by decide +kernel

private theorem box27034_13_gram214_run : box27034_13_gram212_right.bind (run row27034Orientation.signs 11 0x429692b3b340b964936463b432b442b0b460b2606340) = box27034_13_gram214_run0 :=
  box27034_13_gram214_run0_eq

def box27034_13_gram214 : Tree 12 := .close 11 0x429692b3b340b964936463b432b442b0b460b2606340
private theorem box27034_13_gram214_checked : box27034_13_gram214.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram212_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram214_run (by decide +kernel)

def box27034_13_gram212 : Tree 12 := .split 1 0xb410 0 6 (95661427252294) box27034_13_gram213 box27034_13_gram214
private theorem box27034_13_gram212_checked : box27034_13_gram212.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram211_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram212_run box27034_13_gram212_left_eq box27034_13_gram212_right_eq box27034_13_gram213_checked box27034_13_gram214_checked

private def box27034_13_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram211_right.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_13_gram215_run0 : Option (Grid 12) := box27034_13_gram215_run0Rows.map Grid.ofRows
private theorem box27034_13_gram215_run0_eq : (box27034_13_gram211_right.bind (run row27034Orientation.signs 1 0xb310)) = box27034_13_gram215_run0 := by decide +kernel

private theorem box27034_13_gram215_run : box27034_13_gram211_right.bind (run row27034Orientation.signs 1 0xb310) = box27034_13_gram215_run0 :=
  box27034_13_gram215_run0_eq

private def box27034_13_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram215_run0 0 0 0 6 (95661427252294) false).map Grid.toRows)
private def box27034_13_gram215_left : Option (Grid 12) := box27034_13_gram215_leftRows.map Grid.ofRows
private theorem box27034_13_gram215_left_eq : splitChild? row27034Orientation.signs box27034_13_gram215_run0 0 0 0 6 (95661427252294) false = box27034_13_gram215_left := by decide +kernel

private def box27034_13_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram215_run0 0 0 0 6 (95661427252294) true).map Grid.toRows)
private def box27034_13_gram215_right : Option (Grid 12) := box27034_13_gram215_rightRows.map Grid.ofRows
private theorem box27034_13_gram215_right_eq : splitChild? row27034Orientation.signs box27034_13_gram215_run0 0 0 0 6 (95661427252294) true = box27034_13_gram215_right := by decide +kernel

private def box27034_13_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram215_left.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_13_gram216_run0 : Option (Grid 12) := box27034_13_gram216_run0Rows.map Grid.ofRows
private theorem box27034_13_gram216_run0_eq : (box27034_13_gram215_left.bind (run row27034Orientation.signs 1 0x6140)) = box27034_13_gram216_run0 := by decide +kernel

private theorem box27034_13_gram216_run : box27034_13_gram215_left.bind (run row27034Orientation.signs 1 0x6140) = box27034_13_gram216_run0 :=
  box27034_13_gram216_run0_eq

private def box27034_13_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram216_run0 0 0 4 6 (-140980850685607) false).map Grid.toRows)
private def box27034_13_gram216_left : Option (Grid 12) := box27034_13_gram216_leftRows.map Grid.ofRows
private theorem box27034_13_gram216_left_eq : splitChild? row27034Orientation.signs box27034_13_gram216_run0 0 0 4 6 (-140980850685607) false = box27034_13_gram216_left := by decide +kernel

private def box27034_13_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram216_run0 0 0 4 6 (-140980850685607) true).map Grid.toRows)
private def box27034_13_gram216_right : Option (Grid 12) := box27034_13_gram216_rightRows.map Grid.ofRows
private theorem box27034_13_gram216_right_eq : splitChild? row27034Orientation.signs box27034_13_gram216_run0 0 0 4 6 (-140980850685607) true = box27034_13_gram216_right := by decide +kernel

private def box27034_13_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram216_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394))).map Grid.toRows)
private def box27034_13_gram217_run0 : Option (Grid 12) := box27034_13_gram217_run0Rows.map Grid.ofRows
private theorem box27034_13_gram217_run0_eq : (box27034_13_gram216_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394)) = box27034_13_gram217_run0 := by decide +kernel

private theorem box27034_13_gram217_run : box27034_13_gram216_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394) = box27034_13_gram217_run0 :=
  box27034_13_gram217_run0_eq

def box27034_13_gram217 : Tree 12 := .close 5 0xb064b4636340b4966394
private theorem box27034_13_gram217_checked : box27034_13_gram217.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram216_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram217_run (by decide +kernel)

private def box27034_13_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram216_right.bind (run row27034Orientation.signs 6 0xb064b4636340631061436340))).map Grid.toRows)
private def box27034_13_gram218_run0 : Option (Grid 12) := box27034_13_gram218_run0Rows.map Grid.ofRows
private theorem box27034_13_gram218_run0_eq : (box27034_13_gram216_right.bind (run row27034Orientation.signs 6 0xb064b4636340631061436340)) = box27034_13_gram218_run0 := by decide +kernel

private theorem box27034_13_gram218_run : box27034_13_gram216_right.bind (run row27034Orientation.signs 6 0xb064b4636340631061436340) = box27034_13_gram218_run0 :=
  box27034_13_gram218_run0_eq

def box27034_13_gram218 : Tree 12 := .close 6 0xb064b4636340631061436340
private theorem box27034_13_gram218_checked : box27034_13_gram218.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram216_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram218_run (by decide +kernel)

def box27034_13_gram216 : Tree 12 := .split 1 0x6140 4 6 (-140980850685607) box27034_13_gram217 box27034_13_gram218
private theorem box27034_13_gram216_checked : box27034_13_gram216.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram215_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram216_run box27034_13_gram216_left_eq box27034_13_gram216_right_eq box27034_13_gram217_checked box27034_13_gram218_checked

private def box27034_13_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram215_right.bind (run row27034Orientation.signs 3 0x631061406120))).map Grid.toRows)
private def box27034_13_gram219_run0 : Option (Grid 12) := box27034_13_gram219_run0Rows.map Grid.ofRows
private theorem box27034_13_gram219_run0_eq : (box27034_13_gram215_right.bind (run row27034Orientation.signs 3 0x631061406120)) = box27034_13_gram219_run0 := by decide +kernel

private theorem box27034_13_gram219_run : box27034_13_gram215_right.bind (run row27034Orientation.signs 3 0x631061406120) = box27034_13_gram219_run0 :=
  box27034_13_gram219_run0_eq

private def box27034_13_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram219_run0 0 0 4 6 (-140980850685607) false).map Grid.toRows)
private def box27034_13_gram219_left : Option (Grid 12) := box27034_13_gram219_leftRows.map Grid.ofRows
private theorem box27034_13_gram219_left_eq : splitChild? row27034Orientation.signs box27034_13_gram219_run0 0 0 4 6 (-140980850685607) false = box27034_13_gram219_left := by decide +kernel

private def box27034_13_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram219_run0 0 0 4 6 (-140980850685607) true).map Grid.toRows)
private def box27034_13_gram219_right : Option (Grid 12) := box27034_13_gram219_rightRows.map Grid.ofRows
private theorem box27034_13_gram219_right_eq : splitChild? row27034Orientation.signs box27034_13_gram219_run0 0 0 4 6 (-140980850685607) true = box27034_13_gram219_right := by decide +kernel

private def box27034_13_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram219_left.bind (run row27034Orientation.signs 12 0x9064904364b0b46090b6b9649364b064b4636340b4966394))).map Grid.toRows)
private def box27034_13_gram220_run0 : Option (Grid 12) := box27034_13_gram220_run0Rows.map Grid.ofRows
private theorem box27034_13_gram220_run0_eq : (box27034_13_gram219_left.bind (run row27034Orientation.signs 12 0x9064904364b0b46090b6b9649364b064b4636340b4966394)) = box27034_13_gram220_run0 := by decide +kernel

private theorem box27034_13_gram220_run : box27034_13_gram219_left.bind (run row27034Orientation.signs 12 0x9064904364b0b46090b6b9649364b064b4636340b4966394) = box27034_13_gram220_run0 :=
  box27034_13_gram220_run0_eq

def box27034_13_gram220 : Tree 12 := .close 12 0x9064904364b0b46090b6b9649364b064b4636340b4966394
private theorem box27034_13_gram220_checked : box27034_13_gram220.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram219_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram220_run (by decide +kernel)

private def box27034_13_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram219_right.bind (run row27034Orientation.signs 17 0x90649053904350b1954164b054b0b460b160b140614090b6b9649364b46361436340))).map Grid.toRows)
private def box27034_13_gram221_run0 : Option (Grid 12) := box27034_13_gram221_run0Rows.map Grid.ofRows
private theorem box27034_13_gram221_run0_eq : (box27034_13_gram219_right.bind (run row27034Orientation.signs 17 0x90649053904350b1954164b054b0b460b160b140614090b6b9649364b46361436340)) = box27034_13_gram221_run0 := by decide +kernel

private theorem box27034_13_gram221_run : box27034_13_gram219_right.bind (run row27034Orientation.signs 17 0x90649053904350b1954164b054b0b460b160b140614090b6b9649364b46361436340) = box27034_13_gram221_run0 :=
  box27034_13_gram221_run0_eq

def box27034_13_gram221 : Tree 12 := .close 17 0x90649053904350b1954164b054b0b460b160b140614090b6b9649364b46361436340
private theorem box27034_13_gram221_checked : box27034_13_gram221.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram219_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram221_run (by decide +kernel)

def box27034_13_gram219 : Tree 12 := .split 3 0x631061406120 4 6 (-140980850685607) box27034_13_gram220 box27034_13_gram221
private theorem box27034_13_gram219_checked : box27034_13_gram219.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram215_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram219_run box27034_13_gram219_left_eq box27034_13_gram219_right_eq box27034_13_gram220_checked box27034_13_gram221_checked

def box27034_13_gram215 : Tree 12 := .split 1 0xb310 0 6 (95661427252294) box27034_13_gram216 box27034_13_gram219
private theorem box27034_13_gram215_checked : box27034_13_gram215.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram211_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram215_run box27034_13_gram215_left_eq box27034_13_gram215_right_eq box27034_13_gram216_checked box27034_13_gram219_checked

def box27034_13_gram211 : Tree 12 := .split 0 0x0 0 11 (92535605998724) box27034_13_gram212 box27034_13_gram215
private theorem box27034_13_gram211_checked : box27034_13_gram211.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram195_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram211_run box27034_13_gram211_left_eq box27034_13_gram211_right_eq box27034_13_gram212_checked box27034_13_gram215_checked

def box27034_13_gram195 : Tree 12 := .split 0 0x0 4 6 (-163640562402262) box27034_13_gram196 box27034_13_gram211
private theorem box27034_13_gram195_checked : box27034_13_gram195.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram171_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram195_run box27034_13_gram195_left_eq box27034_13_gram195_right_eq box27034_13_gram196_checked box27034_13_gram211_checked

def box27034_13_gram171 : Tree 12 := .split 0 0x0 0 6 (73001715535639) box27034_13_gram172 box27034_13_gram195
private theorem box27034_13_gram171_checked : box27034_13_gram171.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram143_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram171_run box27034_13_gram171_left_eq box27034_13_gram171_right_eq box27034_13_gram172_checked box27034_13_gram195_checked

def box27034_13_gram143 : Tree 12 := .split 2 0xb4966394 0 11 (69250730031354) box27034_13_gram144 box27034_13_gram171
private theorem box27034_13_gram143_checked : box27034_13_gram143.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram142_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram143_run box27034_13_gram143_left_eq box27034_13_gram143_right_eq box27034_13_gram144_checked box27034_13_gram171_checked

private def box27034_13_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram142_right.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_13_gram222_run0 : Option (Grid 12) := box27034_13_gram222_run0Rows.map Grid.ofRows
private theorem box27034_13_gram222_run0_eq : (box27034_13_gram142_right.bind (run row27034Orientation.signs 1 0x6140)) = box27034_13_gram222_run0 := by decide +kernel

private theorem box27034_13_gram222_run : box27034_13_gram142_right.bind (run row27034Orientation.signs 1 0x6140) = box27034_13_gram222_run0 :=
  box27034_13_gram222_run0_eq

private def box27034_13_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram222_run0 0 0 0 11 (69250730031354) false).map Grid.toRows)
private def box27034_13_gram222_left : Option (Grid 12) := box27034_13_gram222_leftRows.map Grid.ofRows
private theorem box27034_13_gram222_left_eq : splitChild? row27034Orientation.signs box27034_13_gram222_run0 0 0 0 11 (69250730031354) false = box27034_13_gram222_left := by decide +kernel

private def box27034_13_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram222_run0 0 0 0 11 (69250730031354) true).map Grid.toRows)
private def box27034_13_gram222_right : Option (Grid 12) := box27034_13_gram222_rightRows.map Grid.ofRows
private theorem box27034_13_gram222_right_eq : splitChild? row27034Orientation.signs box27034_13_gram222_run0 0 0 0 11 (69250730031354) true = box27034_13_gram222_right := by decide +kernel

private def box27034_13_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram222_left.bind (run row27034Orientation.signs 4 0xb430b130b410b310))).map Grid.toRows)
private def box27034_13_gram223_run0 : Option (Grid 12) := box27034_13_gram223_run0Rows.map Grid.ofRows
private theorem box27034_13_gram223_run0_eq : (box27034_13_gram222_left.bind (run row27034Orientation.signs 4 0xb430b130b410b310)) = box27034_13_gram223_run0 := by decide +kernel

private theorem box27034_13_gram223_run : box27034_13_gram222_left.bind (run row27034Orientation.signs 4 0xb430b130b410b310) = box27034_13_gram223_run0 :=
  box27034_13_gram223_run0_eq

private def box27034_13_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram223_run0 0 0 4 6 (-73001715535640) false).map Grid.toRows)
private def box27034_13_gram223_left : Option (Grid 12) := box27034_13_gram223_leftRows.map Grid.ofRows
private theorem box27034_13_gram223_left_eq : splitChild? row27034Orientation.signs box27034_13_gram223_run0 0 0 4 6 (-73001715535640) false = box27034_13_gram223_left := by decide +kernel

private def box27034_13_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram223_run0 0 0 4 6 (-73001715535640) true).map Grid.toRows)
private def box27034_13_gram223_right : Option (Grid 12) := box27034_13_gram223_rightRows.map Grid.ofRows
private theorem box27034_13_gram223_right_eq : splitChild? row27034Orientation.signs box27034_13_gram223_run0 0 0 4 6 (-73001715535640) true = box27034_13_gram223_right := by decide +kernel

private theorem box27034_13_gram224_run : box27034_13_gram223_left.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram223_left :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram223_left

private def box27034_13_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram223_left 0 0 0 6 (73001715535639) false).map Grid.toRows)
private def box27034_13_gram224_left : Option (Grid 12) := box27034_13_gram224_leftRows.map Grid.ofRows
private theorem box27034_13_gram224_left_eq : splitChild? row27034Orientation.signs box27034_13_gram223_left 0 0 0 6 (73001715535639) false = box27034_13_gram224_left := by decide +kernel

private def box27034_13_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram223_left 0 0 0 6 (73001715535639) true).map Grid.toRows)
private def box27034_13_gram224_right : Option (Grid 12) := box27034_13_gram224_rightRows.map Grid.ofRows
private theorem box27034_13_gram224_right_eq : splitChild? row27034Orientation.signs box27034_13_gram223_left 0 0 0 6 (73001715535639) true = box27034_13_gram224_right := by decide +kernel

private def box27034_13_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram224_left.bind (run row27034Orientation.signs 10 0xb05454b0b460b430b054504154b050b1b140b460))).map Grid.toRows)
private def box27034_13_gram225_run0 : Option (Grid 12) := box27034_13_gram225_run0Rows.map Grid.ofRows
private theorem box27034_13_gram225_run0_eq : (box27034_13_gram224_left.bind (run row27034Orientation.signs 10 0xb05454b0b460b430b054504154b050b1b140b460)) = box27034_13_gram225_run0 := by decide +kernel

private theorem box27034_13_gram225_run : box27034_13_gram224_left.bind (run row27034Orientation.signs 10 0xb05454b0b460b430b054504154b050b1b140b460) = box27034_13_gram225_run0 :=
  box27034_13_gram225_run0_eq

def box27034_13_gram225 : Tree 12 := .close 10 0xb05454b0b460b430b054504154b050b1b140b460
private theorem box27034_13_gram225_checked : box27034_13_gram225.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram224_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram225_run (by decide +kernel)

private def box27034_13_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram224_right.bind (run row27034Orientation.signs 1 0x6340))).map Grid.toRows)
private def box27034_13_gram226_run0 : Option (Grid 12) := box27034_13_gram226_run0Rows.map Grid.ofRows
private theorem box27034_13_gram226_run0_eq : (box27034_13_gram224_right.bind (run row27034Orientation.signs 1 0x6340)) = box27034_13_gram226_run0 := by decide +kernel

private theorem box27034_13_gram226_run : box27034_13_gram224_right.bind (run row27034Orientation.signs 1 0x6340) = box27034_13_gram226_run0 :=
  box27034_13_gram226_run0_eq

private def box27034_13_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram226_run0 0 0 0 11 (45965854063984) false).map Grid.toRows)
private def box27034_13_gram226_left : Option (Grid 12) := box27034_13_gram226_leftRows.map Grid.ofRows
private theorem box27034_13_gram226_left_eq : splitChild? row27034Orientation.signs box27034_13_gram226_run0 0 0 0 11 (45965854063984) false = box27034_13_gram226_left := by decide +kernel

private def box27034_13_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram226_run0 0 0 0 11 (45965854063984) true).map Grid.toRows)
private def box27034_13_gram226_right : Option (Grid 12) := box27034_13_gram226_rightRows.map Grid.ofRows
private theorem box27034_13_gram226_right_eq : splitChild? row27034Orientation.signs box27034_13_gram226_run0 0 0 0 11 (45965854063984) true = box27034_13_gram226_right := by decide +kernel

private def box27034_13_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram226_left.bind (run row27034Orientation.signs 29 0x429692b4b96492b364b042b0b45032404296b964936492b3b451504154b042b06310936450b132b061b0b340b14063b4b964b460b260b430b130))).map Grid.toRows)
private def box27034_13_gram227_run0 : Option (Grid 12) := box27034_13_gram227_run0Rows.map Grid.ofRows
private theorem box27034_13_gram227_run0_eq : (box27034_13_gram226_left.bind (run row27034Orientation.signs 29 0x429692b4b96492b364b042b0b45032404296b964936492b3b451504154b042b06310936450b132b061b0b340b14063b4b964b460b260b430b130)) = box27034_13_gram227_run0 := by decide +kernel

private theorem box27034_13_gram227_run : box27034_13_gram226_left.bind (run row27034Orientation.signs 29 0x429692b4b96492b364b042b0b45032404296b964936492b3b451504154b042b06310936450b132b061b0b340b14063b4b964b460b260b430b130) = box27034_13_gram227_run0 :=
  box27034_13_gram227_run0_eq

def box27034_13_gram227 : Tree 12 := .close 29 0x429692b4b96492b364b042b0b45032404296b964936492b3b451504154b042b06310936450b132b061b0b340b14063b4b964b460b260b430b130
private theorem box27034_13_gram227_checked : box27034_13_gram227.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram226_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram227_run (by decide +kernel)

private def box27034_13_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram226_right.bind (run row27034Orientation.signs 17 0x429692b364b042b0b450936450b350b132b0b3406340b14063b4b964b460b260b410))).map Grid.toRows)
private def box27034_13_gram228_run0 : Option (Grid 12) := box27034_13_gram228_run0Rows.map Grid.ofRows
private theorem box27034_13_gram228_run0_eq : (box27034_13_gram226_right.bind (run row27034Orientation.signs 17 0x429692b364b042b0b450936450b350b132b0b3406340b14063b4b964b460b260b410)) = box27034_13_gram228_run0 := by decide +kernel

private theorem box27034_13_gram228_run : box27034_13_gram226_right.bind (run row27034Orientation.signs 17 0x429692b364b042b0b450936450b350b132b0b3406340b14063b4b964b460b260b410) = box27034_13_gram228_run0 :=
  box27034_13_gram228_run0_eq

def box27034_13_gram228 : Tree 12 := .close 17 0x429692b364b042b0b450936450b350b132b0b3406340b14063b4b964b460b260b410
private theorem box27034_13_gram228_checked : box27034_13_gram228.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram226_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram228_run (by decide +kernel)

def box27034_13_gram226 : Tree 12 := .split 1 0x6340 0 11 (45965854063984) box27034_13_gram227 box27034_13_gram228
private theorem box27034_13_gram226_checked : box27034_13_gram226.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram224_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram226_run box27034_13_gram226_left_eq box27034_13_gram226_right_eq box27034_13_gram227_checked box27034_13_gram228_checked

def box27034_13_gram224 : Tree 12 := .split 0 0x0 0 6 (73001715535639) box27034_13_gram225 box27034_13_gram226
private theorem box27034_13_gram224_checked : box27034_13_gram224.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram223_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram224_run box27034_13_gram224_left_eq box27034_13_gram224_right_eq box27034_13_gram225_checked box27034_13_gram226_checked

private def box27034_13_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram223_right.bind (run row27034Orientation.signs 2 0x61436340))).map Grid.toRows)
private def box27034_13_gram229_run0 : Option (Grid 12) := box27034_13_gram229_run0Rows.map Grid.ofRows
private theorem box27034_13_gram229_run0_eq : (box27034_13_gram223_right.bind (run row27034Orientation.signs 2 0x61436340)) = box27034_13_gram229_run0 := by decide +kernel

private theorem box27034_13_gram229_run : box27034_13_gram223_right.bind (run row27034Orientation.signs 2 0x61436340) = box27034_13_gram229_run0 :=
  box27034_13_gram229_run0_eq

private def box27034_13_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram229_run0 0 0 0 6 (73001715535639) false).map Grid.toRows)
private def box27034_13_gram229_left : Option (Grid 12) := box27034_13_gram229_leftRows.map Grid.ofRows
private theorem box27034_13_gram229_left_eq : splitChild? row27034Orientation.signs box27034_13_gram229_run0 0 0 0 6 (73001715535639) false = box27034_13_gram229_left := by decide +kernel

private def box27034_13_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram229_run0 0 0 0 6 (73001715535639) true).map Grid.toRows)
private def box27034_13_gram229_right : Option (Grid 12) := box27034_13_gram229_rightRows.map Grid.ofRows
private theorem box27034_13_gram229_right_eq : splitChild? row27034Orientation.signs box27034_13_gram229_run0 0 0 0 6 (73001715535639) true = box27034_13_gram229_right := by decide +kernel

private def box27034_13_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram229_left.bind (run row27034Orientation.signs 7 0xb460b43060b4b064b46363406310))).map Grid.toRows)
private def box27034_13_gram230_run0 : Option (Grid 12) := box27034_13_gram230_run0Rows.map Grid.ofRows
private theorem box27034_13_gram230_run0_eq : (box27034_13_gram229_left.bind (run row27034Orientation.signs 7 0xb460b43060b4b064b46363406310)) = box27034_13_gram230_run0 := by decide +kernel

private theorem box27034_13_gram230_run : box27034_13_gram229_left.bind (run row27034Orientation.signs 7 0xb460b43060b4b064b46363406310) = box27034_13_gram230_run0 :=
  box27034_13_gram230_run0_eq

def box27034_13_gram230 : Tree 12 := .close 7 0xb460b43060b4b064b46363406310
private theorem box27034_13_gram230_checked : box27034_13_gram230.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram229_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram230_run (by decide +kernel)

private def box27034_13_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram229_right.bind (run row27034Orientation.signs 12 0xb054504154b0b04350b1b460b1606140b463614363406310))).map Grid.toRows)
private def box27034_13_gram231_run0 : Option (Grid 12) := box27034_13_gram231_run0Rows.map Grid.ofRows
private theorem box27034_13_gram231_run0_eq : (box27034_13_gram229_right.bind (run row27034Orientation.signs 12 0xb054504154b0b04350b1b460b1606140b463614363406310)) = box27034_13_gram231_run0 := by decide +kernel

private theorem box27034_13_gram231_run : box27034_13_gram229_right.bind (run row27034Orientation.signs 12 0xb054504154b0b04350b1b460b1606140b463614363406310) = box27034_13_gram231_run0 :=
  box27034_13_gram231_run0_eq

def box27034_13_gram231 : Tree 12 := .close 12 0xb054504154b0b04350b1b460b1606140b463614363406310
private theorem box27034_13_gram231_checked : box27034_13_gram231.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram229_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram231_run (by decide +kernel)

def box27034_13_gram229 : Tree 12 := .split 2 0x61436340 0 6 (73001715535639) box27034_13_gram230 box27034_13_gram231
private theorem box27034_13_gram229_checked : box27034_13_gram229.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram223_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram229_run box27034_13_gram229_left_eq box27034_13_gram229_right_eq box27034_13_gram230_checked box27034_13_gram231_checked

def box27034_13_gram223 : Tree 12 := .split 4 0xb430b130b410b310 4 6 (-73001715535640) box27034_13_gram224 box27034_13_gram229
private theorem box27034_13_gram223_checked : box27034_13_gram223.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram222_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram223_run box27034_13_gram223_left_eq box27034_13_gram223_right_eq box27034_13_gram224_checked box27034_13_gram229_checked

private def box27034_13_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram222_right.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_13_gram232_run0 : Option (Grid 12) := box27034_13_gram232_run0Rows.map Grid.ofRows
private theorem box27034_13_gram232_run0_eq : (box27034_13_gram222_right.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_13_gram232_run0 := by decide +kernel

private theorem box27034_13_gram232_run : box27034_13_gram222_right.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_13_gram232_run0 :=
  box27034_13_gram232_run0_eq

private def box27034_13_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram232_run0 0 0 4 6 (-73001715535640) false).map Grid.toRows)
private def box27034_13_gram232_left : Option (Grid 12) := box27034_13_gram232_leftRows.map Grid.ofRows
private theorem box27034_13_gram232_left_eq : splitChild? row27034Orientation.signs box27034_13_gram232_run0 0 0 4 6 (-73001715535640) false = box27034_13_gram232_left := by decide +kernel

private def box27034_13_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram232_run0 0 0 4 6 (-73001715535640) true).map Grid.toRows)
private def box27034_13_gram232_right : Option (Grid 12) := box27034_13_gram232_rightRows.map Grid.ofRows
private theorem box27034_13_gram232_right_eq : splitChild? row27034Orientation.signs box27034_13_gram232_run0 0 0 4 6 (-73001715535640) true = box27034_13_gram232_right := by decide +kernel

private theorem box27034_13_gram233_run : box27034_13_gram232_left.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram232_left :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram232_left

private def box27034_13_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram232_left 0 0 0 6 (73001715535639) false).map Grid.toRows)
private def box27034_13_gram233_left : Option (Grid 12) := box27034_13_gram233_leftRows.map Grid.ofRows
private theorem box27034_13_gram233_left_eq : splitChild? row27034Orientation.signs box27034_13_gram232_left 0 0 0 6 (73001715535639) false = box27034_13_gram233_left := by decide +kernel

private def box27034_13_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram232_left 0 0 0 6 (73001715535639) true).map Grid.toRows)
private def box27034_13_gram233_right : Option (Grid 12) := box27034_13_gram233_rightRows.map Grid.ofRows
private theorem box27034_13_gram233_right_eq : splitChild? row27034Orientation.signs box27034_13_gram232_left 0 0 0 6 (73001715535639) true = box27034_13_gram233_right := by decide +kernel

private def box27034_13_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram233_left.bind (run row27034Orientation.signs 9 0xb064b460b463634063106143634061406320))).map Grid.toRows)
private def box27034_13_gram234_run0 : Option (Grid 12) := box27034_13_gram234_run0Rows.map Grid.ofRows
private theorem box27034_13_gram234_run0_eq : (box27034_13_gram233_left.bind (run row27034Orientation.signs 9 0xb064b460b463634063106143634061406320)) = box27034_13_gram234_run0 := by decide +kernel

private theorem box27034_13_gram234_run : box27034_13_gram233_left.bind (run row27034Orientation.signs 9 0xb064b460b463634063106143634061406320) = box27034_13_gram234_run0 :=
  box27034_13_gram234_run0_eq

def box27034_13_gram234 : Tree 12 := .close 9 0xb064b460b463634063106143634061406320
private theorem box27034_13_gram234_checked : box27034_13_gram234.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram233_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram234_run (by decide +kernel)

private theorem box27034_13_gram235_run : box27034_13_gram233_right.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram233_right :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram233_right

private def box27034_13_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram233_right 0 0 0 11 (92535605998724) false).map Grid.toRows)
private def box27034_13_gram235_left : Option (Grid 12) := box27034_13_gram235_leftRows.map Grid.ofRows
private theorem box27034_13_gram235_left_eq : splitChild? row27034Orientation.signs box27034_13_gram233_right 0 0 0 11 (92535605998724) false = box27034_13_gram235_left := by decide +kernel

private def box27034_13_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram233_right 0 0 0 11 (92535605998724) true).map Grid.toRows)
private def box27034_13_gram235_right : Option (Grid 12) := box27034_13_gram235_rightRows.map Grid.ofRows
private theorem box27034_13_gram235_right_eq : splitChild? row27034Orientation.signs box27034_13_gram233_right 0 0 0 11 (92535605998724) true = box27034_13_gram235_right := by decide +kernel

private def box27034_13_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram235_left.bind (run row27034Orientation.signs 2 0xb430b410))).map Grid.toRows)
private def box27034_13_gram236_run0 : Option (Grid 12) := box27034_13_gram236_run0Rows.map Grid.ofRows
private theorem box27034_13_gram236_run0_eq : (box27034_13_gram235_left.bind (run row27034Orientation.signs 2 0xb430b410)) = box27034_13_gram236_run0 := by decide +kernel

private theorem box27034_13_gram236_run : box27034_13_gram235_left.bind (run row27034Orientation.signs 2 0xb430b410) = box27034_13_gram236_run0 :=
  box27034_13_gram236_run0_eq

private def box27034_13_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram236_run0 0 0 0 6 (95661427252294) false).map Grid.toRows)
private def box27034_13_gram236_left : Option (Grid 12) := box27034_13_gram236_leftRows.map Grid.ofRows
private theorem box27034_13_gram236_left_eq : splitChild? row27034Orientation.signs box27034_13_gram236_run0 0 0 0 6 (95661427252294) false = box27034_13_gram236_left := by decide +kernel

private def box27034_13_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram236_run0 0 0 0 6 (95661427252294) true).map Grid.toRows)
private def box27034_13_gram236_right : Option (Grid 12) := box27034_13_gram236_rightRows.map Grid.ofRows
private theorem box27034_13_gram236_right_eq : splitChild? row27034Orientation.signs box27034_13_gram236_run0 0 0 0 6 (95661427252294) true = box27034_13_gram236_right := by decide +kernel

private def box27034_13_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram236_left.bind (run row27034Orientation.signs 2 0xb043b460))).map Grid.toRows)
private def box27034_13_gram237_run0 : Option (Grid 12) := box27034_13_gram237_run0Rows.map Grid.ofRows
private theorem box27034_13_gram237_run0_eq : (box27034_13_gram236_left.bind (run row27034Orientation.signs 2 0xb043b460)) = box27034_13_gram237_run0 := by decide +kernel

private theorem box27034_13_gram237_run : box27034_13_gram236_left.bind (run row27034Orientation.signs 2 0xb043b460) = box27034_13_gram237_run0 :=
  box27034_13_gram237_run0_eq

def box27034_13_gram237 : Tree 12 := .close 2 0xb043b460
private theorem box27034_13_gram237_checked : box27034_13_gram237.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram236_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram237_run (by decide +kernel)

private def box27034_13_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram236_right.bind (run row27034Orientation.signs 8 0xb294b964b264926464b042b0b460b260))).map Grid.toRows)
private def box27034_13_gram238_run0 : Option (Grid 12) := box27034_13_gram238_run0Rows.map Grid.ofRows
private theorem box27034_13_gram238_run0_eq : (box27034_13_gram236_right.bind (run row27034Orientation.signs 8 0xb294b964b264926464b042b0b460b260)) = box27034_13_gram238_run0 := by decide +kernel

private theorem box27034_13_gram238_run : box27034_13_gram236_right.bind (run row27034Orientation.signs 8 0xb294b964b264926464b042b0b460b260) = box27034_13_gram238_run0 :=
  box27034_13_gram238_run0_eq

def box27034_13_gram238 : Tree 12 := .close 8 0xb294b964b264926464b042b0b460b260
private theorem box27034_13_gram238_checked : box27034_13_gram238.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram236_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram238_run (by decide +kernel)

def box27034_13_gram236 : Tree 12 := .split 2 0xb430b410 0 6 (95661427252294) box27034_13_gram237 box27034_13_gram238
private theorem box27034_13_gram236_checked : box27034_13_gram236.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram235_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram236_run box27034_13_gram236_left_eq box27034_13_gram236_right_eq box27034_13_gram237_checked box27034_13_gram238_checked

private def box27034_13_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram235_right.bind (run row27034Orientation.signs 4 0x64b0b460b430b410))).map Grid.toRows)
private def box27034_13_gram239_run0 : Option (Grid 12) := box27034_13_gram239_run0Rows.map Grid.ofRows
private theorem box27034_13_gram239_run0_eq : (box27034_13_gram235_right.bind (run row27034Orientation.signs 4 0x64b0b460b430b410)) = box27034_13_gram239_run0 := by decide +kernel

private theorem box27034_13_gram239_run : box27034_13_gram235_right.bind (run row27034Orientation.signs 4 0x64b0b460b430b410) = box27034_13_gram239_run0 :=
  box27034_13_gram239_run0_eq

def box27034_13_gram239 : Tree 12 := .close 4 0x64b0b460b430b410
private theorem box27034_13_gram239_checked : box27034_13_gram239.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram235_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram239_run (by decide +kernel)

def box27034_13_gram235 : Tree 12 := .split 0 0x0 0 11 (92535605998724) box27034_13_gram236 box27034_13_gram239
private theorem box27034_13_gram235_checked : box27034_13_gram235.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram233_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram235_run box27034_13_gram235_left_eq box27034_13_gram235_right_eq box27034_13_gram236_checked box27034_13_gram239_checked

def box27034_13_gram233 : Tree 12 := .split 0 0x0 0 6 (73001715535639) box27034_13_gram234 box27034_13_gram235
private theorem box27034_13_gram233_checked : box27034_13_gram233.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram232_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram233_run box27034_13_gram233_left_eq box27034_13_gram233_right_eq box27034_13_gram234_checked box27034_13_gram235_checked

private def box27034_13_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram232_right.bind (run row27034Orientation.signs 4 0x6143631061436340))).map Grid.toRows)
private def box27034_13_gram240_run0 : Option (Grid 12) := box27034_13_gram240_run0Rows.map Grid.ofRows
private theorem box27034_13_gram240_run0_eq : (box27034_13_gram232_right.bind (run row27034Orientation.signs 4 0x6143631061436340)) = box27034_13_gram240_run0 := by decide +kernel

private theorem box27034_13_gram240_run : box27034_13_gram232_right.bind (run row27034Orientation.signs 4 0x6143631061436340) = box27034_13_gram240_run0 :=
  box27034_13_gram240_run0_eq

private def box27034_13_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram240_run0 0 0 0 6 (73001715535639) false).map Grid.toRows)
private def box27034_13_gram240_left : Option (Grid 12) := box27034_13_gram240_leftRows.map Grid.ofRows
private theorem box27034_13_gram240_left_eq : splitChild? row27034Orientation.signs box27034_13_gram240_run0 0 0 0 6 (73001715535639) false = box27034_13_gram240_left := by decide +kernel

private def box27034_13_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram240_run0 0 0 0 6 (73001715535639) true).map Grid.toRows)
private def box27034_13_gram240_right : Option (Grid 12) := box27034_13_gram240_rightRows.map Grid.ofRows
private theorem box27034_13_gram240_right_eq : splitChild? row27034Orientation.signs box27034_13_gram240_run0 0 0 0 6 (73001715535639) true = box27034_13_gram240_right := by decide +kernel

private def box27034_13_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram240_left.bind (run row27034Orientation.signs 4 0x41b0b460b1606140))).map Grid.toRows)
private def box27034_13_gram241_run0 : Option (Grid 12) := box27034_13_gram241_run0Rows.map Grid.ofRows
private theorem box27034_13_gram241_run0_eq : (box27034_13_gram240_left.bind (run row27034Orientation.signs 4 0x41b0b460b1606140)) = box27034_13_gram241_run0 := by decide +kernel

private theorem box27034_13_gram241_run : box27034_13_gram240_left.bind (run row27034Orientation.signs 4 0x41b0b460b1606140) = box27034_13_gram241_run0 :=
  box27034_13_gram241_run0_eq

def box27034_13_gram241 : Tree 12 := .close 4 0x41b0b460b1606140
private theorem box27034_13_gram241_checked : box27034_13_gram241.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram240_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram241_run (by decide +kernel)

private def box27034_13_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram240_right.bind (run row27034Orientation.signs 4 0xb463b46063406310))).map Grid.toRows)
private def box27034_13_gram242_run0 : Option (Grid 12) := box27034_13_gram242_run0Rows.map Grid.ofRows
private theorem box27034_13_gram242_run0_eq : (box27034_13_gram240_right.bind (run row27034Orientation.signs 4 0xb463b46063406310)) = box27034_13_gram242_run0 := by decide +kernel

private theorem box27034_13_gram242_run : box27034_13_gram240_right.bind (run row27034Orientation.signs 4 0xb463b46063406310) = box27034_13_gram242_run0 :=
  box27034_13_gram242_run0_eq

def box27034_13_gram242 : Tree 12 := .close 4 0xb463b46063406310
private theorem box27034_13_gram242_checked : box27034_13_gram242.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram240_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram242_run (by decide +kernel)

def box27034_13_gram240 : Tree 12 := .split 4 0x6143631061436340 0 6 (73001715535639) box27034_13_gram241 box27034_13_gram242
private theorem box27034_13_gram240_checked : box27034_13_gram240.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram232_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram240_run box27034_13_gram240_left_eq box27034_13_gram240_right_eq box27034_13_gram241_checked box27034_13_gram242_checked

def box27034_13_gram232 : Tree 12 := .split 2 0xb430b310 4 6 (-73001715535640) box27034_13_gram233 box27034_13_gram240
private theorem box27034_13_gram232_checked : box27034_13_gram232.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram222_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram232_run box27034_13_gram232_left_eq box27034_13_gram232_right_eq box27034_13_gram233_checked box27034_13_gram240_checked

def box27034_13_gram222 : Tree 12 := .split 1 0x6140 0 11 (69250730031354) box27034_13_gram223 box27034_13_gram232
private theorem box27034_13_gram222_checked : box27034_13_gram222.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram142_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram222_run box27034_13_gram222_left_eq box27034_13_gram222_right_eq box27034_13_gram223_checked box27034_13_gram232_checked

def box27034_13_gram142 : Tree 12 := .split 1 0x6320 4 6 (-118321138968951) box27034_13_gram143 box27034_13_gram222
theorem box27034_13_gram142_checked : box27034_13_gram142.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram141_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram142_run box27034_13_gram142_left_eq box27034_13_gram142_right_eq box27034_13_gram143_checked box27034_13_gram222_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
