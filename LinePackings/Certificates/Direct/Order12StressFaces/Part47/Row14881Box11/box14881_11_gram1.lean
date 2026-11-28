module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box11.Bounds

/-! # Gram checks for row 14881 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box14881_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram0_left.bind (run row14881Orientation.signs 32 0x32b8b38782b5b28587b382b021b0b1802180b2502130321050b8b097b38782b58193b09397839173807350b221b0b980b25070b950b8b09787b3b0939783807350b2b980b250b31070b950b8b09787b3b0939783807350b2b980b180b31070b9b09787b3b09397838073b980b18070b9b398b09787b3b09397838073b390b98070b9b09787b3b09397838073b980b31070b9b09787b3b09397838073b980b18070b9b398b09787b3b093b98070b9b398b097b093b98070b9b097b093b980b093))).map Grid.toRows)
private def box14881_11_gram1_run0 : Option (Grid 12) := box14881_11_gram1_run0Rows.map Grid.ofRows
private theorem box14881_11_gram1_run0_eq : (box14881_11_gram0_left.bind (run row14881Orientation.signs 32 0x32b8b38782b5b28587b382b021b0b1802180b2502130321050b8b097b38782b58193b09397839173807350b221b0b980b25070b950b8b09787b3b0939783807350b2b980b250b31070b950b8b09787b3b0939783807350b2b980b180b31070b9b09787b3b09397838073b980b18070b9b398b09787b3b09397838073b390b98070b9b09787b3b09397838073b980b31070b9b09787b3b09397838073b980b18070b9b398b09787b3b093b98070b9b398b097b093b98070b9b097b093b980b093)) = box14881_11_gram1_run0 := by decide +kernel

private def box14881_11_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram1_run0.bind (run row14881Orientation.signs 32 0x32b8b38782b5b28587b382b021b0b1802180b2502130321050b8b097b38782b58193b09397839173807350b221b0b980b25070b950b8b09787b3b0939783807350b2b980b250b31070b950b8b09787b3b0939783807350b2b980b180b31070b9b09787b3b09397838073b980b18070b9b398b09787b3b09397838073b390b980))).map Grid.toRows)
private def box14881_11_gram1_run32 : Option (Grid 12) := box14881_11_gram1_run32Rows.map Grid.ofRows
private theorem box14881_11_gram1_run32_eq : (box14881_11_gram1_run0.bind (run row14881Orientation.signs 32 0x32b8b38782b5b28587b382b021b0b1802180b2502130321050b8b097b38782b58193b09397839173807350b221b0b980b25070b950b8b09787b3b0939783807350b2b980b250b31070b950b8b09787b3b0939783807350b2b980b180b31070b9b09787b3b09397838073b980b18070b9b398b09787b3b09397838073b390b980)) = box14881_11_gram1_run32 := by decide +kernel

private def box14881_11_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram1_run32.bind (run row14881Orientation.signs 32 0x32b8b38782b5b28587b382b021b0b1802180b2502130321050b8b097b38782b58193b09397839173807350b221b0b980b25070b950b8b09787b3b09397838073))).map Grid.toRows)
private def box14881_11_gram1_run64 : Option (Grid 12) := box14881_11_gram1_run64Rows.map Grid.ofRows
private theorem box14881_11_gram1_run64_eq : (box14881_11_gram1_run32.bind (run row14881Orientation.signs 32 0x32b8b38782b5b28587b382b021b0b1802180b2502130321050b8b097b38782b58193b09397839173807350b221b0b980b25070b950b8b09787b3b09397838073)) = box14881_11_gram1_run64 := by decide +kernel

private theorem box14881_11_gram1_run : box14881_11_gram0_left.bind (run row14881Orientation.signs 96 0x32b8b38782b5b28587b382b021b0b1802180b2502130321050b8b097b38782b58193b09397839173807350b221b0b980b25070b950b8b09787b3b0939783807350b2b980b250b31070b950b8b09787b3b0939783807350b2b980b180b31070b9b09787b3b09397838073b980b18070b9b398b09787b3b09397838073b390b98070b9b09787b3b09397838073b980b31070b9b09787b3b09397838073b980b18070b9b398b09787b3b093b98070b9b398b097b093b98070b9b097b093b980b093) = box14881_11_gram1_run64 :=
  run_from_eq row14881Orientation.signs 32 64 0x32b8b38782b5b28587b382b021b0b1802180b2502130321050b8b097b38782b58193b09397839173807350b221b0b980b25070b950b8b09787b3b0939783807350b2b980b250b31070b950b8b09787b3b0939783807350b2b980b180b31070b9b09787b3b09397838073b980b18070b9b398b09787b3b09397838073b390b98070b9b09787b3b09397838073b980b31070b9b09787b3b09397838073b980b18070b9b398b09787b3b093b98070b9b398b097b093b98070b9b097b093b980b093 box14881_11_gram1_run0_eq (run_from_eq row14881Orientation.signs 32 32 0x32b8b38782b5b28587b382b021b0b1802180b2502130321050b8b097b38782b58193b09397839173807350b221b0b980b25070b950b8b09787b3b0939783807350b2b980b250b31070b950b8b09787b3b0939783807350b2b980b180b31070b9b09787b3b09397838073b980b18070b9b398b09787b3b09397838073b390b980 box14881_11_gram1_run32_eq (box14881_11_gram1_run64_eq))

private def box14881_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram1_run64 0 0 1 11 (74160204751396) false).map Grid.toRows)
private def box14881_11_gram1_left : Option (Grid 12) := box14881_11_gram1_leftRows.map Grid.ofRows
private theorem box14881_11_gram1_left_eq : splitChild? row14881Orientation.signs box14881_11_gram1_run64 0 0 1 11 (74160204751396) false = box14881_11_gram1_left := by decide +kernel

private def box14881_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram1_run64 0 0 1 11 (74160204751396) true).map Grid.toRows)
private def box14881_11_gram1_right : Option (Grid 12) := box14881_11_gram1_rightRows.map Grid.ofRows
private theorem box14881_11_gram1_right_eq : splitChild? row14881Orientation.signs box14881_11_gram1_run64 0 0 1 11 (74160204751396) true = box14881_11_gram1_right := by decide +kernel

private def box14881_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram1_left.bind (run row14881Orientation.signs 3 0xb28121303210))).map Grid.toRows)
private def box14881_11_gram2_run0 : Option (Grid 12) := box14881_11_gram2_run0Rows.map Grid.ofRows
private theorem box14881_11_gram2_run0_eq : (box14881_11_gram1_left.bind (run row14881Orientation.signs 3 0xb28121303210)) = box14881_11_gram2_run0 := by decide +kernel

private theorem box14881_11_gram2_run : box14881_11_gram1_left.bind (run row14881Orientation.signs 3 0xb28121303210) = box14881_11_gram2_run0 :=
  box14881_11_gram2_run0_eq

def box14881_11_gram2 : Tree 12 := .close 3 0xb28121303210
private theorem box14881_11_gram2_checked : box14881_11_gram2.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box14881_11_gram2_run (by decide +kernel)

private def box14881_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram1_right.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_11_gram3_run0 : Option (Grid 12) := box14881_11_gram3_run0Rows.map Grid.ofRows
private theorem box14881_11_gram3_run0_eq : (box14881_11_gram1_right.bind (run row14881Orientation.signs 1 0xb031)) = box14881_11_gram3_run0 := by decide +kernel

private theorem box14881_11_gram3_run : box14881_11_gram1_right.bind (run row14881Orientation.signs 1 0xb031) = box14881_11_gram3_run0 :=
  box14881_11_gram3_run0_eq

def box14881_11_gram3 : Tree 12 := .close 1 0xb031
private theorem box14881_11_gram3_checked : box14881_11_gram3.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box14881_11_gram3_run (by decide +kernel)

def box14881_11_gram1 : Tree 12 := .split 96 0x32b8b38782b5b28587b382b021b0b1802180b2502130321050b8b097b38782b58193b09397839173807350b221b0b980b25070b950b8b09787b3b0939783807350b2b980b250b31070b950b8b09787b3b0939783807350b2b980b180b31070b9b09787b3b09397838073b980b18070b9b398b09787b3b09397838073b390b98070b9b09787b3b09397838073b980b31070b9b09787b3b09397838073b980b18070b9b398b09787b3b093b98070b9b398b097b093b98070b9b097b093b980b093 1 11 (74160204751396) box14881_11_gram2 box14881_11_gram3
theorem box14881_11_gram1_checked : box14881_11_gram1.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box14881_11_gram1_run box14881_11_gram1_left_eq box14881_11_gram1_right_eq box14881_11_gram2_checked box14881_11_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
