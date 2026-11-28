module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box09.Bounds

/-! # Gram checks for row 12134 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12134_9_gram143_run : box12134_9_gram142_left.bind (run row12134Orientation.signs 0 0x0) = box12134_9_gram142_left :=
  run_from_zero row12134Orientation.signs 0 box12134_9_gram142_left

private def box12134_9_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram142_left 0 0 3 9 (161441033371359) false).map Grid.toRows)
private def box12134_9_gram143_left : Option (Grid 12) := box12134_9_gram143_leftRows.map Grid.ofRows
private theorem box12134_9_gram143_left_eq : splitChild? row12134Orientation.signs box12134_9_gram142_left 0 0 3 9 (161441033371359) false = box12134_9_gram143_left := by decide +kernel

private def box12134_9_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram142_left 0 0 3 9 (161441033371359) true).map Grid.toRows)
private def box12134_9_gram143_right : Option (Grid 12) := box12134_9_gram143_rightRows.map Grid.ofRows
private theorem box12134_9_gram143_right_eq : splitChild? row12134Orientation.signs box12134_9_gram142_left 0 0 3 9 (161441033371359) true = box12134_9_gram143_right := by decide +kernel

private theorem box12134_9_gram144_run : box12134_9_gram143_left.bind (run row12134Orientation.signs 0 0x0) = box12134_9_gram143_left :=
  run_from_zero row12134Orientation.signs 0 box12134_9_gram143_left

private def box12134_9_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram143_left 0 0 3 10 (-69358615698396) false).map Grid.toRows)
private def box12134_9_gram144_left : Option (Grid 12) := box12134_9_gram144_leftRows.map Grid.ofRows
private theorem box12134_9_gram144_left_eq : splitChild? row12134Orientation.signs box12134_9_gram143_left 0 0 3 10 (-69358615698396) false = box12134_9_gram144_left := by decide +kernel

private def box12134_9_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram143_left 0 0 3 10 (-69358615698396) true).map Grid.toRows)
private def box12134_9_gram144_right : Option (Grid 12) := box12134_9_gram144_rightRows.map Grid.ofRows
private theorem box12134_9_gram144_right_eq : splitChild? row12134Orientation.signs box12134_9_gram143_left 0 0 3 10 (-69358615698396) true = box12134_9_gram144_right := by decide +kernel

private theorem box12134_9_gram145_run : box12134_9_gram144_left.bind (run row12134Orientation.signs 0 0x0) = box12134_9_gram144_left :=
  run_from_zero row12134Orientation.signs 0 box12134_9_gram144_left

private def box12134_9_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram144_left 0 0 9 10 (69358615698395) false).map Grid.toRows)
private def box12134_9_gram145_left : Option (Grid 12) := box12134_9_gram145_leftRows.map Grid.ofRows
private theorem box12134_9_gram145_left_eq : splitChild? row12134Orientation.signs box12134_9_gram144_left 0 0 9 10 (69358615698395) false = box12134_9_gram145_left := by decide +kernel

private def box12134_9_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram144_left 0 0 9 10 (69358615698395) true).map Grid.toRows)
private def box12134_9_gram145_right : Option (Grid 12) := box12134_9_gram145_rightRows.map Grid.ofRows
private theorem box12134_9_gram145_right_eq : splitChild? row12134Orientation.signs box12134_9_gram144_left 0 0 9 10 (69358615698395) true = box12134_9_gram145_right := by decide +kernel

private def box12134_9_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram145_left.bind (run row12134Orientation.signs 18 0xb4a943a9a9b440314310b4a943a9a9b44031b4a943a9a9b4b4a9a9b4b4a9a9b4b4a997a4))).map Grid.toRows)
private def box12134_9_gram146_run0 : Option (Grid 12) := box12134_9_gram146_run0Rows.map Grid.ofRows
private theorem box12134_9_gram146_run0_eq : (box12134_9_gram145_left.bind (run row12134Orientation.signs 18 0xb4a943a9a9b440314310b4a943a9a9b44031b4a943a9a9b4b4a9a9b4b4a9a9b4b4a997a4)) = box12134_9_gram146_run0 := by decide +kernel

private theorem box12134_9_gram146_run : box12134_9_gram145_left.bind (run row12134Orientation.signs 18 0xb4a943a9a9b440314310b4a943a9a9b44031b4a943a9a9b4b4a9a9b4b4a9a9b4b4a997a4) = box12134_9_gram146_run0 :=
  box12134_9_gram146_run0_eq

private def box12134_9_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram146_run0 0 0 3 9 (138420428953118) false).map Grid.toRows)
private def box12134_9_gram146_left : Option (Grid 12) := box12134_9_gram146_leftRows.map Grid.ofRows
private theorem box12134_9_gram146_left_eq : splitChild? row12134Orientation.signs box12134_9_gram146_run0 0 0 3 9 (138420428953118) false = box12134_9_gram146_left := by decide +kernel

private def box12134_9_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram146_run0 0 0 3 9 (138420428953118) true).map Grid.toRows)
private def box12134_9_gram146_right : Option (Grid 12) := box12134_9_gram146_rightRows.map Grid.ofRows
private theorem box12134_9_gram146_right_eq : splitChild? row12134Orientation.signs box12134_9_gram146_run0 0 0 3 9 (138420428953118) true = box12134_9_gram146_right := by decide +kernel

private def box12134_9_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram146_left.bind (run row12134Orientation.signs 12 0xa39797a397838740a39784939783874043a9849340314310))).map Grid.toRows)
private def box12134_9_gram147_run0 : Option (Grid 12) := box12134_9_gram147_run0Rows.map Grid.ofRows
private theorem box12134_9_gram147_run0_eq : (box12134_9_gram146_left.bind (run row12134Orientation.signs 12 0xa39797a397838740a39784939783874043a9849340314310)) = box12134_9_gram147_run0 := by decide +kernel

private theorem box12134_9_gram147_run : box12134_9_gram146_left.bind (run row12134Orientation.signs 12 0xa39797a397838740a39784939783874043a9849340314310) = box12134_9_gram147_run0 :=
  box12134_9_gram147_run0_eq

def box12134_9_gram147 : Tree 12 := .close 12 0xa39797a397838740a39784939783874043a9849340314310
private theorem box12134_9_gram147_checked : box12134_9_gram147.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram146_left = true :=
  Tree.checkToFrom_close_eq box12134_9_gram147_run (by decide +kernel)

private def box12134_9_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram146_right.bind (run row12134Orientation.signs 21 0x91a7a19791a4a194719497a391a3a397a197917497a39783914387404310a9b484934031b4a943a9a9b4))).map Grid.toRows)
private def box12134_9_gram148_run0 : Option (Grid 12) := box12134_9_gram148_run0Rows.map Grid.ofRows
private theorem box12134_9_gram148_run0_eq : (box12134_9_gram146_right.bind (run row12134Orientation.signs 21 0x91a7a19791a4a194719497a391a3a397a197917497a39783914387404310a9b484934031b4a943a9a9b4)) = box12134_9_gram148_run0 := by decide +kernel

private theorem box12134_9_gram148_run : box12134_9_gram146_right.bind (run row12134Orientation.signs 21 0x91a7a19791a4a194719497a391a3a397a197917497a39783914387404310a9b484934031b4a943a9a9b4) = box12134_9_gram148_run0 :=
  box12134_9_gram148_run0_eq

def box12134_9_gram148 : Tree 12 := .close 21 0x91a7a19791a4a194719497a391a3a397a197917497a39783914387404310a9b484934031b4a943a9a9b4
private theorem box12134_9_gram148_checked : box12134_9_gram148.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram146_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram148_run (by decide +kernel)

def box12134_9_gram146 : Tree 12 := .split 18 0xb4a943a9a9b440314310b4a943a9a9b44031b4a943a9a9b4b4a9a9b4b4a9a9b4b4a997a4 3 9 (138420428953118) box12134_9_gram147 box12134_9_gram148
private theorem box12134_9_gram146_checked : box12134_9_gram146.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram145_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram146_run box12134_9_gram146_left_eq box12134_9_gram146_right_eq box12134_9_gram147_checked box12134_9_gram148_checked

private def box12134_9_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram145_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_9_gram149_run0 : Option (Grid 12) := box12134_9_gram149_run0Rows.map Grid.ofRows
private theorem box12134_9_gram149_run0_eq : (box12134_9_gram145_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_9_gram149_run0 := by decide +kernel

private theorem box12134_9_gram149_run : box12134_9_gram145_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_9_gram149_run0 :=
  box12134_9_gram149_run0_eq

private def box12134_9_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram149_run0 0 0 3 9 (138420428953118) false).map Grid.toRows)
private def box12134_9_gram149_left : Option (Grid 12) := box12134_9_gram149_leftRows.map Grid.ofRows
private theorem box12134_9_gram149_left_eq : splitChild? row12134Orientation.signs box12134_9_gram149_run0 0 0 3 9 (138420428953118) false = box12134_9_gram149_left := by decide +kernel

private def box12134_9_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram149_run0 0 0 3 9 (138420428953118) true).map Grid.toRows)
private def box12134_9_gram149_right : Option (Grid 12) := box12134_9_gram149_rightRows.map Grid.ofRows
private theorem box12134_9_gram149_right_eq : splitChild? row12134Orientation.signs box12134_9_gram149_run0 0 0 3 9 (138420428953118) true = box12134_9_gram149_right := by decide +kernel

private theorem box12134_9_gram150_run : box12134_9_gram149_left.bind (run row12134Orientation.signs 0 0x0) = box12134_9_gram149_left :=
  run_from_zero row12134Orientation.signs 0 box12134_9_gram149_left

private def box12134_9_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram149_left 0 0 3 10 (-92379220116637) false).map Grid.toRows)
private def box12134_9_gram150_left : Option (Grid 12) := box12134_9_gram150_leftRows.map Grid.ofRows
private theorem box12134_9_gram150_left_eq : splitChild? row12134Orientation.signs box12134_9_gram149_left 0 0 3 10 (-92379220116637) false = box12134_9_gram150_left := by decide +kernel

private def box12134_9_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram149_left 0 0 3 10 (-92379220116637) true).map Grid.toRows)
private def box12134_9_gram150_right : Option (Grid 12) := box12134_9_gram150_rightRows.map Grid.ofRows
private theorem box12134_9_gram150_right_eq : splitChild? row12134Orientation.signs box12134_9_gram149_left 0 0 3 10 (-92379220116637) true = box12134_9_gram150_right := by decide +kernel

private theorem box12134_9_gram151_run : box12134_9_gram150_left.bind (run row12134Orientation.signs 0 0x0) = box12134_9_gram150_left :=
  run_from_zero row12134Orientation.signs 0 box12134_9_gram150_left

private def box12134_9_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram150_left 0 0 9 10 (92379220116636) false).map Grid.toRows)
private def box12134_9_gram151_left : Option (Grid 12) := box12134_9_gram151_leftRows.map Grid.ofRows
private theorem box12134_9_gram151_left_eq : splitChild? row12134Orientation.signs box12134_9_gram150_left 0 0 9 10 (92379220116636) false = box12134_9_gram151_left := by decide +kernel

private def box12134_9_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram150_left 0 0 9 10 (92379220116636) true).map Grid.toRows)
private def box12134_9_gram151_right : Option (Grid 12) := box12134_9_gram151_rightRows.map Grid.ofRows
private theorem box12134_9_gram151_right_eq : splitChild? row12134Orientation.signs box12134_9_gram150_left 0 0 9 10 (92379220116636) true = box12134_9_gram151_right := by decide +kernel

private def box12134_9_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram151_left.bind (run row12134Orientation.signs 11 0xa3b9b3a9b3a7b794b39497a39783b4a943a987a3a893))).map Grid.toRows)
private def box12134_9_gram152_run0 : Option (Grid 12) := box12134_9_gram152_run0Rows.map Grid.ofRows
private theorem box12134_9_gram152_run0_eq : (box12134_9_gram151_left.bind (run row12134Orientation.signs 11 0xa3b9b3a9b3a7b794b39497a39783b4a943a987a3a893)) = box12134_9_gram152_run0 := by decide +kernel

private theorem box12134_9_gram152_run : box12134_9_gram151_left.bind (run row12134Orientation.signs 11 0xa3b9b3a9b3a7b794b39497a39783b4a943a987a3a893) = box12134_9_gram152_run0 :=
  box12134_9_gram152_run0_eq

def box12134_9_gram152 : Tree 12 := .close 11 0xa3b9b3a9b3a7b794b39497a39783b4a943a987a3a893
private theorem box12134_9_gram152_checked : box12134_9_gram152.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram151_left = true :=
  Tree.checkToFrom_close_eq box12134_9_gram152_run (by decide +kernel)

private def box12134_9_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram151_right.bind (run row12134Orientation.signs 17 0x97a397839741874097bab79470848493978391838173403197bab4a943a987a3a893))).map Grid.toRows)
private def box12134_9_gram153_run0 : Option (Grid 12) := box12134_9_gram153_run0Rows.map Grid.ofRows
private theorem box12134_9_gram153_run0_eq : (box12134_9_gram151_right.bind (run row12134Orientation.signs 17 0x97a397839741874097bab79470848493978391838173403197bab4a943a987a3a893)) = box12134_9_gram153_run0 := by decide +kernel

private theorem box12134_9_gram153_run : box12134_9_gram151_right.bind (run row12134Orientation.signs 17 0x97a397839741874097bab79470848493978391838173403197bab4a943a987a3a893) = box12134_9_gram153_run0 :=
  box12134_9_gram153_run0_eq

def box12134_9_gram153 : Tree 12 := .close 17 0x97a397839741874097bab79470848493978391838173403197bab4a943a987a3a893
private theorem box12134_9_gram153_checked : box12134_9_gram153.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram151_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram153_run (by decide +kernel)

def box12134_9_gram151 : Tree 12 := .split 0 0x0 9 10 (92379220116636) box12134_9_gram152 box12134_9_gram153
private theorem box12134_9_gram151_checked : box12134_9_gram151.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram150_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram151_run box12134_9_gram151_left_eq box12134_9_gram151_right_eq box12134_9_gram152_checked box12134_9_gram153_checked

private def box12134_9_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram150_right.bind (run row12134Orientation.signs 3 0x978387a3a893))).map Grid.toRows)
private def box12134_9_gram154_run0 : Option (Grid 12) := box12134_9_gram154_run0Rows.map Grid.ofRows
private theorem box12134_9_gram154_run0_eq : (box12134_9_gram150_right.bind (run row12134Orientation.signs 3 0x978387a3a893)) = box12134_9_gram154_run0 := by decide +kernel

private theorem box12134_9_gram154_run : box12134_9_gram150_right.bind (run row12134Orientation.signs 3 0x978387a3a893) = box12134_9_gram154_run0 :=
  box12134_9_gram154_run0_eq

private def box12134_9_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram154_run0 0 0 9 10 (92379220116636) false).map Grid.toRows)
private def box12134_9_gram154_left : Option (Grid 12) := box12134_9_gram154_leftRows.map Grid.ofRows
private theorem box12134_9_gram154_left_eq : splitChild? row12134Orientation.signs box12134_9_gram154_run0 0 0 9 10 (92379220116636) false = box12134_9_gram154_left := by decide +kernel

private def box12134_9_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram154_run0 0 0 9 10 (92379220116636) true).map Grid.toRows)
private def box12134_9_gram154_right : Option (Grid 12) := box12134_9_gram154_rightRows.map Grid.ofRows
private theorem box12134_9_gram154_right_eq : splitChild? row12134Orientation.signs box12134_9_gram154_run0 0 0 9 10 (92379220116636) true = box12134_9_gram154_right := by decide +kernel

private def box12134_9_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram154_left.bind (run row12134Orientation.signs 6 0x304143b943a9b3a7b79497a3))).map Grid.toRows)
private def box12134_9_gram155_run0 : Option (Grid 12) := box12134_9_gram155_run0Rows.map Grid.ofRows
private theorem box12134_9_gram155_run0_eq : (box12134_9_gram154_left.bind (run row12134Orientation.signs 6 0x304143b943a9b3a7b79497a3)) = box12134_9_gram155_run0 := by decide +kernel

private theorem box12134_9_gram155_run : box12134_9_gram154_left.bind (run row12134Orientation.signs 6 0x304143b943a9b3a7b79497a3) = box12134_9_gram155_run0 :=
  box12134_9_gram155_run0_eq

def box12134_9_gram155 : Tree 12 := .close 6 0x304143b943a9b3a7b79497a3
private theorem box12134_9_gram155_checked : box12134_9_gram155.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram154_left = true :=
  Tree.checkToFrom_close_eq box12134_9_gram155_run (by decide +kernel)

private def box12134_9_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram154_right.bind (run row12134Orientation.signs 11 0xa3b9b3a9b3a7b794b39497a39783b4a943a987a3a893))).map Grid.toRows)
private def box12134_9_gram156_run0 : Option (Grid 12) := box12134_9_gram156_run0Rows.map Grid.ofRows
private theorem box12134_9_gram156_run0_eq : (box12134_9_gram154_right.bind (run row12134Orientation.signs 11 0xa3b9b3a9b3a7b794b39497a39783b4a943a987a3a893)) = box12134_9_gram156_run0 := by decide +kernel

private theorem box12134_9_gram156_run : box12134_9_gram154_right.bind (run row12134Orientation.signs 11 0xa3b9b3a9b3a7b794b39497a39783b4a943a987a3a893) = box12134_9_gram156_run0 :=
  box12134_9_gram156_run0_eq

def box12134_9_gram156 : Tree 12 := .close 11 0xa3b9b3a9b3a7b794b39497a39783b4a943a987a3a893
private theorem box12134_9_gram156_checked : box12134_9_gram156.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram154_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram156_run (by decide +kernel)

def box12134_9_gram154 : Tree 12 := .split 3 0x978387a3a893 9 10 (92379220116636) box12134_9_gram155 box12134_9_gram156
private theorem box12134_9_gram154_checked : box12134_9_gram154.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram150_right = true :=
  Tree.checkToFrom_split_eq box12134_9_gram154_run box12134_9_gram154_left_eq box12134_9_gram154_right_eq box12134_9_gram155_checked box12134_9_gram156_checked

def box12134_9_gram150 : Tree 12 := .split 0 0x0 3 10 (-92379220116637) box12134_9_gram151 box12134_9_gram154
private theorem box12134_9_gram150_checked : box12134_9_gram150.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram149_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram150_run box12134_9_gram150_left_eq box12134_9_gram150_right_eq box12134_9_gram151_checked box12134_9_gram154_checked

private def box12134_9_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram149_right.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_9_gram157_run0 : Option (Grid 12) := box12134_9_gram157_run0Rows.map Grid.ofRows
private theorem box12134_9_gram157_run0_eq : (box12134_9_gram149_right.bind (run row12134Orientation.signs 1 0x8193)) = box12134_9_gram157_run0 := by decide +kernel

private theorem box12134_9_gram157_run : box12134_9_gram149_right.bind (run row12134Orientation.signs 1 0x8193) = box12134_9_gram157_run0 :=
  box12134_9_gram157_run0_eq

private def box12134_9_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram157_run0 0 0 3 10 (-92379220116637) false).map Grid.toRows)
private def box12134_9_gram157_left : Option (Grid 12) := box12134_9_gram157_leftRows.map Grid.ofRows
private theorem box12134_9_gram157_left_eq : splitChild? row12134Orientation.signs box12134_9_gram157_run0 0 0 3 10 (-92379220116637) false = box12134_9_gram157_left := by decide +kernel

private def box12134_9_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram157_run0 0 0 3 10 (-92379220116637) true).map Grid.toRows)
private def box12134_9_gram157_right : Option (Grid 12) := box12134_9_gram157_rightRows.map Grid.ofRows
private theorem box12134_9_gram157_right_eq : splitChild? row12134Orientation.signs box12134_9_gram157_run0 0 0 3 10 (-92379220116637) true = box12134_9_gram157_right := by decide +kernel

private def box12134_9_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram157_left.bind (run row12134Orientation.signs 5 0x90319183817387a3a893))).map Grid.toRows)
private def box12134_9_gram158_run0 : Option (Grid 12) := box12134_9_gram158_run0Rows.map Grid.ofRows
private theorem box12134_9_gram158_run0_eq : (box12134_9_gram157_left.bind (run row12134Orientation.signs 5 0x90319183817387a3a893)) = box12134_9_gram158_run0 := by decide +kernel

private theorem box12134_9_gram158_run : box12134_9_gram157_left.bind (run row12134Orientation.signs 5 0x90319183817387a3a893) = box12134_9_gram158_run0 :=
  box12134_9_gram158_run0_eq

private def box12134_9_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram158_run0 0 0 9 10 (92379220116636) false).map Grid.toRows)
private def box12134_9_gram158_left : Option (Grid 12) := box12134_9_gram158_leftRows.map Grid.ofRows
private theorem box12134_9_gram158_left_eq : splitChild? row12134Orientation.signs box12134_9_gram158_run0 0 0 9 10 (92379220116636) false = box12134_9_gram158_left := by decide +kernel

private def box12134_9_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram158_run0 0 0 9 10 (92379220116636) true).map Grid.toRows)
private def box12134_9_gram158_right : Option (Grid 12) := box12134_9_gram158_rightRows.map Grid.ofRows
private theorem box12134_9_gram158_right_eq : splitChild? row12134Orientation.signs box12134_9_gram158_run0 0 0 9 10 (92379220116636) true = box12134_9_gram158_right := by decide +kernel

private def box12134_9_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram158_left.bind (run row12134Orientation.signs 12 0x31a991a7a197a194917497a3978387418493974143a997a4))).map Grid.toRows)
private def box12134_9_gram159_run0 : Option (Grid 12) := box12134_9_gram159_run0Rows.map Grid.ofRows
private theorem box12134_9_gram159_run0_eq : (box12134_9_gram158_left.bind (run row12134Orientation.signs 12 0x31a991a7a197a194917497a3978387418493974143a997a4)) = box12134_9_gram159_run0 := by decide +kernel

private theorem box12134_9_gram159_run : box12134_9_gram158_left.bind (run row12134Orientation.signs 12 0x31a991a7a197a194917497a3978387418493974143a997a4) = box12134_9_gram159_run0 :=
  box12134_9_gram159_run0_eq

def box12134_9_gram159 : Tree 12 := .close 12 0x31a991a7a197a194917497a3978387418493974143a997a4
private theorem box12134_9_gram159_checked : box12134_9_gram159.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram158_left = true :=
  Tree.checkToFrom_close_eq box12134_9_gram159_run (by decide +kernel)

private def box12134_9_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram158_right.bind (run row12134Orientation.signs 13 0x431040a9439890a490a3a07370818471403143a987a3a893a093))).map Grid.toRows)
private def box12134_9_gram160_run0 : Option (Grid 12) := box12134_9_gram160_run0Rows.map Grid.ofRows
private theorem box12134_9_gram160_run0_eq : (box12134_9_gram158_right.bind (run row12134Orientation.signs 13 0x431040a9439890a490a3a07370818471403143a987a3a893a093)) = box12134_9_gram160_run0 := by decide +kernel

private theorem box12134_9_gram160_run : box12134_9_gram158_right.bind (run row12134Orientation.signs 13 0x431040a9439890a490a3a07370818471403143a987a3a893a093) = box12134_9_gram160_run0 :=
  box12134_9_gram160_run0_eq

def box12134_9_gram160 : Tree 12 := .close 13 0x431040a9439890a490a3a07370818471403143a987a3a893a093
private theorem box12134_9_gram160_checked : box12134_9_gram160.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram158_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram160_run (by decide +kernel)

def box12134_9_gram158 : Tree 12 := .split 5 0x90319183817387a3a893 9 10 (92379220116636) box12134_9_gram159 box12134_9_gram160
private theorem box12134_9_gram158_checked : box12134_9_gram158.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram157_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram158_run box12134_9_gram158_left_eq box12134_9_gram158_right_eq box12134_9_gram159_checked box12134_9_gram160_checked

private def box12134_9_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram157_right.bind (run row12134Orientation.signs 4 0xa073708187a3a893))).map Grid.toRows)
private def box12134_9_gram161_run0 : Option (Grid 12) := box12134_9_gram161_run0Rows.map Grid.ofRows
private theorem box12134_9_gram161_run0_eq : (box12134_9_gram157_right.bind (run row12134Orientation.signs 4 0xa073708187a3a893)) = box12134_9_gram161_run0 := by decide +kernel

private theorem box12134_9_gram161_run : box12134_9_gram157_right.bind (run row12134Orientation.signs 4 0xa073708187a3a893) = box12134_9_gram161_run0 :=
  box12134_9_gram161_run0_eq

private def box12134_9_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram161_run0 0 0 9 10 (92379220116636) false).map Grid.toRows)
private def box12134_9_gram161_left : Option (Grid 12) := box12134_9_gram161_leftRows.map Grid.ofRows
private theorem box12134_9_gram161_left_eq : splitChild? row12134Orientation.signs box12134_9_gram161_run0 0 0 9 10 (92379220116636) false = box12134_9_gram161_left := by decide +kernel

private def box12134_9_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram161_run0 0 0 9 10 (92379220116636) true).map Grid.toRows)
private def box12134_9_gram161_right : Option (Grid 12) := box12134_9_gram161_rightRows.map Grid.ofRows
private theorem box12134_9_gram161_right_eq : splitChild? row12134Orientation.signs box12134_9_gram161_run0 0 0 9 10 (92379220116636) true = box12134_9_gram161_right := by decide +kernel

private def box12134_9_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram161_left.bind (run row12134Orientation.signs 25 0x90414031431090a3a0734391709190414031431043bab3a9b3a7b794b394917497a397834031b4a943a997a487a390a3a893))).map Grid.toRows)
private def box12134_9_gram162_run0 : Option (Grid 12) := box12134_9_gram162_run0Rows.map Grid.ofRows
private theorem box12134_9_gram162_run0_eq : (box12134_9_gram161_left.bind (run row12134Orientation.signs 25 0x90414031431090a3a0734391709190414031431043bab3a9b3a7b794b394917497a397834031b4a943a997a487a390a3a893)) = box12134_9_gram162_run0 := by decide +kernel

private theorem box12134_9_gram162_run : box12134_9_gram161_left.bind (run row12134Orientation.signs 25 0x90414031431090a3a0734391709190414031431043bab3a9b3a7b794b394917497a397834031b4a943a997a487a390a3a893) = box12134_9_gram162_run0 :=
  box12134_9_gram162_run0_eq

def box12134_9_gram162 : Tree 12 := .close 25 0x90414031431090a3a0734391709190414031431043bab3a9b3a7b794b394917497a397834031b4a943a997a487a390a3a893
private theorem box12134_9_gram162_checked : box12134_9_gram162.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram161_left = true :=
  Tree.checkToFrom_close_eq box12134_9_gram162_run (by decide +kernel)

private def box12134_9_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram161_right.bind (run row12134Orientation.signs 23 0x431043bab3a940a9b3a790a4b794b394a09490a3a0939783a0734031431090a4708484934031b4a943a987a3a893))).map Grid.toRows)
private def box12134_9_gram163_run0 : Option (Grid 12) := box12134_9_gram163_run0Rows.map Grid.ofRows
private theorem box12134_9_gram163_run0_eq : (box12134_9_gram161_right.bind (run row12134Orientation.signs 23 0x431043bab3a940a9b3a790a4b794b394a09490a3a0939783a0734031431090a4708484934031b4a943a987a3a893)) = box12134_9_gram163_run0 := by decide +kernel

private theorem box12134_9_gram163_run : box12134_9_gram161_right.bind (run row12134Orientation.signs 23 0x431043bab3a940a9b3a790a4b794b394a09490a3a0939783a0734031431090a4708484934031b4a943a987a3a893) = box12134_9_gram163_run0 :=
  box12134_9_gram163_run0_eq

def box12134_9_gram163 : Tree 12 := .close 23 0x431043bab3a940a9b3a790a4b794b394a09490a3a0939783a0734031431090a4708484934031b4a943a987a3a893
private theorem box12134_9_gram163_checked : box12134_9_gram163.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram161_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram163_run (by decide +kernel)

def box12134_9_gram161 : Tree 12 := .split 4 0xa073708187a3a893 9 10 (92379220116636) box12134_9_gram162 box12134_9_gram163
private theorem box12134_9_gram161_checked : box12134_9_gram161.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram157_right = true :=
  Tree.checkToFrom_split_eq box12134_9_gram161_run box12134_9_gram161_left_eq box12134_9_gram161_right_eq box12134_9_gram162_checked box12134_9_gram163_checked

def box12134_9_gram157 : Tree 12 := .split 1 0x8193 3 10 (-92379220116637) box12134_9_gram158 box12134_9_gram161
private theorem box12134_9_gram157_checked : box12134_9_gram157.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram149_right = true :=
  Tree.checkToFrom_split_eq box12134_9_gram157_run box12134_9_gram157_left_eq box12134_9_gram157_right_eq box12134_9_gram158_checked box12134_9_gram161_checked

def box12134_9_gram149 : Tree 12 := .split 1 0xb4a9 3 9 (138420428953118) box12134_9_gram150 box12134_9_gram157
private theorem box12134_9_gram149_checked : box12134_9_gram149.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram145_right = true :=
  Tree.checkToFrom_split_eq box12134_9_gram149_run box12134_9_gram149_left_eq box12134_9_gram149_right_eq box12134_9_gram150_checked box12134_9_gram157_checked

def box12134_9_gram145 : Tree 12 := .split 0 0x0 9 10 (69358615698395) box12134_9_gram146 box12134_9_gram149
private theorem box12134_9_gram145_checked : box12134_9_gram145.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram144_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram145_run box12134_9_gram145_left_eq box12134_9_gram145_right_eq box12134_9_gram146_checked box12134_9_gram149_checked

private theorem box12134_9_gram164_run : box12134_9_gram144_right.bind (run row12134Orientation.signs 0 0x0) = box12134_9_gram144_right :=
  run_from_zero row12134Orientation.signs 0 box12134_9_gram144_right

private def box12134_9_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram144_right 0 0 9 10 (69358615698395) false).map Grid.toRows)
private def box12134_9_gram164_left : Option (Grid 12) := box12134_9_gram164_leftRows.map Grid.ofRows
private theorem box12134_9_gram164_left_eq : splitChild? row12134Orientation.signs box12134_9_gram144_right 0 0 9 10 (69358615698395) false = box12134_9_gram164_left := by decide +kernel

private def box12134_9_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram144_right 0 0 9 10 (69358615698395) true).map Grid.toRows)
private def box12134_9_gram164_right : Option (Grid 12) := box12134_9_gram164_rightRows.map Grid.ofRows
private theorem box12134_9_gram164_right_eq : splitChild? row12134Orientation.signs box12134_9_gram144_right 0 0 9 10 (69358615698395) true = box12134_9_gram164_right := by decide +kernel

private def box12134_9_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram164_left.bind (run row12134Orientation.signs 25 0x30a990a4a394a094a073704340314310a394a043904390414031431043a9a9b44031b4a943a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_9_gram165_run0 : Option (Grid 12) := box12134_9_gram165_run0Rows.map Grid.ofRows
private theorem box12134_9_gram165_run0_eq : (box12134_9_gram164_left.bind (run row12134Orientation.signs 25 0x30a990a4a394a094a073704340314310a394a043904390414031431043a9a9b44031b4a943a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_9_gram165_run0 := by decide +kernel

private theorem box12134_9_gram165_run : box12134_9_gram164_left.bind (run row12134Orientation.signs 25 0x30a990a4a394a094a073704340314310a394a043904390414031431043a9a9b44031b4a943a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_9_gram165_run0 :=
  box12134_9_gram165_run0_eq

def box12134_9_gram165 : Tree 12 := .close 25 0x30a990a4a394a094a073704340314310a394a043904390414031431043a9a9b44031b4a943a9a9b4b4a9a9b4b4a9a9b4b4a9
private theorem box12134_9_gram165_checked : box12134_9_gram165.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram164_left = true :=
  Tree.checkToFrom_close_eq box12134_9_gram165_run (by decide +kernel)

private def box12134_9_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram164_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_9_gram166_run0 : Option (Grid 12) := box12134_9_gram166_run0Rows.map Grid.ofRows
private theorem box12134_9_gram166_run0_eq : (box12134_9_gram164_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_9_gram166_run0 := by decide +kernel

private theorem box12134_9_gram166_run : box12134_9_gram164_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_9_gram166_run0 :=
  box12134_9_gram166_run0_eq

private def box12134_9_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram166_run0 0 0 3 9 (138420428953118) false).map Grid.toRows)
private def box12134_9_gram166_left : Option (Grid 12) := box12134_9_gram166_leftRows.map Grid.ofRows
private theorem box12134_9_gram166_left_eq : splitChild? row12134Orientation.signs box12134_9_gram166_run0 0 0 3 9 (138420428953118) false = box12134_9_gram166_left := by decide +kernel

private def box12134_9_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram166_run0 0 0 3 9 (138420428953118) true).map Grid.toRows)
private def box12134_9_gram166_right : Option (Grid 12) := box12134_9_gram166_rightRows.map Grid.ofRows
private theorem box12134_9_gram166_right_eq : splitChild? row12134Orientation.signs box12134_9_gram166_run0 0 0 3 9 (138420428953118) true = box12134_9_gram166_right := by decide +kernel

private theorem box12134_9_gram167_run : box12134_9_gram166_left.bind (run row12134Orientation.signs 0 0x0) = box12134_9_gram166_left :=
  run_from_zero row12134Orientation.signs 0 box12134_9_gram166_left

private def box12134_9_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram166_left 0 0 3 10 (-46338011280155) false).map Grid.toRows)
private def box12134_9_gram167_left : Option (Grid 12) := box12134_9_gram167_leftRows.map Grid.ofRows
private theorem box12134_9_gram167_left_eq : splitChild? row12134Orientation.signs box12134_9_gram166_left 0 0 3 10 (-46338011280155) false = box12134_9_gram167_left := by decide +kernel

private def box12134_9_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram166_left 0 0 3 10 (-46338011280155) true).map Grid.toRows)
private def box12134_9_gram167_right : Option (Grid 12) := box12134_9_gram167_rightRows.map Grid.ofRows
private theorem box12134_9_gram167_right_eq : splitChild? row12134Orientation.signs box12134_9_gram166_left 0 0 3 10 (-46338011280155) true = box12134_9_gram167_right := by decide +kernel

private def box12134_9_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram167_left.bind (run row12134Orientation.signs 27 0x907497a390a39783a073a943a0437043403187404310708484934031431043bab3a9b39440314310b3a7b7949783403143a987a3a893))).map Grid.toRows)
private def box12134_9_gram168_run0 : Option (Grid 12) := box12134_9_gram168_run0Rows.map Grid.ofRows
private theorem box12134_9_gram168_run0_eq : (box12134_9_gram167_left.bind (run row12134Orientation.signs 27 0x907497a390a39783a073a943a0437043403187404310708484934031431043bab3a9b39440314310b3a7b7949783403143a987a3a893)) = box12134_9_gram168_run0 := by decide +kernel

private theorem box12134_9_gram168_run : box12134_9_gram167_left.bind (run row12134Orientation.signs 27 0x907497a390a39783a073a943a0437043403187404310708484934031431043bab3a9b39440314310b3a7b7949783403143a987a3a893) = box12134_9_gram168_run0 :=
  box12134_9_gram168_run0_eq

def box12134_9_gram168 : Tree 12 := .close 27 0x907497a390a39783a073a943a0437043403187404310708484934031431043bab3a9b39440314310b3a7b7949783403143a987a3a893
private theorem box12134_9_gram168_checked : box12134_9_gram168.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram167_left = true :=
  Tree.checkToFrom_close_eq box12134_9_gram168_run (by decide +kernel)

private def box12134_9_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram167_right.bind (run row12134Orientation.signs 6 0x93a4431040314310403143a9))).map Grid.toRows)
private def box12134_9_gram169_run0 : Option (Grid 12) := box12134_9_gram169_run0Rows.map Grid.ofRows
private theorem box12134_9_gram169_run0_eq : (box12134_9_gram167_right.bind (run row12134Orientation.signs 6 0x93a4431040314310403143a9)) = box12134_9_gram169_run0 := by decide +kernel

private theorem box12134_9_gram169_run : box12134_9_gram167_right.bind (run row12134Orientation.signs 6 0x93a4431040314310403143a9) = box12134_9_gram169_run0 :=
  box12134_9_gram169_run0_eq

def box12134_9_gram169 : Tree 12 := .close 6 0x93a4431040314310403143a9
private theorem box12134_9_gram169_checked : box12134_9_gram169.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram167_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram169_run (by decide +kernel)

def box12134_9_gram167 : Tree 12 := .split 0 0x0 3 10 (-46338011280155) box12134_9_gram168 box12134_9_gram169
private theorem box12134_9_gram167_checked : box12134_9_gram167.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram166_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram167_run box12134_9_gram167_left_eq box12134_9_gram167_right_eq box12134_9_gram168_checked box12134_9_gram169_checked

private theorem box12134_9_gram170_run : box12134_9_gram166_right.bind (run row12134Orientation.signs 0 0x0) = box12134_9_gram166_right :=
  run_from_zero row12134Orientation.signs 0 box12134_9_gram166_right

private def box12134_9_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram166_right 0 0 3 10 (-46338011280155) false).map Grid.toRows)
private def box12134_9_gram170_left : Option (Grid 12) := box12134_9_gram170_leftRows.map Grid.ofRows
private theorem box12134_9_gram170_left_eq : splitChild? row12134Orientation.signs box12134_9_gram166_right 0 0 3 10 (-46338011280155) false = box12134_9_gram170_left := by decide +kernel

private def box12134_9_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram166_right 0 0 3 10 (-46338011280155) true).map Grid.toRows)
private def box12134_9_gram170_right : Option (Grid 12) := box12134_9_gram170_rightRows.map Grid.ofRows
private theorem box12134_9_gram170_right_eq : splitChild? row12134Orientation.signs box12134_9_gram166_right 0 0 3 10 (-46338011280155) true = box12134_9_gram170_right := by decide +kernel

private theorem box12134_9_gram171_run : box12134_9_gram170_left.bind (run row12134Orientation.signs 0 0x0) = box12134_9_gram170_left :=
  run_from_zero row12134Orientation.signs 0 box12134_9_gram170_left

private def box12134_9_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram170_left 0 0 9 10 (92379220116636) false).map Grid.toRows)
private def box12134_9_gram171_left : Option (Grid 12) := box12134_9_gram171_leftRows.map Grid.ofRows
private theorem box12134_9_gram171_left_eq : splitChild? row12134Orientation.signs box12134_9_gram170_left 0 0 9 10 (92379220116636) false = box12134_9_gram171_left := by decide +kernel

private def box12134_9_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram170_left 0 0 9 10 (92379220116636) true).map Grid.toRows)
private def box12134_9_gram171_right : Option (Grid 12) := box12134_9_gram171_rightRows.map Grid.ofRows
private theorem box12134_9_gram171_right_eq : splitChild? row12134Orientation.signs box12134_9_gram170_left 0 0 9 10 (92379220116636) true = box12134_9_gram171_right := by decide +kernel

private def box12134_9_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram171_left.bind (run row12134Orientation.signs 19 0x70434310709390414031431043bab3a9b3a7b794b394917497a397834031b4a943a987a3a893))).map Grid.toRows)
private def box12134_9_gram172_run0 : Option (Grid 12) := box12134_9_gram172_run0Rows.map Grid.ofRows
private theorem box12134_9_gram172_run0_eq : (box12134_9_gram171_left.bind (run row12134Orientation.signs 19 0x70434310709390414031431043bab3a9b3a7b794b394917497a397834031b4a943a987a3a893)) = box12134_9_gram172_run0 := by decide +kernel

private theorem box12134_9_gram172_run : box12134_9_gram171_left.bind (run row12134Orientation.signs 19 0x70434310709390414031431043bab3a9b3a7b794b394917497a397834031b4a943a987a3a893) = box12134_9_gram172_run0 :=
  box12134_9_gram172_run0_eq

def box12134_9_gram172 : Tree 12 := .close 19 0x70434310709390414031431043bab3a9b3a7b794b394917497a397834031b4a943a987a3a893
private theorem box12134_9_gram172_checked : box12134_9_gram172.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram171_left = true :=
  Tree.checkToFrom_close_eq box12134_9_gram172_run (by decide +kernel)

private def box12134_9_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram171_right.bind (run row12134Orientation.signs 11 0x304143bab3a9b3a7b794b3949783b4a943a987a3a893))).map Grid.toRows)
private def box12134_9_gram173_run0 : Option (Grid 12) := box12134_9_gram173_run0Rows.map Grid.ofRows
private theorem box12134_9_gram173_run0_eq : (box12134_9_gram171_right.bind (run row12134Orientation.signs 11 0x304143bab3a9b3a7b794b3949783b4a943a987a3a893)) = box12134_9_gram173_run0 := by decide +kernel

private theorem box12134_9_gram173_run : box12134_9_gram171_right.bind (run row12134Orientation.signs 11 0x304143bab3a9b3a7b794b3949783b4a943a987a3a893) = box12134_9_gram173_run0 :=
  box12134_9_gram173_run0_eq

def box12134_9_gram173 : Tree 12 := .close 11 0x304143bab3a9b3a7b794b3949783b4a943a987a3a893
private theorem box12134_9_gram173_checked : box12134_9_gram173.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram171_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram173_run (by decide +kernel)

def box12134_9_gram171 : Tree 12 := .split 0 0x0 9 10 (92379220116636) box12134_9_gram172 box12134_9_gram173
private theorem box12134_9_gram171_checked : box12134_9_gram171.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram170_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram171_run box12134_9_gram171_left_eq box12134_9_gram171_right_eq box12134_9_gram172_checked box12134_9_gram173_checked

private def box12134_9_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram170_right.bind (run row12134Orientation.signs 13 0xa394a943431040314310403143a943919174978397a387a3a893))).map Grid.toRows)
private def box12134_9_gram174_run0 : Option (Grid 12) := box12134_9_gram174_run0Rows.map Grid.ofRows
private theorem box12134_9_gram174_run0_eq : (box12134_9_gram170_right.bind (run row12134Orientation.signs 13 0xa394a943431040314310403143a943919174978397a387a3a893)) = box12134_9_gram174_run0 := by decide +kernel

private theorem box12134_9_gram174_run : box12134_9_gram170_right.bind (run row12134Orientation.signs 13 0xa394a943431040314310403143a943919174978397a387a3a893) = box12134_9_gram174_run0 :=
  box12134_9_gram174_run0_eq

def box12134_9_gram174 : Tree 12 := .close 13 0xa394a943431040314310403143a943919174978397a387a3a893
private theorem box12134_9_gram174_checked : box12134_9_gram174.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram170_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram174_run (by decide +kernel)

def box12134_9_gram170 : Tree 12 := .split 0 0x0 3 10 (-46338011280155) box12134_9_gram171 box12134_9_gram174
private theorem box12134_9_gram170_checked : box12134_9_gram170.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram166_right = true :=
  Tree.checkToFrom_split_eq box12134_9_gram170_run box12134_9_gram170_left_eq box12134_9_gram170_right_eq box12134_9_gram171_checked box12134_9_gram174_checked

def box12134_9_gram166 : Tree 12 := .split 1 0xb4a9 3 9 (138420428953118) box12134_9_gram167 box12134_9_gram170
private theorem box12134_9_gram166_checked : box12134_9_gram166.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram164_right = true :=
  Tree.checkToFrom_split_eq box12134_9_gram166_run box12134_9_gram166_left_eq box12134_9_gram166_right_eq box12134_9_gram167_checked box12134_9_gram170_checked

def box12134_9_gram164 : Tree 12 := .split 0 0x0 9 10 (69358615698395) box12134_9_gram165 box12134_9_gram166
private theorem box12134_9_gram164_checked : box12134_9_gram164.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram144_right = true :=
  Tree.checkToFrom_split_eq box12134_9_gram164_run box12134_9_gram164_left_eq box12134_9_gram164_right_eq box12134_9_gram165_checked box12134_9_gram166_checked

def box12134_9_gram144 : Tree 12 := .split 0 0x0 3 10 (-69358615698396) box12134_9_gram145 box12134_9_gram164
private theorem box12134_9_gram144_checked : box12134_9_gram144.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram143_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram144_run box12134_9_gram144_left_eq box12134_9_gram144_right_eq box12134_9_gram145_checked box12134_9_gram164_checked

private theorem box12134_9_gram175_run : box12134_9_gram143_right.bind (run row12134Orientation.signs 0 0x0) = box12134_9_gram143_right :=
  run_from_zero row12134Orientation.signs 0 box12134_9_gram143_right

private def box12134_9_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram143_right 0 0 3 10 (-69358615698396) false).map Grid.toRows)
private def box12134_9_gram175_left : Option (Grid 12) := box12134_9_gram175_leftRows.map Grid.ofRows
private theorem box12134_9_gram175_left_eq : splitChild? row12134Orientation.signs box12134_9_gram143_right 0 0 3 10 (-69358615698396) false = box12134_9_gram175_left := by decide +kernel

private def box12134_9_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram143_right 0 0 3 10 (-69358615698396) true).map Grid.toRows)
private def box12134_9_gram175_right : Option (Grid 12) := box12134_9_gram175_rightRows.map Grid.ofRows
private theorem box12134_9_gram175_right_eq : splitChild? row12134Orientation.signs box12134_9_gram143_right 0 0 3 10 (-69358615698396) true = box12134_9_gram175_right := by decide +kernel

private theorem box12134_9_gram176_run : box12134_9_gram175_left.bind (run row12134Orientation.signs 0 0x0) = box12134_9_gram175_left :=
  run_from_zero row12134Orientation.signs 0 box12134_9_gram175_left

private def box12134_9_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram175_left 0 0 9 10 (69358615698395) false).map Grid.toRows)
private def box12134_9_gram176_left : Option (Grid 12) := box12134_9_gram176_leftRows.map Grid.ofRows
private theorem box12134_9_gram176_left_eq : splitChild? row12134Orientation.signs box12134_9_gram175_left 0 0 9 10 (69358615698395) false = box12134_9_gram176_left := by decide +kernel

private def box12134_9_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram175_left 0 0 9 10 (69358615698395) true).map Grid.toRows)
private def box12134_9_gram176_right : Option (Grid 12) := box12134_9_gram176_rightRows.map Grid.ofRows
private theorem box12134_9_gram176_right_eq : splitChild? row12134Orientation.signs box12134_9_gram175_left 0 0 9 10 (69358615698395) true = box12134_9_gram176_right := by decide +kernel

private def box12134_9_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram176_left.bind (run row12134Orientation.signs 11 0x84b9b8a9b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_9_gram177_run0 : Option (Grid 12) := box12134_9_gram177_run0Rows.map Grid.ofRows
private theorem box12134_9_gram177_run0_eq : (box12134_9_gram176_left.bind (run row12134Orientation.signs 11 0x84b9b8a9b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_9_gram177_run0 := by decide +kernel

private theorem box12134_9_gram177_run : box12134_9_gram176_left.bind (run row12134Orientation.signs 11 0x84b9b8a9b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_9_gram177_run0 :=
  box12134_9_gram177_run0_eq

private def box12134_9_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram177_run0 0 0 3 9 (184461637789600) false).map Grid.toRows)
private def box12134_9_gram177_left : Option (Grid 12) := box12134_9_gram177_leftRows.map Grid.ofRows
private theorem box12134_9_gram177_left_eq : splitChild? row12134Orientation.signs box12134_9_gram177_run0 0 0 3 9 (184461637789600) false = box12134_9_gram177_left := by decide +kernel

private def box12134_9_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram177_run0 0 0 3 9 (184461637789600) true).map Grid.toRows)
private def box12134_9_gram177_right : Option (Grid 12) := box12134_9_gram177_rightRows.map Grid.ofRows
private theorem box12134_9_gram177_right_eq : splitChild? row12134Orientation.signs box12134_9_gram177_run0 0 0 3 9 (184461637789600) true = box12134_9_gram177_right := by decide +kernel

private def box12134_9_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram177_left.bind (run row12134Orientation.signs 10 0xa9b4b4a9a9b4b4a9a9b49031b4a9a9b481939183))).map Grid.toRows)
private def box12134_9_gram178_run0 : Option (Grid 12) := box12134_9_gram178_run0Rows.map Grid.ofRows
private theorem box12134_9_gram178_run0_eq : (box12134_9_gram177_left.bind (run row12134Orientation.signs 10 0xa9b4b4a9a9b4b4a9a9b49031b4a9a9b481939183)) = box12134_9_gram178_run0 := by decide +kernel

private theorem box12134_9_gram178_run : box12134_9_gram177_left.bind (run row12134Orientation.signs 10 0xa9b4b4a9a9b4b4a9a9b49031b4a9a9b481939183) = box12134_9_gram178_run0 :=
  box12134_9_gram178_run0_eq

private def box12134_9_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram178_run0 0 0 3 10 (-92379220116637) false).map Grid.toRows)
private def box12134_9_gram178_left : Option (Grid 12) := box12134_9_gram178_leftRows.map Grid.ofRows
private theorem box12134_9_gram178_left_eq : splitChild? row12134Orientation.signs box12134_9_gram178_run0 0 0 3 10 (-92379220116637) false = box12134_9_gram178_left := by decide +kernel

private def box12134_9_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram178_run0 0 0 3 10 (-92379220116637) true).map Grid.toRows)
private def box12134_9_gram178_right : Option (Grid 12) := box12134_9_gram178_rightRows.map Grid.ofRows
private theorem box12134_9_gram178_right_eq : splitChild? row12134Orientation.signs box12134_9_gram178_run0 0 0 3 10 (-92379220116637) true = box12134_9_gram178_right := by decide +kernel

private def box12134_9_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram178_left.bind (run row12134Orientation.signs 10 0xa09490a3a073a04390437081403143a987a3a893))).map Grid.toRows)
private def box12134_9_gram179_run0 : Option (Grid 12) := box12134_9_gram179_run0Rows.map Grid.ofRows
private theorem box12134_9_gram179_run0_eq : (box12134_9_gram178_left.bind (run row12134Orientation.signs 10 0xa09490a3a073a04390437081403143a987a3a893)) = box12134_9_gram179_run0 := by decide +kernel

private theorem box12134_9_gram179_run : box12134_9_gram178_left.bind (run row12134Orientation.signs 10 0xa09490a3a073a04390437081403143a987a3a893) = box12134_9_gram179_run0 :=
  box12134_9_gram179_run0_eq

def box12134_9_gram179 : Tree 12 := .close 10 0xa09490a3a073a04390437081403143a987a3a893
private theorem box12134_9_gram179_checked : box12134_9_gram179.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram178_left = true :=
  Tree.checkToFrom_close_eq box12134_9_gram179_run (by decide +kernel)

private def box12134_9_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram178_right.bind (run row12134Orientation.signs 16 0x30a7a09790a4a094709497a390a39783a073a04390437081403143a987a3a893))).map Grid.toRows)
private def box12134_9_gram180_run0 : Option (Grid 12) := box12134_9_gram180_run0Rows.map Grid.ofRows
private theorem box12134_9_gram180_run0_eq : (box12134_9_gram178_right.bind (run row12134Orientation.signs 16 0x30a7a09790a4a094709497a390a39783a073a04390437081403143a987a3a893)) = box12134_9_gram180_run0 := by decide +kernel

private theorem box12134_9_gram180_run : box12134_9_gram178_right.bind (run row12134Orientation.signs 16 0x30a7a09790a4a094709497a390a39783a073a04390437081403143a987a3a893) = box12134_9_gram180_run0 :=
  box12134_9_gram180_run0_eq

def box12134_9_gram180 : Tree 12 := .close 16 0x30a7a09790a4a094709497a390a39783a073a04390437081403143a987a3a893
private theorem box12134_9_gram180_checked : box12134_9_gram180.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram178_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram180_run (by decide +kernel)

def box12134_9_gram178 : Tree 12 := .split 10 0xa9b4b4a9a9b4b4a9a9b49031b4a9a9b481939183 3 10 (-92379220116637) box12134_9_gram179 box12134_9_gram180
private theorem box12134_9_gram178_checked : box12134_9_gram178.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram177_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram178_run box12134_9_gram178_left_eq box12134_9_gram178_right_eq box12134_9_gram179_checked box12134_9_gram180_checked

private def box12134_9_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram177_right.bind (run row12134Orientation.signs 32 0x91a7a197a1949174978397a187418490a9b490a4a19491749783408187418490b4a990a44081849090a490a3a093a0737081974187319031403143a94398a9b4819397839183))).map Grid.toRows)
private def box12134_9_gram181_run0 : Option (Grid 12) := box12134_9_gram181_run0Rows.map Grid.ofRows
private theorem box12134_9_gram181_run0_eq : (box12134_9_gram177_right.bind (run row12134Orientation.signs 32 0x91a7a197a1949174978397a187418490a9b490a4a19491749783408187418490b4a990a44081849090a490a3a093a0737081974187319031403143a94398a9b4819397839183)) = box12134_9_gram181_run0 := by decide +kernel

private def box12134_9_gram181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram181_run0.bind (run row12134Orientation.signs 3 0x91a7a197a194))).map Grid.toRows)
private def box12134_9_gram181_run32 : Option (Grid 12) := box12134_9_gram181_run32Rows.map Grid.ofRows
private theorem box12134_9_gram181_run32_eq : (box12134_9_gram181_run0.bind (run row12134Orientation.signs 3 0x91a7a197a194)) = box12134_9_gram181_run32 := by decide +kernel

private theorem box12134_9_gram181_run : box12134_9_gram177_right.bind (run row12134Orientation.signs 35 0x91a7a197a1949174978397a187418490a9b490a4a19491749783408187418490b4a990a44081849090a490a3a093a0737081974187319031403143a94398a9b4819397839183) = box12134_9_gram181_run32 :=
  run_from_eq row12134Orientation.signs 32 3 0x91a7a197a1949174978397a187418490a9b490a4a19491749783408187418490b4a990a44081849090a490a3a093a0737081974187319031403143a94398a9b4819397839183 box12134_9_gram181_run0_eq (box12134_9_gram181_run32_eq)

def box12134_9_gram181 : Tree 12 := .close 35 0x91a7a197a1949174978397a187418490a9b490a4a19491749783408187418490b4a990a44081849090a490a3a093a0737081974187319031403143a94398a9b4819397839183
private theorem box12134_9_gram181_checked : box12134_9_gram181.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram177_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram181_run (by decide +kernel)

def box12134_9_gram177 : Tree 12 := .split 11 0x84b9b8a9b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9 3 9 (184461637789600) box12134_9_gram178 box12134_9_gram181
private theorem box12134_9_gram177_checked : box12134_9_gram177.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram176_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram177_run box12134_9_gram177_left_eq box12134_9_gram177_right_eq box12134_9_gram178_checked box12134_9_gram181_checked

private def box12134_9_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram176_right.bind (run row12134Orientation.signs 2 0x84b9b4a9))).map Grid.toRows)
private def box12134_9_gram182_run0 : Option (Grid 12) := box12134_9_gram182_run0Rows.map Grid.ofRows
private theorem box12134_9_gram182_run0_eq : (box12134_9_gram176_right.bind (run row12134Orientation.signs 2 0x84b9b4a9)) = box12134_9_gram182_run0 := by decide +kernel

private theorem box12134_9_gram182_run : box12134_9_gram176_right.bind (run row12134Orientation.signs 2 0x84b9b4a9) = box12134_9_gram182_run0 :=
  box12134_9_gram182_run0_eq

private def box12134_9_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram182_run0 0 0 3 9 (184461637789600) false).map Grid.toRows)
private def box12134_9_gram182_left : Option (Grid 12) := box12134_9_gram182_leftRows.map Grid.ofRows
private theorem box12134_9_gram182_left_eq : splitChild? row12134Orientation.signs box12134_9_gram182_run0 0 0 3 9 (184461637789600) false = box12134_9_gram182_left := by decide +kernel

private def box12134_9_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram182_run0 0 0 3 9 (184461637789600) true).map Grid.toRows)
private def box12134_9_gram182_right : Option (Grid 12) := box12134_9_gram182_rightRows.map Grid.ofRows
private theorem box12134_9_gram182_right_eq : splitChild? row12134Orientation.signs box12134_9_gram182_run0 0 0 3 9 (184461637789600) true = box12134_9_gram182_right := by decide +kernel

private def box12134_9_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram182_left.bind (run row12134Orientation.signs 3 0x873181939183))).map Grid.toRows)
private def box12134_9_gram183_run0 : Option (Grid 12) := box12134_9_gram183_run0Rows.map Grid.ofRows
private theorem box12134_9_gram183_run0_eq : (box12134_9_gram182_left.bind (run row12134Orientation.signs 3 0x873181939183)) = box12134_9_gram183_run0 := by decide +kernel

private theorem box12134_9_gram183_run : box12134_9_gram182_left.bind (run row12134Orientation.signs 3 0x873181939183) = box12134_9_gram183_run0 :=
  box12134_9_gram183_run0_eq

private def box12134_9_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram183_run0 0 0 3 10 (-92379220116637) false).map Grid.toRows)
private def box12134_9_gram183_left : Option (Grid 12) := box12134_9_gram183_leftRows.map Grid.ofRows
private theorem box12134_9_gram183_left_eq : splitChild? row12134Orientation.signs box12134_9_gram183_run0 0 0 3 10 (-92379220116637) false = box12134_9_gram183_left := by decide +kernel

private def box12134_9_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram183_run0 0 0 3 10 (-92379220116637) true).map Grid.toRows)
private def box12134_9_gram183_right : Option (Grid 12) := box12134_9_gram183_rightRows.map Grid.ofRows
private theorem box12134_9_gram183_right_eq : splitChild? row12134Orientation.signs box12134_9_gram183_run0 0 0 3 10 (-92379220116637) true = box12134_9_gram183_right := by decide +kernel

private def box12134_9_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram183_left.bind (run row12134Orientation.signs 12 0x90a490a3a073a0437081403143988173847143a787a3a893))).map Grid.toRows)
private def box12134_9_gram184_run0 : Option (Grid 12) := box12134_9_gram184_run0Rows.map Grid.ofRows
private theorem box12134_9_gram184_run0_eq : (box12134_9_gram183_left.bind (run row12134Orientation.signs 12 0x90a490a3a073a0437081403143988173847143a787a3a893)) = box12134_9_gram184_run0 := by decide +kernel

private theorem box12134_9_gram184_run : box12134_9_gram183_left.bind (run row12134Orientation.signs 12 0x90a490a3a073a0437081403143988173847143a787a3a893) = box12134_9_gram184_run0 :=
  box12134_9_gram184_run0_eq

def box12134_9_gram184 : Tree 12 := .close 12 0x90a490a3a073a0437081403143988173847143a787a3a893
private theorem box12134_9_gram184_checked : box12134_9_gram184.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram183_left = true :=
  Tree.checkToFrom_close_eq box12134_9_gram184_run (by decide +kernel)

private theorem box12134_9_gram185_run : box12134_9_gram183_right.bind (run row12134Orientation.signs 0 0x0) = box12134_9_gram183_right :=
  run_from_zero row12134Orientation.signs 0 box12134_9_gram183_right

private def box12134_9_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram183_right 0 0 9 10 (92379220116636) false).map Grid.toRows)
private def box12134_9_gram185_left : Option (Grid 12) := box12134_9_gram185_leftRows.map Grid.ofRows
private theorem box12134_9_gram185_left_eq : splitChild? row12134Orientation.signs box12134_9_gram183_right 0 0 9 10 (92379220116636) false = box12134_9_gram185_left := by decide +kernel

private def box12134_9_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram183_right 0 0 9 10 (92379220116636) true).map Grid.toRows)
private def box12134_9_gram185_right : Option (Grid 12) := box12134_9_gram185_rightRows.map Grid.ofRows
private theorem box12134_9_gram185_right_eq : splitChild? row12134Orientation.signs box12134_9_gram183_right 0 0 9 10 (92379220116636) true = box12134_9_gram185_right := by decide +kernel

private def box12134_9_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram185_left.bind (run row12134Orientation.signs 2 0x87a3a893))).map Grid.toRows)
private def box12134_9_gram186_run0 : Option (Grid 12) := box12134_9_gram186_run0Rows.map Grid.ofRows
private theorem box12134_9_gram186_run0_eq : (box12134_9_gram185_left.bind (run row12134Orientation.signs 2 0x87a3a893)) = box12134_9_gram186_run0 := by decide +kernel

private theorem box12134_9_gram186_run : box12134_9_gram185_left.bind (run row12134Orientation.signs 2 0x87a3a893) = box12134_9_gram186_run0 :=
  box12134_9_gram186_run0_eq

private def box12134_9_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram186_run0 0 0 3 9 (172951335580479) false).map Grid.toRows)
private def box12134_9_gram186_left : Option (Grid 12) := box12134_9_gram186_leftRows.map Grid.ofRows
private theorem box12134_9_gram186_left_eq : splitChild? row12134Orientation.signs box12134_9_gram186_run0 0 0 3 9 (172951335580479) false = box12134_9_gram186_left := by decide +kernel

private def box12134_9_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram186_run0 0 0 3 9 (172951335580479) true).map Grid.toRows)
private def box12134_9_gram186_right : Option (Grid 12) := box12134_9_gram186_rightRows.map Grid.ofRows
private theorem box12134_9_gram186_right_eq : splitChild? row12134Orientation.signs box12134_9_gram186_run0 0 0 3 9 (172951335580479) true = box12134_9_gram186_right := by decide +kernel

private def box12134_9_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram186_left.bind (run row12134Orientation.signs 10 0xa093a073709190419031403143a9917497a39783))).map Grid.toRows)
private def box12134_9_gram187_run0 : Option (Grid 12) := box12134_9_gram187_run0Rows.map Grid.ofRows
private theorem box12134_9_gram187_run0_eq : (box12134_9_gram186_left.bind (run row12134Orientation.signs 10 0xa093a073709190419031403143a9917497a39783)) = box12134_9_gram187_run0 := by decide +kernel

private theorem box12134_9_gram187_run : box12134_9_gram186_left.bind (run row12134Orientation.signs 10 0xa093a073709190419031403143a9917497a39783) = box12134_9_gram187_run0 :=
  box12134_9_gram187_run0_eq

def box12134_9_gram187 : Tree 12 := .close 10 0xa093a073709190419031403143a9917497a39783
private theorem box12134_9_gram187_checked : box12134_9_gram187.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram186_left = true :=
  Tree.checkToFrom_close_eq box12134_9_gram187_run (by decide +kernel)

private def box12134_9_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram186_right.bind (run row12134Orientation.signs 15 0xa910a197a194917497a390a3a0939783a073708187a3a893819391839031))).map Grid.toRows)
private def box12134_9_gram188_run0 : Option (Grid 12) := box12134_9_gram188_run0Rows.map Grid.ofRows
private theorem box12134_9_gram188_run0_eq : (box12134_9_gram186_right.bind (run row12134Orientation.signs 15 0xa910a197a194917497a390a3a0939783a073708187a3a893819391839031)) = box12134_9_gram188_run0 := by decide +kernel

private theorem box12134_9_gram188_run : box12134_9_gram186_right.bind (run row12134Orientation.signs 15 0xa910a197a194917497a390a3a0939783a073708187a3a893819391839031) = box12134_9_gram188_run0 :=
  box12134_9_gram188_run0_eq

def box12134_9_gram188 : Tree 12 := .close 15 0xa910a197a194917497a390a3a0939783a073708187a3a893819391839031
private theorem box12134_9_gram188_checked : box12134_9_gram188.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram186_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram188_run (by decide +kernel)

def box12134_9_gram186 : Tree 12 := .split 2 0x87a3a893 3 9 (172951335580479) box12134_9_gram187 box12134_9_gram188
private theorem box12134_9_gram186_checked : box12134_9_gram186.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram185_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram186_run box12134_9_gram186_left_eq box12134_9_gram186_right_eq box12134_9_gram187_checked box12134_9_gram188_checked

private def box12134_9_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram185_right.bind (run row12134Orientation.signs 19 0x431040a9439890a490a38493a07370818471a041403143a94398a19491838173847187a3a893))).map Grid.toRows)
private def box12134_9_gram189_run0 : Option (Grid 12) := box12134_9_gram189_run0Rows.map Grid.ofRows
private theorem box12134_9_gram189_run0_eq : (box12134_9_gram185_right.bind (run row12134Orientation.signs 19 0x431040a9439890a490a38493a07370818471a041403143a94398a19491838173847187a3a893)) = box12134_9_gram189_run0 := by decide +kernel

private theorem box12134_9_gram189_run : box12134_9_gram185_right.bind (run row12134Orientation.signs 19 0x431040a9439890a490a38493a07370818471a041403143a94398a19491838173847187a3a893) = box12134_9_gram189_run0 :=
  box12134_9_gram189_run0_eq

def box12134_9_gram189 : Tree 12 := .close 19 0x431040a9439890a490a38493a07370818471a041403143a94398a19491838173847187a3a893
private theorem box12134_9_gram189_checked : box12134_9_gram189.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram185_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram189_run (by decide +kernel)

def box12134_9_gram185 : Tree 12 := .split 0 0x0 9 10 (92379220116636) box12134_9_gram186 box12134_9_gram189
private theorem box12134_9_gram185_checked : box12134_9_gram185.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram183_right = true :=
  Tree.checkToFrom_split_eq box12134_9_gram185_run box12134_9_gram185_left_eq box12134_9_gram185_right_eq box12134_9_gram186_checked box12134_9_gram189_checked

def box12134_9_gram183 : Tree 12 := .split 3 0x873181939183 3 10 (-92379220116637) box12134_9_gram184 box12134_9_gram185
private theorem box12134_9_gram183_checked : box12134_9_gram183.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram182_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram183_run box12134_9_gram183_left_eq box12134_9_gram183_right_eq box12134_9_gram184_checked box12134_9_gram185_checked

private def box12134_9_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram182_right.bind (run row12134Orientation.signs 12 0x40314310a093708197418731903140314398819397839183))).map Grid.toRows)
private def box12134_9_gram190_run0 : Option (Grid 12) := box12134_9_gram190_run0Rows.map Grid.ofRows
private theorem box12134_9_gram190_run0_eq : (box12134_9_gram182_right.bind (run row12134Orientation.signs 12 0x40314310a093708197418731903140314398819397839183)) = box12134_9_gram190_run0 := by decide +kernel

private theorem box12134_9_gram190_run : box12134_9_gram182_right.bind (run row12134Orientation.signs 12 0x40314310a093708197418731903140314398819397839183) = box12134_9_gram190_run0 :=
  box12134_9_gram190_run0_eq

private def box12134_9_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram190_run0 0 0 3 10 (-92379220116637) false).map Grid.toRows)
private def box12134_9_gram190_left : Option (Grid 12) := box12134_9_gram190_leftRows.map Grid.ofRows
private theorem box12134_9_gram190_left_eq : splitChild? row12134Orientation.signs box12134_9_gram190_run0 0 0 3 10 (-92379220116637) false = box12134_9_gram190_left := by decide +kernel

private def box12134_9_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram190_run0 0 0 3 10 (-92379220116637) true).map Grid.toRows)
private def box12134_9_gram190_right : Option (Grid 12) := box12134_9_gram190_rightRows.map Grid.ofRows
private theorem box12134_9_gram190_right_eq : splitChild? row12134Orientation.signs box12134_9_gram190_run0 0 0 3 10 (-92379220116637) true = box12134_9_gram190_right := by decide +kernel

private def box12134_9_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram190_left.bind (run row12134Orientation.signs 13 0xa09490a3a093a07370814081849090a487a390a3a07340314310))).map Grid.toRows)
private def box12134_9_gram191_run0 : Option (Grid 12) := box12134_9_gram191_run0Rows.map Grid.ofRows
private theorem box12134_9_gram191_run0_eq : (box12134_9_gram190_left.bind (run row12134Orientation.signs 13 0xa09490a3a093a07370814081849090a487a390a3a07340314310)) = box12134_9_gram191_run0 := by decide +kernel

private theorem box12134_9_gram191_run : box12134_9_gram190_left.bind (run row12134Orientation.signs 13 0xa09490a3a093a07370814081849090a487a390a3a07340314310) = box12134_9_gram191_run0 :=
  box12134_9_gram191_run0_eq

def box12134_9_gram191 : Tree 12 := .close 13 0xa09490a3a093a07370814081849090a487a390a3a07340314310
private theorem box12134_9_gram191_checked : box12134_9_gram191.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram190_left = true :=
  Tree.checkToFrom_close_eq box12134_9_gram191_run (by decide +kernel)

private def box12134_9_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram190_right.bind (run row12134Orientation.signs 24 0xa09490a3a0737081408187418490819090a4917490a39783a073708140818741849090a487a390a3a893a07340314310))).map Grid.toRows)
private def box12134_9_gram192_run0 : Option (Grid 12) := box12134_9_gram192_run0Rows.map Grid.ofRows
private theorem box12134_9_gram192_run0_eq : (box12134_9_gram190_right.bind (run row12134Orientation.signs 24 0xa09490a3a0737081408187418490819090a4917490a39783a073708140818741849090a487a390a3a893a07340314310)) = box12134_9_gram192_run0 := by decide +kernel

private theorem box12134_9_gram192_run : box12134_9_gram190_right.bind (run row12134Orientation.signs 24 0xa09490a3a0737081408187418490819090a4917490a39783a073708140818741849090a487a390a3a893a07340314310) = box12134_9_gram192_run0 :=
  box12134_9_gram192_run0_eq

def box12134_9_gram192 : Tree 12 := .close 24 0xa09490a3a0737081408187418490819090a4917490a39783a073708140818741849090a487a390a3a893a07340314310
private theorem box12134_9_gram192_checked : box12134_9_gram192.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram190_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram192_run (by decide +kernel)

def box12134_9_gram190 : Tree 12 := .split 12 0x40314310a093708197418731903140314398819397839183 3 10 (-92379220116637) box12134_9_gram191 box12134_9_gram192
private theorem box12134_9_gram190_checked : box12134_9_gram190.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram182_right = true :=
  Tree.checkToFrom_split_eq box12134_9_gram190_run box12134_9_gram190_left_eq box12134_9_gram190_right_eq box12134_9_gram191_checked box12134_9_gram192_checked

def box12134_9_gram182 : Tree 12 := .split 2 0x84b9b4a9 3 9 (184461637789600) box12134_9_gram183 box12134_9_gram190
private theorem box12134_9_gram182_checked : box12134_9_gram182.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram176_right = true :=
  Tree.checkToFrom_split_eq box12134_9_gram182_run box12134_9_gram182_left_eq box12134_9_gram182_right_eq box12134_9_gram183_checked box12134_9_gram190_checked

def box12134_9_gram176 : Tree 12 := .split 0 0x0 9 10 (69358615698395) box12134_9_gram177 box12134_9_gram182
private theorem box12134_9_gram176_checked : box12134_9_gram176.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram175_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram176_run box12134_9_gram176_left_eq box12134_9_gram176_right_eq box12134_9_gram177_checked box12134_9_gram182_checked

private theorem box12134_9_gram193_run : box12134_9_gram175_right.bind (run row12134Orientation.signs 0 0x0) = box12134_9_gram175_right :=
  run_from_zero row12134Orientation.signs 0 box12134_9_gram175_right

private def box12134_9_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram175_right 0 0 9 10 (69358615698395) false).map Grid.toRows)
private def box12134_9_gram193_left : Option (Grid 12) := box12134_9_gram193_leftRows.map Grid.ofRows
private theorem box12134_9_gram193_left_eq : splitChild? row12134Orientation.signs box12134_9_gram175_right 0 0 9 10 (69358615698395) false = box12134_9_gram193_left := by decide +kernel

private def box12134_9_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram175_right 0 0 9 10 (69358615698395) true).map Grid.toRows)
private def box12134_9_gram193_right : Option (Grid 12) := box12134_9_gram193_rightRows.map Grid.ofRows
private theorem box12134_9_gram193_right_eq : splitChild? row12134Orientation.signs box12134_9_gram175_right 0 0 9 10 (69358615698395) true = box12134_9_gram193_right := by decide +kernel

private def box12134_9_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram193_left.bind (run row12134Orientation.signs 6 0xb4a9a9b4b4a9a9b4b4a997a4))).map Grid.toRows)
private def box12134_9_gram194_run0 : Option (Grid 12) := box12134_9_gram194_run0Rows.map Grid.ofRows
private theorem box12134_9_gram194_run0_eq : (box12134_9_gram193_left.bind (run row12134Orientation.signs 6 0xb4a9a9b4b4a9a9b4b4a997a4)) = box12134_9_gram194_run0 := by decide +kernel

private theorem box12134_9_gram194_run : box12134_9_gram193_left.bind (run row12134Orientation.signs 6 0xb4a9a9b4b4a9a9b4b4a997a4) = box12134_9_gram194_run0 :=
  box12134_9_gram194_run0_eq

private def box12134_9_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram194_run0 0 0 3 9 (184461637789600) false).map Grid.toRows)
private def box12134_9_gram194_left : Option (Grid 12) := box12134_9_gram194_leftRows.map Grid.ofRows
private theorem box12134_9_gram194_left_eq : splitChild? row12134Orientation.signs box12134_9_gram194_run0 0 0 3 9 (184461637789600) false = box12134_9_gram194_left := by decide +kernel

private def box12134_9_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram194_run0 0 0 3 9 (184461637789600) true).map Grid.toRows)
private def box12134_9_gram194_right : Option (Grid 12) := box12134_9_gram194_rightRows.map Grid.ofRows
private theorem box12134_9_gram194_right_eq : splitChild? row12134Orientation.signs box12134_9_gram194_run0 0 0 3 9 (184461637789600) true = box12134_9_gram194_right := by decide +kernel

private def box12134_9_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram194_left.bind (run row12134Orientation.signs 7 0x304143a943919174978387a3a893))).map Grid.toRows)
private def box12134_9_gram195_run0 : Option (Grid 12) := box12134_9_gram195_run0Rows.map Grid.ofRows
private theorem box12134_9_gram195_run0_eq : (box12134_9_gram194_left.bind (run row12134Orientation.signs 7 0x304143a943919174978387a3a893)) = box12134_9_gram195_run0 := by decide +kernel

private theorem box12134_9_gram195_run : box12134_9_gram194_left.bind (run row12134Orientation.signs 7 0x304143a943919174978387a3a893) = box12134_9_gram195_run0 :=
  box12134_9_gram195_run0_eq

def box12134_9_gram195 : Tree 12 := .close 7 0x304143a943919174978387a3a893
private theorem box12134_9_gram195_checked : box12134_9_gram195.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram194_left = true :=
  Tree.checkToFrom_close_eq box12134_9_gram195_run (by decide +kernel)

private def box12134_9_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram194_right.bind (run row12134Orientation.signs 20 0x91a7a197a194917497838791a9b497a1b4a9a9b4a194917497839741b4a9a9b487a3a89381939183))).map Grid.toRows)
private def box12134_9_gram196_run0 : Option (Grid 12) := box12134_9_gram196_run0Rows.map Grid.ofRows
private theorem box12134_9_gram196_run0_eq : (box12134_9_gram194_right.bind (run row12134Orientation.signs 20 0x91a7a197a194917497838791a9b497a1b4a9a9b4a194917497839741b4a9a9b487a3a89381939183)) = box12134_9_gram196_run0 := by decide +kernel

private theorem box12134_9_gram196_run : box12134_9_gram194_right.bind (run row12134Orientation.signs 20 0x91a7a197a194917497838791a9b497a1b4a9a9b4a194917497839741b4a9a9b487a3a89381939183) = box12134_9_gram196_run0 :=
  box12134_9_gram196_run0_eq

def box12134_9_gram196 : Tree 12 := .close 20 0x91a7a197a194917497838791a9b497a1b4a9a9b4a194917497839741b4a9a9b487a3a89381939183
private theorem box12134_9_gram196_checked : box12134_9_gram196.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram194_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram196_run (by decide +kernel)

def box12134_9_gram194 : Tree 12 := .split 6 0xb4a9a9b4b4a9a9b4b4a997a4 3 9 (184461637789600) box12134_9_gram195 box12134_9_gram196
private theorem box12134_9_gram194_checked : box12134_9_gram194.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram193_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram194_run box12134_9_gram194_left_eq box12134_9_gram194_right_eq box12134_9_gram195_checked box12134_9_gram196_checked

private def box12134_9_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram193_right.bind (run row12134Orientation.signs 2 0x84b9b4a9))).map Grid.toRows)
private def box12134_9_gram197_run0 : Option (Grid 12) := box12134_9_gram197_run0Rows.map Grid.ofRows
private theorem box12134_9_gram197_run0_eq : (box12134_9_gram193_right.bind (run row12134Orientation.signs 2 0x84b9b4a9)) = box12134_9_gram197_run0 := by decide +kernel

private theorem box12134_9_gram197_run : box12134_9_gram193_right.bind (run row12134Orientation.signs 2 0x84b9b4a9) = box12134_9_gram197_run0 :=
  box12134_9_gram197_run0_eq

private def box12134_9_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram197_run0 0 0 3 9 (184461637789600) false).map Grid.toRows)
private def box12134_9_gram197_left : Option (Grid 12) := box12134_9_gram197_leftRows.map Grid.ofRows
private theorem box12134_9_gram197_left_eq : splitChild? row12134Orientation.signs box12134_9_gram197_run0 0 0 3 9 (184461637789600) false = box12134_9_gram197_left := by decide +kernel

private def box12134_9_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram197_run0 0 0 3 9 (184461637789600) true).map Grid.toRows)
private def box12134_9_gram197_right : Option (Grid 12) := box12134_9_gram197_rightRows.map Grid.ofRows
private theorem box12134_9_gram197_right_eq : splitChild? row12134Orientation.signs box12134_9_gram197_run0 0 0 3 9 (184461637789600) true = box12134_9_gram197_right := by decide +kernel

private def box12134_9_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram197_left.bind (run row12134Orientation.signs 1 0x9183))).map Grid.toRows)
private def box12134_9_gram198_run0 : Option (Grid 12) := box12134_9_gram198_run0Rows.map Grid.ofRows
private theorem box12134_9_gram198_run0_eq : (box12134_9_gram197_left.bind (run row12134Orientation.signs 1 0x9183)) = box12134_9_gram198_run0 := by decide +kernel

private theorem box12134_9_gram198_run : box12134_9_gram197_left.bind (run row12134Orientation.signs 1 0x9183) = box12134_9_gram198_run0 :=
  box12134_9_gram198_run0_eq

private def box12134_9_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram198_run0 0 0 3 10 (-46338011280155) false).map Grid.toRows)
private def box12134_9_gram198_left : Option (Grid 12) := box12134_9_gram198_leftRows.map Grid.ofRows
private theorem box12134_9_gram198_left_eq : splitChild? row12134Orientation.signs box12134_9_gram198_run0 0 0 3 10 (-46338011280155) false = box12134_9_gram198_left := by decide +kernel

private def box12134_9_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram198_run0 0 0 3 10 (-46338011280155) true).map Grid.toRows)
private def box12134_9_gram198_right : Option (Grid 12) := box12134_9_gram198_rightRows.map Grid.ofRows
private theorem box12134_9_gram198_right_eq : splitChild? row12134Orientation.signs box12134_9_gram198_run0 0 0 3 10 (-46338011280155) true = box12134_9_gram198_right := by decide +kernel

private theorem box12134_9_gram199_run : box12134_9_gram198_left.bind (run row12134Orientation.signs 0 0x0) = box12134_9_gram198_left :=
  run_from_zero row12134Orientation.signs 0 box12134_9_gram198_left

private def box12134_9_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram198_left 0 0 9 10 (92379220116636) false).map Grid.toRows)
private def box12134_9_gram199_left : Option (Grid 12) := box12134_9_gram199_leftRows.map Grid.ofRows
private theorem box12134_9_gram199_left_eq : splitChild? row12134Orientation.signs box12134_9_gram198_left 0 0 9 10 (92379220116636) false = box12134_9_gram199_left := by decide +kernel

private def box12134_9_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram198_left 0 0 9 10 (92379220116636) true).map Grid.toRows)
private def box12134_9_gram199_right : Option (Grid 12) := box12134_9_gram199_rightRows.map Grid.ofRows
private theorem box12134_9_gram199_right_eq : splitChild? row12134Orientation.signs box12134_9_gram198_left 0 0 9 10 (92379220116636) true = box12134_9_gram199_right := by decide +kernel

private def box12134_9_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram199_left.bind (run row12134Orientation.signs 3 0x403187a3a893))).map Grid.toRows)
private def box12134_9_gram200_run0 : Option (Grid 12) := box12134_9_gram200_run0Rows.map Grid.ofRows
private theorem box12134_9_gram200_run0_eq : (box12134_9_gram199_left.bind (run row12134Orientation.signs 3 0x403187a3a893)) = box12134_9_gram200_run0 := by decide +kernel

private theorem box12134_9_gram200_run : box12134_9_gram199_left.bind (run row12134Orientation.signs 3 0x403187a3a893) = box12134_9_gram200_run0 :=
  box12134_9_gram200_run0_eq

private def box12134_9_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram200_run0 0 0 3 9 (172951335580479) false).map Grid.toRows)
private def box12134_9_gram200_left : Option (Grid 12) := box12134_9_gram200_leftRows.map Grid.ofRows
private theorem box12134_9_gram200_left_eq : splitChild? row12134Orientation.signs box12134_9_gram200_run0 0 0 3 9 (172951335580479) false = box12134_9_gram200_left := by decide +kernel

private def box12134_9_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram200_run0 0 0 3 9 (172951335580479) true).map Grid.toRows)
private def box12134_9_gram200_right : Option (Grid 12) := box12134_9_gram200_rightRows.map Grid.ofRows
private theorem box12134_9_gram200_right_eq : splitChild? row12134Orientation.signs box12134_9_gram200_run0 0 0 3 9 (172951335580479) true = box12134_9_gram200_right := by decide +kernel

private def box12134_9_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram200_left.bind (run row12134Orientation.signs 20 0x3041439090a4a073304170314031431043a97193439170914081903184a9917497a3a89381939783))).map Grid.toRows)
private def box12134_9_gram201_run0 : Option (Grid 12) := box12134_9_gram201_run0Rows.map Grid.ofRows
private theorem box12134_9_gram201_run0_eq : (box12134_9_gram200_left.bind (run row12134Orientation.signs 20 0x3041439090a4a073304170314031431043a97193439170914081903184a9917497a3a89381939783)) = box12134_9_gram201_run0 := by decide +kernel

private theorem box12134_9_gram201_run : box12134_9_gram200_left.bind (run row12134Orientation.signs 20 0x3041439090a4a073304170314031431043a97193439170914081903184a9917497a3a89381939783) = box12134_9_gram201_run0 :=
  box12134_9_gram201_run0_eq

def box12134_9_gram201 : Tree 12 := .close 20 0x3041439090a4a073304170314031431043a97193439170914081903184a9917497a3a89381939783
private theorem box12134_9_gram201_checked : box12134_9_gram201.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram200_left = true :=
  Tree.checkToFrom_close_eq box12134_9_gram201_run (by decide +kernel)

private def box12134_9_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram200_right.bind (run row12134Orientation.signs 15 0xa91091a7a197a19490a3a0939173a073709197319031917497a397839183))).map Grid.toRows)
private def box12134_9_gram202_run0 : Option (Grid 12) := box12134_9_gram202_run0Rows.map Grid.ofRows
private theorem box12134_9_gram202_run0_eq : (box12134_9_gram200_right.bind (run row12134Orientation.signs 15 0xa91091a7a197a19490a3a0939173a073709197319031917497a397839183)) = box12134_9_gram202_run0 := by decide +kernel

private theorem box12134_9_gram202_run : box12134_9_gram200_right.bind (run row12134Orientation.signs 15 0xa91091a7a197a19490a3a0939173a073709197319031917497a397839183) = box12134_9_gram202_run0 :=
  box12134_9_gram202_run0_eq

def box12134_9_gram202 : Tree 12 := .close 15 0xa91091a7a197a19490a3a0939173a073709197319031917497a397839183
private theorem box12134_9_gram202_checked : box12134_9_gram202.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram200_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram202_run (by decide +kernel)

def box12134_9_gram200 : Tree 12 := .split 3 0x403187a3a893 3 9 (172951335580479) box12134_9_gram201 box12134_9_gram202
private theorem box12134_9_gram200_checked : box12134_9_gram200.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram199_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram200_run box12134_9_gram200_left_eq box12134_9_gram200_right_eq box12134_9_gram201_checked box12134_9_gram202_checked

private theorem box12134_9_gram203_run : box12134_9_gram199_right.bind (run row12134Orientation.signs 0 0x0) = box12134_9_gram199_right :=
  run_from_zero row12134Orientation.signs 0 box12134_9_gram199_right

private def box12134_9_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram199_right 0 0 3 9 (172951335580479) false).map Grid.toRows)
private def box12134_9_gram203_left : Option (Grid 12) := box12134_9_gram203_leftRows.map Grid.ofRows
private theorem box12134_9_gram203_left_eq : splitChild? row12134Orientation.signs box12134_9_gram199_right 0 0 3 9 (172951335580479) false = box12134_9_gram203_left := by decide +kernel

private def box12134_9_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram199_right 0 0 3 9 (172951335580479) true).map Grid.toRows)
private def box12134_9_gram203_right : Option (Grid 12) := box12134_9_gram203_rightRows.map Grid.ofRows
private theorem box12134_9_gram203_right_eq : splitChild? row12134Orientation.signs box12134_9_gram199_right 0 0 3 9 (172951335580479) true = box12134_9_gram203_right := by decide +kernel

private def box12134_9_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram203_left.bind (run row12134Orientation.signs 2 0x304143a9))).map Grid.toRows)
private def box12134_9_gram204_run0 : Option (Grid 12) := box12134_9_gram204_run0Rows.map Grid.ofRows
private theorem box12134_9_gram204_run0_eq : (box12134_9_gram203_left.bind (run row12134Orientation.signs 2 0x304143a9)) = box12134_9_gram204_run0 := by decide +kernel

private theorem box12134_9_gram204_run : box12134_9_gram203_left.bind (run row12134Orientation.signs 2 0x304143a9) = box12134_9_gram204_run0 :=
  box12134_9_gram204_run0_eq

def box12134_9_gram204 : Tree 12 := .close 2 0x304143a9
private theorem box12134_9_gram204_checked : box12134_9_gram204.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram203_left = true :=
  Tree.checkToFrom_close_eq box12134_9_gram204_run (by decide +kernel)

private def box12134_9_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram203_right.bind (run row12134Orientation.signs 13 0x91a7917497a3978387919731a1949174978387a3a89381939183))).map Grid.toRows)
private def box12134_9_gram205_run0 : Option (Grid 12) := box12134_9_gram205_run0Rows.map Grid.ofRows
private theorem box12134_9_gram205_run0_eq : (box12134_9_gram203_right.bind (run row12134Orientation.signs 13 0x91a7917497a3978387919731a1949174978387a3a89381939183)) = box12134_9_gram205_run0 := by decide +kernel

private theorem box12134_9_gram205_run : box12134_9_gram203_right.bind (run row12134Orientation.signs 13 0x91a7917497a3978387919731a1949174978387a3a89381939183) = box12134_9_gram205_run0 :=
  box12134_9_gram205_run0_eq

def box12134_9_gram205 : Tree 12 := .close 13 0x91a7917497a3978387919731a1949174978387a3a89381939183
private theorem box12134_9_gram205_checked : box12134_9_gram205.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram203_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram205_run (by decide +kernel)

def box12134_9_gram203 : Tree 12 := .split 0 0x0 3 9 (172951335580479) box12134_9_gram204 box12134_9_gram205
private theorem box12134_9_gram203_checked : box12134_9_gram203.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram199_right = true :=
  Tree.checkToFrom_split_eq box12134_9_gram203_run box12134_9_gram203_left_eq box12134_9_gram203_right_eq box12134_9_gram204_checked box12134_9_gram205_checked

def box12134_9_gram199 : Tree 12 := .split 0 0x0 9 10 (92379220116636) box12134_9_gram200 box12134_9_gram203
private theorem box12134_9_gram199_checked : box12134_9_gram199.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram198_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram199_run box12134_9_gram199_left_eq box12134_9_gram199_right_eq box12134_9_gram200_checked box12134_9_gram203_checked

private def box12134_9_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram198_right.bind (run row12134Orientation.signs 12 0xa394a943431040314310403143a943919174978387a3a893))).map Grid.toRows)
private def box12134_9_gram206_run0 : Option (Grid 12) := box12134_9_gram206_run0Rows.map Grid.ofRows
private theorem box12134_9_gram206_run0_eq : (box12134_9_gram198_right.bind (run row12134Orientation.signs 12 0xa394a943431040314310403143a943919174978387a3a893)) = box12134_9_gram206_run0 := by decide +kernel

private theorem box12134_9_gram206_run : box12134_9_gram198_right.bind (run row12134Orientation.signs 12 0xa394a943431040314310403143a943919174978387a3a893) = box12134_9_gram206_run0 :=
  box12134_9_gram206_run0_eq

def box12134_9_gram206 : Tree 12 := .close 12 0xa394a943431040314310403143a943919174978387a3a893
private theorem box12134_9_gram206_checked : box12134_9_gram206.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram198_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram206_run (by decide +kernel)

def box12134_9_gram198 : Tree 12 := .split 1 0x9183 3 10 (-46338011280155) box12134_9_gram199 box12134_9_gram206
private theorem box12134_9_gram198_checked : box12134_9_gram198.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram197_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram198_run box12134_9_gram198_left_eq box12134_9_gram198_right_eq box12134_9_gram199_checked box12134_9_gram206_checked

private def box12134_9_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram197_right.bind (run row12134Orientation.signs 6 0x97414398a194819397839183))).map Grid.toRows)
private def box12134_9_gram207_run0 : Option (Grid 12) := box12134_9_gram207_run0Rows.map Grid.ofRows
private theorem box12134_9_gram207_run0_eq : (box12134_9_gram197_right.bind (run row12134Orientation.signs 6 0x97414398a194819397839183)) = box12134_9_gram207_run0 := by decide +kernel

private theorem box12134_9_gram207_run : box12134_9_gram197_right.bind (run row12134Orientation.signs 6 0x97414398a194819397839183) = box12134_9_gram207_run0 :=
  box12134_9_gram207_run0_eq

private def box12134_9_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram207_run0 0 0 3 10 (-46338011280155) false).map Grid.toRows)
private def box12134_9_gram207_left : Option (Grid 12) := box12134_9_gram207_leftRows.map Grid.ofRows
private theorem box12134_9_gram207_left_eq : splitChild? row12134Orientation.signs box12134_9_gram207_run0 0 0 3 10 (-46338011280155) false = box12134_9_gram207_left := by decide +kernel

private def box12134_9_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram207_run0 0 0 3 10 (-46338011280155) true).map Grid.toRows)
private def box12134_9_gram207_right : Option (Grid 12) := box12134_9_gram207_rightRows.map Grid.ofRows
private theorem box12134_9_gram207_right_eq : splitChild? row12134Orientation.signs box12134_9_gram207_run0 0 0 3 10 (-46338011280155) true = box12134_9_gram207_right := by decide +kernel

private def box12134_9_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram207_left.bind (run row12134Orientation.signs 9 0x90a4a0414031431040314310a07370814031))).map Grid.toRows)
private def box12134_9_gram208_run0 : Option (Grid 12) := box12134_9_gram208_run0Rows.map Grid.ofRows
private theorem box12134_9_gram208_run0_eq : (box12134_9_gram207_left.bind (run row12134Orientation.signs 9 0x90a4a0414031431040314310a07370814031)) = box12134_9_gram208_run0 := by decide +kernel

private theorem box12134_9_gram208_run : box12134_9_gram207_left.bind (run row12134Orientation.signs 9 0x90a4a0414031431040314310a07370814031) = box12134_9_gram208_run0 :=
  box12134_9_gram208_run0_eq

private def box12134_9_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram208_run0 0 0 9 10 (92379220116636) false).map Grid.toRows)
private def box12134_9_gram208_left : Option (Grid 12) := box12134_9_gram208_leftRows.map Grid.ofRows
private theorem box12134_9_gram208_left_eq : splitChild? row12134Orientation.signs box12134_9_gram208_run0 0 0 9 10 (92379220116636) false = box12134_9_gram208_left := by decide +kernel

private def box12134_9_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_9_gram208_run0 0 0 9 10 (92379220116636) true).map Grid.toRows)
private def box12134_9_gram208_right : Option (Grid 12) := box12134_9_gram208_rightRows.map Grid.ofRows
private theorem box12134_9_gram208_right_eq : splitChild? row12134Orientation.signs box12134_9_gram208_run0 0 0 9 10 (92379220116636) true = box12134_9_gram208_right := by decide +kernel

private def box12134_9_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram208_left.bind (run row12134Orientation.signs 29 0x7430431070a940a990a4a09490a3a0939783a073708140818741849090a481934081849090a4917497834081849084b9b8a9b4a987a390a3a893))).map Grid.toRows)
private def box12134_9_gram209_run0 : Option (Grid 12) := box12134_9_gram209_run0Rows.map Grid.ofRows
private theorem box12134_9_gram209_run0_eq : (box12134_9_gram208_left.bind (run row12134Orientation.signs 29 0x7430431070a940a990a4a09490a3a0939783a073708140818741849090a481934081849090a4917497834081849084b9b8a9b4a987a390a3a893)) = box12134_9_gram209_run0 := by decide +kernel

private theorem box12134_9_gram209_run : box12134_9_gram208_left.bind (run row12134Orientation.signs 29 0x7430431070a940a990a4a09490a3a0939783a073708140818741849090a481934081849090a4917497834081849084b9b8a9b4a987a390a3a893) = box12134_9_gram209_run0 :=
  box12134_9_gram209_run0_eq

def box12134_9_gram209 : Tree 12 := .close 29 0x7430431070a940a990a4a09490a3a0939783a073708140818741849090a481934081849090a4917497834081849084b9b8a9b4a987a390a3a893
private theorem box12134_9_gram209_checked : box12134_9_gram209.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram208_left = true :=
  Tree.checkToFrom_close_eq box12134_9_gram209_run (by decide +kernel)

private def box12134_9_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram208_right.bind (run row12134Orientation.signs 4 0x10a3a041a031a194))).map Grid.toRows)
private def box12134_9_gram210_run0 : Option (Grid 12) := box12134_9_gram210_run0Rows.map Grid.ofRows
private theorem box12134_9_gram210_run0_eq : (box12134_9_gram208_right.bind (run row12134Orientation.signs 4 0x10a3a041a031a194)) = box12134_9_gram210_run0 := by decide +kernel

private theorem box12134_9_gram210_run : box12134_9_gram208_right.bind (run row12134Orientation.signs 4 0x10a3a041a031a194) = box12134_9_gram210_run0 :=
  box12134_9_gram210_run0_eq

def box12134_9_gram210 : Tree 12 := .close 4 0x10a3a041a031a194
private theorem box12134_9_gram210_checked : box12134_9_gram210.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram208_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram210_run (by decide +kernel)

def box12134_9_gram208 : Tree 12 := .split 9 0x90a4a0414031431040314310a07370814031 9 10 (92379220116636) box12134_9_gram209 box12134_9_gram210
private theorem box12134_9_gram208_checked : box12134_9_gram208.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram207_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram208_run box12134_9_gram208_left_eq box12134_9_gram208_right_eq box12134_9_gram209_checked box12134_9_gram210_checked

private def box12134_9_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_9_gram207_right.bind (run row12134Orientation.signs 25 0xa073a043403143a0a3204310a2107081a0314031a1304310a094a0419041403143104391903140319174978387a3a893a073))).map Grid.toRows)
private def box12134_9_gram211_run0 : Option (Grid 12) := box12134_9_gram211_run0Rows.map Grid.ofRows
private theorem box12134_9_gram211_run0_eq : (box12134_9_gram207_right.bind (run row12134Orientation.signs 25 0xa073a043403143a0a3204310a2107081a0314031a1304310a094a0419041403143104391903140319174978387a3a893a073)) = box12134_9_gram211_run0 := by decide +kernel

private theorem box12134_9_gram211_run : box12134_9_gram207_right.bind (run row12134Orientation.signs 25 0xa073a043403143a0a3204310a2107081a0314031a1304310a094a0419041403143104391903140319174978387a3a893a073) = box12134_9_gram211_run0 :=
  box12134_9_gram211_run0_eq

def box12134_9_gram211 : Tree 12 := .close 25 0xa073a043403143a0a3204310a2107081a0314031a1304310a094a0419041403143104391903140319174978387a3a893a073
private theorem box12134_9_gram211_checked : box12134_9_gram211.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram207_right = true :=
  Tree.checkToFrom_close_eq box12134_9_gram211_run (by decide +kernel)

def box12134_9_gram207 : Tree 12 := .split 6 0x97414398a194819397839183 3 10 (-46338011280155) box12134_9_gram208 box12134_9_gram211
private theorem box12134_9_gram207_checked : box12134_9_gram207.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram197_right = true :=
  Tree.checkToFrom_split_eq box12134_9_gram207_run box12134_9_gram207_left_eq box12134_9_gram207_right_eq box12134_9_gram208_checked box12134_9_gram211_checked

def box12134_9_gram197 : Tree 12 := .split 2 0x84b9b4a9 3 9 (184461637789600) box12134_9_gram198 box12134_9_gram207
private theorem box12134_9_gram197_checked : box12134_9_gram197.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram193_right = true :=
  Tree.checkToFrom_split_eq box12134_9_gram197_run box12134_9_gram197_left_eq box12134_9_gram197_right_eq box12134_9_gram198_checked box12134_9_gram207_checked

def box12134_9_gram193 : Tree 12 := .split 0 0x0 9 10 (69358615698395) box12134_9_gram194 box12134_9_gram197
private theorem box12134_9_gram193_checked : box12134_9_gram193.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram175_right = true :=
  Tree.checkToFrom_split_eq box12134_9_gram193_run box12134_9_gram193_left_eq box12134_9_gram193_right_eq box12134_9_gram194_checked box12134_9_gram197_checked

def box12134_9_gram175 : Tree 12 := .split 0 0x0 3 10 (-69358615698396) box12134_9_gram176 box12134_9_gram193
private theorem box12134_9_gram175_checked : box12134_9_gram175.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram143_right = true :=
  Tree.checkToFrom_split_eq box12134_9_gram175_run box12134_9_gram175_left_eq box12134_9_gram175_right_eq box12134_9_gram176_checked box12134_9_gram193_checked

def box12134_9_gram143 : Tree 12 := .split 0 0x0 3 9 (161441033371359) box12134_9_gram144 box12134_9_gram175
theorem box12134_9_gram143_checked : box12134_9_gram143.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram142_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram143_run box12134_9_gram143_left_eq box12134_9_gram143_right_eq box12134_9_gram144_checked box12134_9_gram175_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
