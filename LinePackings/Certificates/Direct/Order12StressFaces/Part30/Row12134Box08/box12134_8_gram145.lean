module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box08.Bounds

/-! # Gram checks for row 12134 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12134_8_gram145_run : box12134_8_gram144_left.bind (run row12134Orientation.signs 0 0x0) = box12134_8_gram144_left :=
  run_from_zero row12134Orientation.signs 0 box12134_8_gram144_left

private def box12134_8_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram144_left 0 0 3 9 (160892363325204) false).map Grid.toRows)
private def box12134_8_gram145_left : Option (Grid 12) := box12134_8_gram145_leftRows.map Grid.ofRows
private theorem box12134_8_gram145_left_eq : splitChild? row12134Orientation.signs box12134_8_gram144_left 0 0 3 9 (160892363325204) false = box12134_8_gram145_left := by decide +kernel

private def box12134_8_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram144_left 0 0 3 9 (160892363325204) true).map Grid.toRows)
private def box12134_8_gram145_right : Option (Grid 12) := box12134_8_gram145_rightRows.map Grid.ofRows
private theorem box12134_8_gram145_right_eq : splitChild? row12134Orientation.signs box12134_8_gram144_left 0 0 3 9 (160892363325204) true = box12134_8_gram145_right := by decide +kernel

private theorem box12134_8_gram146_run : box12134_8_gram145_left.bind (run row12134Orientation.signs 0 0x0) = box12134_8_gram145_left :=
  run_from_zero row12134Orientation.signs 0 box12134_8_gram145_left

private def box12134_8_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram145_left 0 0 3 10 (-68451477373796) false).map Grid.toRows)
private def box12134_8_gram146_left : Option (Grid 12) := box12134_8_gram146_leftRows.map Grid.ofRows
private theorem box12134_8_gram146_left_eq : splitChild? row12134Orientation.signs box12134_8_gram145_left 0 0 3 10 (-68451477373796) false = box12134_8_gram146_left := by decide +kernel

private def box12134_8_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram145_left 0 0 3 10 (-68451477373796) true).map Grid.toRows)
private def box12134_8_gram146_right : Option (Grid 12) := box12134_8_gram146_rightRows.map Grid.ofRows
private theorem box12134_8_gram146_right_eq : splitChild? row12134Orientation.signs box12134_8_gram145_left 0 0 3 10 (-68451477373796) true = box12134_8_gram146_right := by decide +kernel

private theorem box12134_8_gram147_run : box12134_8_gram146_left.bind (run row12134Orientation.signs 0 0x0) = box12134_8_gram146_left :=
  run_from_zero row12134Orientation.signs 0 box12134_8_gram146_left

private def box12134_8_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram146_left 0 0 9 10 (68451477373796) false).map Grid.toRows)
private def box12134_8_gram147_left : Option (Grid 12) := box12134_8_gram147_leftRows.map Grid.ofRows
private theorem box12134_8_gram147_left_eq : splitChild? row12134Orientation.signs box12134_8_gram146_left 0 0 9 10 (68451477373796) false = box12134_8_gram147_left := by decide +kernel

private def box12134_8_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram146_left 0 0 9 10 (68451477373796) true).map Grid.toRows)
private def box12134_8_gram147_right : Option (Grid 12) := box12134_8_gram147_rightRows.map Grid.ofRows
private theorem box12134_8_gram147_right_eq : splitChild? row12134Orientation.signs box12134_8_gram146_left 0 0 9 10 (68451477373796) true = box12134_8_gram147_right := by decide +kernel

private def box12134_8_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram147_left.bind (run row12134Orientation.signs 32 0x84934031431043a9a9b440314310b4a943a9a9b440314310b4a943a9a9b440314310b4a943a9a9b4b4a9a9b440314310b4a943a9a9b44031b4a943a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a997a4))).map Grid.toRows)
private def box12134_8_gram148_run0 : Option (Grid 12) := box12134_8_gram148_run0Rows.map Grid.ofRows
private theorem box12134_8_gram148_run0_eq : (box12134_8_gram147_left.bind (run row12134Orientation.signs 32 0x84934031431043a9a9b440314310b4a943a9a9b440314310b4a943a9a9b440314310b4a943a9a9b4b4a9a9b440314310b4a943a9a9b44031b4a943a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a997a4)) = box12134_8_gram148_run0 := by decide +kernel

private def box12134_8_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram148_run0.bind (run row12134Orientation.signs 7 0x84934031431043a9a9b440314310))).map Grid.toRows)
private def box12134_8_gram148_run32 : Option (Grid 12) := box12134_8_gram148_run32Rows.map Grid.ofRows
private theorem box12134_8_gram148_run32_eq : (box12134_8_gram148_run0.bind (run row12134Orientation.signs 7 0x84934031431043a9a9b440314310)) = box12134_8_gram148_run32 := by decide +kernel

private theorem box12134_8_gram148_run : box12134_8_gram147_left.bind (run row12134Orientation.signs 39 0x84934031431043a9a9b440314310b4a943a9a9b440314310b4a943a9a9b440314310b4a943a9a9b4b4a9a9b440314310b4a943a9a9b44031b4a943a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a997a4) = box12134_8_gram148_run32 :=
  run_from_eq row12134Orientation.signs 32 7 0x84934031431043a9a9b440314310b4a943a9a9b440314310b4a943a9a9b440314310b4a943a9a9b4b4a9a9b440314310b4a943a9a9b44031b4a943a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a997a4 box12134_8_gram148_run0_eq (box12134_8_gram148_run32_eq)

private def box12134_8_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram148_run32 0 0 3 9 (137782141837352) false).map Grid.toRows)
private def box12134_8_gram148_left : Option (Grid 12) := box12134_8_gram148_leftRows.map Grid.ofRows
private theorem box12134_8_gram148_left_eq : splitChild? row12134Orientation.signs box12134_8_gram148_run32 0 0 3 9 (137782141837352) false = box12134_8_gram148_left := by decide +kernel

private def box12134_8_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram148_run32 0 0 3 9 (137782141837352) true).map Grid.toRows)
private def box12134_8_gram148_right : Option (Grid 12) := box12134_8_gram148_rightRows.map Grid.ofRows
private theorem box12134_8_gram148_right_eq : splitChild? row12134Orientation.signs box12134_8_gram148_run32 0 0 3 9 (137782141837352) true = box12134_8_gram148_right := by decide +kernel

private def box12134_8_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram148_left.bind (run row12134Orientation.signs 8 0xa39797a397838740a397849397838740))).map Grid.toRows)
private def box12134_8_gram149_run0 : Option (Grid 12) := box12134_8_gram149_run0Rows.map Grid.ofRows
private theorem box12134_8_gram149_run0_eq : (box12134_8_gram148_left.bind (run row12134Orientation.signs 8 0xa39797a397838740a397849397838740)) = box12134_8_gram149_run0 := by decide +kernel

private theorem box12134_8_gram149_run : box12134_8_gram148_left.bind (run row12134Orientation.signs 8 0xa39797a397838740a397849397838740) = box12134_8_gram149_run0 :=
  box12134_8_gram149_run0_eq

def box12134_8_gram149 : Tree 12 := .close 8 0xa39797a397838740a397849397838740
private theorem box12134_8_gram149_checked : box12134_8_gram149.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram148_left = true :=
  Tree.checkToFrom_close_eq box12134_8_gram149_run (by decide +kernel)

private def box12134_8_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram148_right.bind (run row12134Orientation.signs 13 0x91a7a19491a3a197917497a397839143874043108493403143a9))).map Grid.toRows)
private def box12134_8_gram150_run0 : Option (Grid 12) := box12134_8_gram150_run0Rows.map Grid.ofRows
private theorem box12134_8_gram150_run0_eq : (box12134_8_gram148_right.bind (run row12134Orientation.signs 13 0x91a7a19491a3a197917497a397839143874043108493403143a9)) = box12134_8_gram150_run0 := by decide +kernel

private theorem box12134_8_gram150_run : box12134_8_gram148_right.bind (run row12134Orientation.signs 13 0x91a7a19491a3a197917497a397839143874043108493403143a9) = box12134_8_gram150_run0 :=
  box12134_8_gram150_run0_eq

def box12134_8_gram150 : Tree 12 := .close 13 0x91a7a19491a3a197917497a397839143874043108493403143a9
private theorem box12134_8_gram150_checked : box12134_8_gram150.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram148_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram150_run (by decide +kernel)

def box12134_8_gram148 : Tree 12 := .split 39 0x84934031431043a9a9b440314310b4a943a9a9b440314310b4a943a9a9b440314310b4a943a9a9b4b4a9a9b440314310b4a943a9a9b44031b4a943a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a997a4 3 9 (137782141837352) box12134_8_gram149 box12134_8_gram150
private theorem box12134_8_gram148_checked : box12134_8_gram148.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram147_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram148_run box12134_8_gram148_left_eq box12134_8_gram148_right_eq box12134_8_gram149_checked box12134_8_gram150_checked

private def box12134_8_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram147_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_8_gram151_run0 : Option (Grid 12) := box12134_8_gram151_run0Rows.map Grid.ofRows
private theorem box12134_8_gram151_run0_eq : (box12134_8_gram147_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_8_gram151_run0 := by decide +kernel

private theorem box12134_8_gram151_run : box12134_8_gram147_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_8_gram151_run0 :=
  box12134_8_gram151_run0_eq

private def box12134_8_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram151_run0 0 0 3 9 (137782141837352) false).map Grid.toRows)
private def box12134_8_gram151_left : Option (Grid 12) := box12134_8_gram151_leftRows.map Grid.ofRows
private theorem box12134_8_gram151_left_eq : splitChild? row12134Orientation.signs box12134_8_gram151_run0 0 0 3 9 (137782141837352) false = box12134_8_gram151_left := by decide +kernel

private def box12134_8_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram151_run0 0 0 3 9 (137782141837352) true).map Grid.toRows)
private def box12134_8_gram151_right : Option (Grid 12) := box12134_8_gram151_rightRows.map Grid.ofRows
private theorem box12134_8_gram151_right_eq : splitChild? row12134Orientation.signs box12134_8_gram151_run0 0 0 3 9 (137782141837352) true = box12134_8_gram151_right := by decide +kernel

private theorem box12134_8_gram152_run : box12134_8_gram151_left.bind (run row12134Orientation.signs 0 0x0) = box12134_8_gram151_left :=
  run_from_zero row12134Orientation.signs 0 box12134_8_gram151_left

private def box12134_8_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram151_left 0 0 3 10 (-91561698861648) false).map Grid.toRows)
private def box12134_8_gram152_left : Option (Grid 12) := box12134_8_gram152_leftRows.map Grid.ofRows
private theorem box12134_8_gram152_left_eq : splitChild? row12134Orientation.signs box12134_8_gram151_left 0 0 3 10 (-91561698861648) false = box12134_8_gram152_left := by decide +kernel

private def box12134_8_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram151_left 0 0 3 10 (-91561698861648) true).map Grid.toRows)
private def box12134_8_gram152_right : Option (Grid 12) := box12134_8_gram152_rightRows.map Grid.ofRows
private theorem box12134_8_gram152_right_eq : splitChild? row12134Orientation.signs box12134_8_gram151_left 0 0 3 10 (-91561698861648) true = box12134_8_gram152_right := by decide +kernel

private theorem box12134_8_gram153_run : box12134_8_gram152_left.bind (run row12134Orientation.signs 0 0x0) = box12134_8_gram152_left :=
  run_from_zero row12134Orientation.signs 0 box12134_8_gram152_left

private def box12134_8_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram152_left 0 0 9 10 (91561698861648) false).map Grid.toRows)
private def box12134_8_gram153_left : Option (Grid 12) := box12134_8_gram153_leftRows.map Grid.ofRows
private theorem box12134_8_gram153_left_eq : splitChild? row12134Orientation.signs box12134_8_gram152_left 0 0 9 10 (91561698861648) false = box12134_8_gram153_left := by decide +kernel

private def box12134_8_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram152_left 0 0 9 10 (91561698861648) true).map Grid.toRows)
private def box12134_8_gram153_right : Option (Grid 12) := box12134_8_gram153_rightRows.map Grid.ofRows
private theorem box12134_8_gram153_right_eq : splitChild? row12134Orientation.signs box12134_8_gram152_left 0 0 9 10 (91561698861648) true = box12134_8_gram153_right := by decide +kernel

private def box12134_8_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram153_left.bind (run row12134Orientation.signs 11 0xa3b9b3a9b3a7b794b39497a39783b4a943a987a3a893))).map Grid.toRows)
private def box12134_8_gram154_run0 : Option (Grid 12) := box12134_8_gram154_run0Rows.map Grid.ofRows
private theorem box12134_8_gram154_run0_eq : (box12134_8_gram153_left.bind (run row12134Orientation.signs 11 0xa3b9b3a9b3a7b794b39497a39783b4a943a987a3a893)) = box12134_8_gram154_run0 := by decide +kernel

private theorem box12134_8_gram154_run : box12134_8_gram153_left.bind (run row12134Orientation.signs 11 0xa3b9b3a9b3a7b794b39497a39783b4a943a987a3a893) = box12134_8_gram154_run0 :=
  box12134_8_gram154_run0_eq

def box12134_8_gram154 : Tree 12 := .close 11 0xa3b9b3a9b3a7b794b39497a39783b4a943a987a3a893
private theorem box12134_8_gram154_checked : box12134_8_gram154.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram153_left = true :=
  Tree.checkToFrom_close_eq box12134_8_gram154_run (by decide +kernel)

private def box12134_8_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram153_right.bind (run row12134Orientation.signs 16 0x97a397839741874097bab7948493978391838173403197bab4a943a987a3a893))).map Grid.toRows)
private def box12134_8_gram155_run0 : Option (Grid 12) := box12134_8_gram155_run0Rows.map Grid.ofRows
private theorem box12134_8_gram155_run0_eq : (box12134_8_gram153_right.bind (run row12134Orientation.signs 16 0x97a397839741874097bab7948493978391838173403197bab4a943a987a3a893)) = box12134_8_gram155_run0 := by decide +kernel

private theorem box12134_8_gram155_run : box12134_8_gram153_right.bind (run row12134Orientation.signs 16 0x97a397839741874097bab7948493978391838173403197bab4a943a987a3a893) = box12134_8_gram155_run0 :=
  box12134_8_gram155_run0_eq

def box12134_8_gram155 : Tree 12 := .close 16 0x97a397839741874097bab7948493978391838173403197bab4a943a987a3a893
private theorem box12134_8_gram155_checked : box12134_8_gram155.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram153_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram155_run (by decide +kernel)

def box12134_8_gram153 : Tree 12 := .split 0 0x0 9 10 (91561698861648) box12134_8_gram154 box12134_8_gram155
private theorem box12134_8_gram153_checked : box12134_8_gram153.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram152_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram153_run box12134_8_gram153_left_eq box12134_8_gram153_right_eq box12134_8_gram154_checked box12134_8_gram155_checked

private def box12134_8_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram152_right.bind (run row12134Orientation.signs 9 0x40314310403143109783403143a987a3a893))).map Grid.toRows)
private def box12134_8_gram156_run0 : Option (Grid 12) := box12134_8_gram156_run0Rows.map Grid.ofRows
private theorem box12134_8_gram156_run0_eq : (box12134_8_gram152_right.bind (run row12134Orientation.signs 9 0x40314310403143109783403143a987a3a893)) = box12134_8_gram156_run0 := by decide +kernel

private theorem box12134_8_gram156_run : box12134_8_gram152_right.bind (run row12134Orientation.signs 9 0x40314310403143109783403143a987a3a893) = box12134_8_gram156_run0 :=
  box12134_8_gram156_run0_eq

private def box12134_8_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram156_run0 0 0 9 10 (91561698861648) false).map Grid.toRows)
private def box12134_8_gram156_left : Option (Grid 12) := box12134_8_gram156_leftRows.map Grid.ofRows
private theorem box12134_8_gram156_left_eq : splitChild? row12134Orientation.signs box12134_8_gram156_run0 0 0 9 10 (91561698861648) false = box12134_8_gram156_left := by decide +kernel

private def box12134_8_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram156_run0 0 0 9 10 (91561698861648) true).map Grid.toRows)
private def box12134_8_gram156_right : Option (Grid 12) := box12134_8_gram156_rightRows.map Grid.ofRows
private theorem box12134_8_gram156_right_eq : splitChild? row12134Orientation.signs box12134_8_gram156_run0 0 0 9 10 (91561698861648) true = box12134_8_gram156_right := by decide +kernel

private def box12134_8_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram156_left.bind (run row12134Orientation.signs 6 0x304143b9b4a9b3a7b79497a3))).map Grid.toRows)
private def box12134_8_gram157_run0 : Option (Grid 12) := box12134_8_gram157_run0Rows.map Grid.ofRows
private theorem box12134_8_gram157_run0_eq : (box12134_8_gram156_left.bind (run row12134Orientation.signs 6 0x304143b9b4a9b3a7b79497a3)) = box12134_8_gram157_run0 := by decide +kernel

private theorem box12134_8_gram157_run : box12134_8_gram156_left.bind (run row12134Orientation.signs 6 0x304143b9b4a9b3a7b79497a3) = box12134_8_gram157_run0 :=
  box12134_8_gram157_run0_eq

def box12134_8_gram157 : Tree 12 := .close 6 0x304143b9b4a9b3a7b79497a3
private theorem box12134_8_gram157_checked : box12134_8_gram157.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram156_left = true :=
  Tree.checkToFrom_close_eq box12134_8_gram157_run (by decide +kernel)

private def box12134_8_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram156_right.bind (run row12134Orientation.signs 8 0xa3b9b3a7b79497bab4a9b3a9b3944310))).map Grid.toRows)
private def box12134_8_gram158_run0 : Option (Grid 12) := box12134_8_gram158_run0Rows.map Grid.ofRows
private theorem box12134_8_gram158_run0_eq : (box12134_8_gram156_right.bind (run row12134Orientation.signs 8 0xa3b9b3a7b79497bab4a9b3a9b3944310)) = box12134_8_gram158_run0 := by decide +kernel

private theorem box12134_8_gram158_run : box12134_8_gram156_right.bind (run row12134Orientation.signs 8 0xa3b9b3a7b79497bab4a9b3a9b3944310) = box12134_8_gram158_run0 :=
  box12134_8_gram158_run0_eq

def box12134_8_gram158 : Tree 12 := .close 8 0xa3b9b3a7b79497bab4a9b3a9b3944310
private theorem box12134_8_gram158_checked : box12134_8_gram158.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram156_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram158_run (by decide +kernel)

def box12134_8_gram156 : Tree 12 := .split 9 0x40314310403143109783403143a987a3a893 9 10 (91561698861648) box12134_8_gram157 box12134_8_gram158
private theorem box12134_8_gram156_checked : box12134_8_gram156.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram152_right = true :=
  Tree.checkToFrom_split_eq box12134_8_gram156_run box12134_8_gram156_left_eq box12134_8_gram156_right_eq box12134_8_gram157_checked box12134_8_gram158_checked

def box12134_8_gram152 : Tree 12 := .split 0 0x0 3 10 (-91561698861648) box12134_8_gram153 box12134_8_gram156
private theorem box12134_8_gram152_checked : box12134_8_gram152.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram151_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram152_run box12134_8_gram152_left_eq box12134_8_gram152_right_eq box12134_8_gram153_checked box12134_8_gram156_checked

private def box12134_8_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram151_right.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_8_gram159_run0 : Option (Grid 12) := box12134_8_gram159_run0Rows.map Grid.ofRows
private theorem box12134_8_gram159_run0_eq : (box12134_8_gram151_right.bind (run row12134Orientation.signs 1 0x8193)) = box12134_8_gram159_run0 := by decide +kernel

private theorem box12134_8_gram159_run : box12134_8_gram151_right.bind (run row12134Orientation.signs 1 0x8193) = box12134_8_gram159_run0 :=
  box12134_8_gram159_run0_eq

private def box12134_8_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram159_run0 0 0 3 10 (-91561698861648) false).map Grid.toRows)
private def box12134_8_gram159_left : Option (Grid 12) := box12134_8_gram159_leftRows.map Grid.ofRows
private theorem box12134_8_gram159_left_eq : splitChild? row12134Orientation.signs box12134_8_gram159_run0 0 0 3 10 (-91561698861648) false = box12134_8_gram159_left := by decide +kernel

private def box12134_8_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram159_run0 0 0 3 10 (-91561698861648) true).map Grid.toRows)
private def box12134_8_gram159_right : Option (Grid 12) := box12134_8_gram159_rightRows.map Grid.ofRows
private theorem box12134_8_gram159_right_eq : splitChild? row12134Orientation.signs box12134_8_gram159_run0 0 0 3 10 (-91561698861648) true = box12134_8_gram159_right := by decide +kernel

private def box12134_8_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram159_left.bind (run row12134Orientation.signs 5 0x90319183817387a3a893))).map Grid.toRows)
private def box12134_8_gram160_run0 : Option (Grid 12) := box12134_8_gram160_run0Rows.map Grid.ofRows
private theorem box12134_8_gram160_run0_eq : (box12134_8_gram159_left.bind (run row12134Orientation.signs 5 0x90319183817387a3a893)) = box12134_8_gram160_run0 := by decide +kernel

private theorem box12134_8_gram160_run : box12134_8_gram159_left.bind (run row12134Orientation.signs 5 0x90319183817387a3a893) = box12134_8_gram160_run0 :=
  box12134_8_gram160_run0_eq

private def box12134_8_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram160_run0 0 0 9 10 (91561698861648) false).map Grid.toRows)
private def box12134_8_gram160_left : Option (Grid 12) := box12134_8_gram160_leftRows.map Grid.ofRows
private theorem box12134_8_gram160_left_eq : splitChild? row12134Orientation.signs box12134_8_gram160_run0 0 0 9 10 (91561698861648) false = box12134_8_gram160_left := by decide +kernel

private def box12134_8_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram160_run0 0 0 9 10 (91561698861648) true).map Grid.toRows)
private def box12134_8_gram160_right : Option (Grid 12) := box12134_8_gram160_rightRows.map Grid.ofRows
private theorem box12134_8_gram160_right_eq : splitChild? row12134Orientation.signs box12134_8_gram160_run0 0 0 9 10 (91561698861648) true = box12134_8_gram160_right := by decide +kernel

private def box12134_8_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram160_left.bind (run row12134Orientation.signs 12 0x31bab3a7a197b794b194917497a39783974197a487a3a893))).map Grid.toRows)
private def box12134_8_gram161_run0 : Option (Grid 12) := box12134_8_gram161_run0Rows.map Grid.ofRows
private theorem box12134_8_gram161_run0_eq : (box12134_8_gram160_left.bind (run row12134Orientation.signs 12 0x31bab3a7a197b794b194917497a39783974197a487a3a893)) = box12134_8_gram161_run0 := by decide +kernel

private theorem box12134_8_gram161_run : box12134_8_gram160_left.bind (run row12134Orientation.signs 12 0x31bab3a7a197b794b194917497a39783974197a487a3a893) = box12134_8_gram161_run0 :=
  box12134_8_gram161_run0_eq

def box12134_8_gram161 : Tree 12 := .close 12 0x31bab3a7a197b794b194917497a39783974197a487a3a893
private theorem box12134_8_gram161_checked : box12134_8_gram161.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram160_left = true :=
  Tree.checkToFrom_close_eq box12134_8_gram161_run (by decide +kernel)

private def box12134_8_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram160_right.bind (run row12134Orientation.signs 13 0x431040a9439890a490a3a07370818471403143a987a3a893a093))).map Grid.toRows)
private def box12134_8_gram162_run0 : Option (Grid 12) := box12134_8_gram162_run0Rows.map Grid.ofRows
private theorem box12134_8_gram162_run0_eq : (box12134_8_gram160_right.bind (run row12134Orientation.signs 13 0x431040a9439890a490a3a07370818471403143a987a3a893a093)) = box12134_8_gram162_run0 := by decide +kernel

private theorem box12134_8_gram162_run : box12134_8_gram160_right.bind (run row12134Orientation.signs 13 0x431040a9439890a490a3a07370818471403143a987a3a893a093) = box12134_8_gram162_run0 :=
  box12134_8_gram162_run0_eq

def box12134_8_gram162 : Tree 12 := .close 13 0x431040a9439890a490a3a07370818471403143a987a3a893a093
private theorem box12134_8_gram162_checked : box12134_8_gram162.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram160_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram162_run (by decide +kernel)

def box12134_8_gram160 : Tree 12 := .split 5 0x90319183817387a3a893 9 10 (91561698861648) box12134_8_gram161 box12134_8_gram162
private theorem box12134_8_gram160_checked : box12134_8_gram160.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram159_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram160_run box12134_8_gram160_left_eq box12134_8_gram160_right_eq box12134_8_gram161_checked box12134_8_gram162_checked

private theorem box12134_8_gram163_run : box12134_8_gram159_right.bind (run row12134Orientation.signs 0 0x0) = box12134_8_gram159_right :=
  run_from_zero row12134Orientation.signs 0 box12134_8_gram159_right

private def box12134_8_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram159_right 0 0 9 10 (91561698861648) false).map Grid.toRows)
private def box12134_8_gram163_left : Option (Grid 12) := box12134_8_gram163_leftRows.map Grid.ofRows
private theorem box12134_8_gram163_left_eq : splitChild? row12134Orientation.signs box12134_8_gram159_right 0 0 9 10 (91561698861648) false = box12134_8_gram163_left := by decide +kernel

private def box12134_8_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram159_right 0 0 9 10 (91561698861648) true).map Grid.toRows)
private def box12134_8_gram163_right : Option (Grid 12) := box12134_8_gram163_rightRows.map Grid.ofRows
private theorem box12134_8_gram163_right_eq : splitChild? row12134Orientation.signs box12134_8_gram159_right 0 0 9 10 (91561698861648) true = box12134_8_gram163_right := by decide +kernel

private def box12134_8_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram163_left.bind (run row12134Orientation.signs 24 0x30a770a3a0937093a07390414031431043bab3a9b3a7b794b3947084917497a3849397834031b4a943a997a487a3a893))).map Grid.toRows)
private def box12134_8_gram164_run0 : Option (Grid 12) := box12134_8_gram164_run0Rows.map Grid.ofRows
private theorem box12134_8_gram164_run0_eq : (box12134_8_gram163_left.bind (run row12134Orientation.signs 24 0x30a770a3a0937093a07390414031431043bab3a9b3a7b794b3947084917497a3849397834031b4a943a997a487a3a893)) = box12134_8_gram164_run0 := by decide +kernel

private theorem box12134_8_gram164_run : box12134_8_gram163_left.bind (run row12134Orientation.signs 24 0x30a770a3a0937093a07390414031431043bab3a9b3a7b794b3947084917497a3849397834031b4a943a997a487a3a893) = box12134_8_gram164_run0 :=
  box12134_8_gram164_run0_eq

def box12134_8_gram164 : Tree 12 := .close 24 0x30a770a3a0937093a07390414031431043bab3a9b3a7b794b3947084917497a3849397834031b4a943a997a487a3a893
private theorem box12134_8_gram164_checked : box12134_8_gram164.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram163_left = true :=
  Tree.checkToFrom_close_eq box12134_8_gram164_run (by decide +kernel)

private def box12134_8_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram163_right.bind (run row12134Orientation.signs 17 0x431040a990a4a09490a3a0734031431090a470848493a073a043403143a987a3a893))).map Grid.toRows)
private def box12134_8_gram165_run0 : Option (Grid 12) := box12134_8_gram165_run0Rows.map Grid.ofRows
private theorem box12134_8_gram165_run0_eq : (box12134_8_gram163_right.bind (run row12134Orientation.signs 17 0x431040a990a4a09490a3a0734031431090a470848493a073a043403143a987a3a893)) = box12134_8_gram165_run0 := by decide +kernel

private theorem box12134_8_gram165_run : box12134_8_gram163_right.bind (run row12134Orientation.signs 17 0x431040a990a4a09490a3a0734031431090a470848493a073a043403143a987a3a893) = box12134_8_gram165_run0 :=
  box12134_8_gram165_run0_eq

def box12134_8_gram165 : Tree 12 := .close 17 0x431040a990a4a09490a3a0734031431090a470848493a073a043403143a987a3a893
private theorem box12134_8_gram165_checked : box12134_8_gram165.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram163_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram165_run (by decide +kernel)

def box12134_8_gram163 : Tree 12 := .split 0 0x0 9 10 (91561698861648) box12134_8_gram164 box12134_8_gram165
private theorem box12134_8_gram163_checked : box12134_8_gram163.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram159_right = true :=
  Tree.checkToFrom_split_eq box12134_8_gram163_run box12134_8_gram163_left_eq box12134_8_gram163_right_eq box12134_8_gram164_checked box12134_8_gram165_checked

def box12134_8_gram159 : Tree 12 := .split 1 0x8193 3 10 (-91561698861648) box12134_8_gram160 box12134_8_gram163
private theorem box12134_8_gram159_checked : box12134_8_gram159.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram151_right = true :=
  Tree.checkToFrom_split_eq box12134_8_gram159_run box12134_8_gram159_left_eq box12134_8_gram159_right_eq box12134_8_gram160_checked box12134_8_gram163_checked

def box12134_8_gram151 : Tree 12 := .split 1 0xb4a9 3 9 (137782141837352) box12134_8_gram152 box12134_8_gram159
private theorem box12134_8_gram151_checked : box12134_8_gram151.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram147_right = true :=
  Tree.checkToFrom_split_eq box12134_8_gram151_run box12134_8_gram151_left_eq box12134_8_gram151_right_eq box12134_8_gram152_checked box12134_8_gram159_checked

def box12134_8_gram147 : Tree 12 := .split 0 0x0 9 10 (68451477373796) box12134_8_gram148 box12134_8_gram151
private theorem box12134_8_gram147_checked : box12134_8_gram147.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram146_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram147_run box12134_8_gram147_left_eq box12134_8_gram147_right_eq box12134_8_gram148_checked box12134_8_gram151_checked

private theorem box12134_8_gram166_run : box12134_8_gram146_right.bind (run row12134Orientation.signs 0 0x0) = box12134_8_gram146_right :=
  run_from_zero row12134Orientation.signs 0 box12134_8_gram146_right

private def box12134_8_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram146_right 0 0 9 10 (68451477373796) false).map Grid.toRows)
private def box12134_8_gram166_left : Option (Grid 12) := box12134_8_gram166_leftRows.map Grid.ofRows
private theorem box12134_8_gram166_left_eq : splitChild? row12134Orientation.signs box12134_8_gram146_right 0 0 9 10 (68451477373796) false = box12134_8_gram166_left := by decide +kernel

private def box12134_8_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram146_right 0 0 9 10 (68451477373796) true).map Grid.toRows)
private def box12134_8_gram166_right : Option (Grid 12) := box12134_8_gram166_rightRows.map Grid.ofRows
private theorem box12134_8_gram166_right_eq : splitChild? row12134Orientation.signs box12134_8_gram146_right 0 0 9 10 (68451477373796) true = box12134_8_gram166_right := by decide +kernel

private def box12134_8_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram166_left.bind (run row12134Orientation.signs 23 0xa09490a3a073904370434031431043a9a394a043904140314310a9b44031b4a943a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_8_gram167_run0 : Option (Grid 12) := box12134_8_gram167_run0Rows.map Grid.ofRows
private theorem box12134_8_gram167_run0_eq : (box12134_8_gram166_left.bind (run row12134Orientation.signs 23 0xa09490a3a073904370434031431043a9a394a043904140314310a9b44031b4a943a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_8_gram167_run0 := by decide +kernel

private theorem box12134_8_gram167_run : box12134_8_gram166_left.bind (run row12134Orientation.signs 23 0xa09490a3a073904370434031431043a9a394a043904140314310a9b44031b4a943a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_8_gram167_run0 :=
  box12134_8_gram167_run0_eq

def box12134_8_gram167 : Tree 12 := .close 23 0xa09490a3a073904370434031431043a9a394a043904140314310a9b44031b4a943a9a9b4b4a9a9b4b4a9a9b4b4a9
private theorem box12134_8_gram167_checked : box12134_8_gram167.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram166_left = true :=
  Tree.checkToFrom_close_eq box12134_8_gram167_run (by decide +kernel)

private def box12134_8_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram166_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_8_gram168_run0 : Option (Grid 12) := box12134_8_gram168_run0Rows.map Grid.ofRows
private theorem box12134_8_gram168_run0_eq : (box12134_8_gram166_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_8_gram168_run0 := by decide +kernel

private theorem box12134_8_gram168_run : box12134_8_gram166_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_8_gram168_run0 :=
  box12134_8_gram168_run0_eq

private def box12134_8_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram168_run0 0 0 3 9 (137782141837352) false).map Grid.toRows)
private def box12134_8_gram168_left : Option (Grid 12) := box12134_8_gram168_leftRows.map Grid.ofRows
private theorem box12134_8_gram168_left_eq : splitChild? row12134Orientation.signs box12134_8_gram168_run0 0 0 3 9 (137782141837352) false = box12134_8_gram168_left := by decide +kernel

private def box12134_8_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram168_run0 0 0 3 9 (137782141837352) true).map Grid.toRows)
private def box12134_8_gram168_right : Option (Grid 12) := box12134_8_gram168_rightRows.map Grid.ofRows
private theorem box12134_8_gram168_right_eq : splitChild? row12134Orientation.signs box12134_8_gram168_run0 0 0 3 9 (137782141837352) true = box12134_8_gram168_right := by decide +kernel

private theorem box12134_8_gram169_run : box12134_8_gram168_left.bind (run row12134Orientation.signs 0 0x0) = box12134_8_gram168_left :=
  run_from_zero row12134Orientation.signs 0 box12134_8_gram168_left

private def box12134_8_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram168_left 0 0 3 10 (-45341255885944) false).map Grid.toRows)
private def box12134_8_gram169_left : Option (Grid 12) := box12134_8_gram169_leftRows.map Grid.ofRows
private theorem box12134_8_gram169_left_eq : splitChild? row12134Orientation.signs box12134_8_gram168_left 0 0 3 10 (-45341255885944) false = box12134_8_gram169_left := by decide +kernel

private def box12134_8_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram168_left 0 0 3 10 (-45341255885944) true).map Grid.toRows)
private def box12134_8_gram169_right : Option (Grid 12) := box12134_8_gram169_rightRows.map Grid.ofRows
private theorem box12134_8_gram169_right_eq : splitChild? row12134Orientation.signs box12134_8_gram168_left 0 0 3 10 (-45341255885944) true = box12134_8_gram169_right := by decide +kernel

private def box12134_8_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram169_left.bind (run row12134Orientation.signs 27 0x907497a390a397837483a073a9437043904140318740431084934031431043bab3a9b39440314310403143a9b3a7b76587a375a3a893))).map Grid.toRows)
private def box12134_8_gram170_run0 : Option (Grid 12) := box12134_8_gram170_run0Rows.map Grid.ofRows
private theorem box12134_8_gram170_run0_eq : (box12134_8_gram169_left.bind (run row12134Orientation.signs 27 0x907497a390a397837483a073a9437043904140318740431084934031431043bab3a9b39440314310403143a9b3a7b76587a375a3a893)) = box12134_8_gram170_run0 := by decide +kernel

private theorem box12134_8_gram170_run : box12134_8_gram169_left.bind (run row12134Orientation.signs 27 0x907497a390a397837483a073a9437043904140318740431084934031431043bab3a9b39440314310403143a9b3a7b76587a375a3a893) = box12134_8_gram170_run0 :=
  box12134_8_gram170_run0_eq

def box12134_8_gram170 : Tree 12 := .close 27 0x907497a390a397837483a073a9437043904140318740431084934031431043bab3a9b39440314310403143a9b3a7b76587a375a3a893
private theorem box12134_8_gram170_checked : box12134_8_gram170.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram169_left = true :=
  Tree.checkToFrom_close_eq box12134_8_gram170_run (by decide +kernel)

private def box12134_8_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram169_right.bind (run row12134Orientation.signs 7 0xa394a943431040314310403143a9))).map Grid.toRows)
private def box12134_8_gram171_run0 : Option (Grid 12) := box12134_8_gram171_run0Rows.map Grid.ofRows
private theorem box12134_8_gram171_run0_eq : (box12134_8_gram169_right.bind (run row12134Orientation.signs 7 0xa394a943431040314310403143a9)) = box12134_8_gram171_run0 := by decide +kernel

private theorem box12134_8_gram171_run : box12134_8_gram169_right.bind (run row12134Orientation.signs 7 0xa394a943431040314310403143a9) = box12134_8_gram171_run0 :=
  box12134_8_gram171_run0_eq

def box12134_8_gram171 : Tree 12 := .close 7 0xa394a943431040314310403143a9
private theorem box12134_8_gram171_checked : box12134_8_gram171.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram169_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram171_run (by decide +kernel)

def box12134_8_gram169 : Tree 12 := .split 0 0x0 3 10 (-45341255885944) box12134_8_gram170 box12134_8_gram171
private theorem box12134_8_gram169_checked : box12134_8_gram169.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram168_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram169_run box12134_8_gram169_left_eq box12134_8_gram169_right_eq box12134_8_gram170_checked box12134_8_gram171_checked

private theorem box12134_8_gram172_run : box12134_8_gram168_right.bind (run row12134Orientation.signs 0 0x0) = box12134_8_gram168_right :=
  run_from_zero row12134Orientation.signs 0 box12134_8_gram168_right

private def box12134_8_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram168_right 0 0 3 10 (-45341255885944) false).map Grid.toRows)
private def box12134_8_gram172_left : Option (Grid 12) := box12134_8_gram172_leftRows.map Grid.ofRows
private theorem box12134_8_gram172_left_eq : splitChild? row12134Orientation.signs box12134_8_gram168_right 0 0 3 10 (-45341255885944) false = box12134_8_gram172_left := by decide +kernel

private def box12134_8_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram168_right 0 0 3 10 (-45341255885944) true).map Grid.toRows)
private def box12134_8_gram172_right : Option (Grid 12) := box12134_8_gram172_rightRows.map Grid.ofRows
private theorem box12134_8_gram172_right_eq : splitChild? row12134Orientation.signs box12134_8_gram168_right 0 0 3 10 (-45341255885944) true = box12134_8_gram172_right := by decide +kernel

private theorem box12134_8_gram173_run : box12134_8_gram172_left.bind (run row12134Orientation.signs 0 0x0) = box12134_8_gram172_left :=
  run_from_zero row12134Orientation.signs 0 box12134_8_gram172_left

private def box12134_8_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram172_left 0 0 9 10 (91561698861648) false).map Grid.toRows)
private def box12134_8_gram173_left : Option (Grid 12) := box12134_8_gram173_leftRows.map Grid.ofRows
private theorem box12134_8_gram173_left_eq : splitChild? row12134Orientation.signs box12134_8_gram172_left 0 0 9 10 (91561698861648) false = box12134_8_gram173_left := by decide +kernel

private def box12134_8_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram172_left 0 0 9 10 (91561698861648) true).map Grid.toRows)
private def box12134_8_gram173_right : Option (Grid 12) := box12134_8_gram173_rightRows.map Grid.ofRows
private theorem box12134_8_gram173_right_eq : splitChild? row12134Orientation.signs box12134_8_gram172_left 0 0 9 10 (91561698861648) true = box12134_8_gram173_right := by decide +kernel

private def box12134_8_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram173_left.bind (run row12134Orientation.signs 13 0x704343107093904140314310917497a39783403143a987a3a893))).map Grid.toRows)
private def box12134_8_gram174_run0 : Option (Grid 12) := box12134_8_gram174_run0Rows.map Grid.ofRows
private theorem box12134_8_gram174_run0_eq : (box12134_8_gram173_left.bind (run row12134Orientation.signs 13 0x704343107093904140314310917497a39783403143a987a3a893)) = box12134_8_gram174_run0 := by decide +kernel

private theorem box12134_8_gram174_run : box12134_8_gram173_left.bind (run row12134Orientation.signs 13 0x704343107093904140314310917497a39783403143a987a3a893) = box12134_8_gram174_run0 :=
  box12134_8_gram174_run0_eq

def box12134_8_gram174 : Tree 12 := .close 13 0x704343107093904140314310917497a39783403143a987a3a893
private theorem box12134_8_gram174_checked : box12134_8_gram174.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram173_left = true :=
  Tree.checkToFrom_close_eq box12134_8_gram174_run (by decide +kernel)

private def box12134_8_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram173_right.bind (run row12134Orientation.signs 7 0x304143bab3a9b3a7b394b4a943a9))).map Grid.toRows)
private def box12134_8_gram175_run0 : Option (Grid 12) := box12134_8_gram175_run0Rows.map Grid.ofRows
private theorem box12134_8_gram175_run0_eq : (box12134_8_gram173_right.bind (run row12134Orientation.signs 7 0x304143bab3a9b3a7b394b4a943a9)) = box12134_8_gram175_run0 := by decide +kernel

private theorem box12134_8_gram175_run : box12134_8_gram173_right.bind (run row12134Orientation.signs 7 0x304143bab3a9b3a7b394b4a943a9) = box12134_8_gram175_run0 :=
  box12134_8_gram175_run0_eq

def box12134_8_gram175 : Tree 12 := .close 7 0x304143bab3a9b3a7b394b4a943a9
private theorem box12134_8_gram175_checked : box12134_8_gram175.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram173_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram175_run (by decide +kernel)

def box12134_8_gram173 : Tree 12 := .split 0 0x0 9 10 (91561698861648) box12134_8_gram174 box12134_8_gram175
private theorem box12134_8_gram173_checked : box12134_8_gram173.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram172_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram173_run box12134_8_gram173_left_eq box12134_8_gram173_right_eq box12134_8_gram174_checked box12134_8_gram175_checked

private def box12134_8_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram172_right.bind (run row12134Orientation.signs 17 0xa094a0739073704340314310a04340314310403143a9439190319174978397a387a3))).map Grid.toRows)
private def box12134_8_gram176_run0 : Option (Grid 12) := box12134_8_gram176_run0Rows.map Grid.ofRows
private theorem box12134_8_gram176_run0_eq : (box12134_8_gram172_right.bind (run row12134Orientation.signs 17 0xa094a0739073704340314310a04340314310403143a9439190319174978397a387a3)) = box12134_8_gram176_run0 := by decide +kernel

private theorem box12134_8_gram176_run : box12134_8_gram172_right.bind (run row12134Orientation.signs 17 0xa094a0739073704340314310a04340314310403143a9439190319174978397a387a3) = box12134_8_gram176_run0 :=
  box12134_8_gram176_run0_eq

def box12134_8_gram176 : Tree 12 := .close 17 0xa094a0739073704340314310a04340314310403143a9439190319174978397a387a3
private theorem box12134_8_gram176_checked : box12134_8_gram176.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram172_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram176_run (by decide +kernel)

def box12134_8_gram172 : Tree 12 := .split 0 0x0 3 10 (-45341255885944) box12134_8_gram173 box12134_8_gram176
private theorem box12134_8_gram172_checked : box12134_8_gram172.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram168_right = true :=
  Tree.checkToFrom_split_eq box12134_8_gram172_run box12134_8_gram172_left_eq box12134_8_gram172_right_eq box12134_8_gram173_checked box12134_8_gram176_checked

def box12134_8_gram168 : Tree 12 := .split 1 0xb4a9 3 9 (137782141837352) box12134_8_gram169 box12134_8_gram172
private theorem box12134_8_gram168_checked : box12134_8_gram168.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram166_right = true :=
  Tree.checkToFrom_split_eq box12134_8_gram168_run box12134_8_gram168_left_eq box12134_8_gram168_right_eq box12134_8_gram169_checked box12134_8_gram172_checked

def box12134_8_gram166 : Tree 12 := .split 0 0x0 9 10 (68451477373796) box12134_8_gram167 box12134_8_gram168
private theorem box12134_8_gram166_checked : box12134_8_gram166.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram146_right = true :=
  Tree.checkToFrom_split_eq box12134_8_gram166_run box12134_8_gram166_left_eq box12134_8_gram166_right_eq box12134_8_gram167_checked box12134_8_gram168_checked

def box12134_8_gram146 : Tree 12 := .split 0 0x0 3 10 (-68451477373796) box12134_8_gram147 box12134_8_gram166
private theorem box12134_8_gram146_checked : box12134_8_gram146.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram145_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram146_run box12134_8_gram146_left_eq box12134_8_gram146_right_eq box12134_8_gram147_checked box12134_8_gram166_checked

private theorem box12134_8_gram177_run : box12134_8_gram145_right.bind (run row12134Orientation.signs 0 0x0) = box12134_8_gram145_right :=
  run_from_zero row12134Orientation.signs 0 box12134_8_gram145_right

private def box12134_8_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram145_right 0 0 3 10 (-68451477373796) false).map Grid.toRows)
private def box12134_8_gram177_left : Option (Grid 12) := box12134_8_gram177_leftRows.map Grid.ofRows
private theorem box12134_8_gram177_left_eq : splitChild? row12134Orientation.signs box12134_8_gram145_right 0 0 3 10 (-68451477373796) false = box12134_8_gram177_left := by decide +kernel

private def box12134_8_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram145_right 0 0 3 10 (-68451477373796) true).map Grid.toRows)
private def box12134_8_gram177_right : Option (Grid 12) := box12134_8_gram177_rightRows.map Grid.ofRows
private theorem box12134_8_gram177_right_eq : splitChild? row12134Orientation.signs box12134_8_gram145_right 0 0 3 10 (-68451477373796) true = box12134_8_gram177_right := by decide +kernel

private theorem box12134_8_gram178_run : box12134_8_gram177_left.bind (run row12134Orientation.signs 0 0x0) = box12134_8_gram177_left :=
  run_from_zero row12134Orientation.signs 0 box12134_8_gram177_left

private def box12134_8_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram177_left 0 0 9 10 (68451477373796) false).map Grid.toRows)
private def box12134_8_gram178_left : Option (Grid 12) := box12134_8_gram178_leftRows.map Grid.ofRows
private theorem box12134_8_gram178_left_eq : splitChild? row12134Orientation.signs box12134_8_gram177_left 0 0 9 10 (68451477373796) false = box12134_8_gram178_left := by decide +kernel

private def box12134_8_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram177_left 0 0 9 10 (68451477373796) true).map Grid.toRows)
private def box12134_8_gram178_right : Option (Grid 12) := box12134_8_gram178_rightRows.map Grid.ofRows
private theorem box12134_8_gram178_right_eq : splitChild? row12134Orientation.signs box12134_8_gram177_left 0 0 9 10 (68451477373796) true = box12134_8_gram178_right := by decide +kernel

private def box12134_8_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram178_left.bind (run row12134Orientation.signs 19 0x84b9b8a9b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_8_gram179_run0 : Option (Grid 12) := box12134_8_gram179_run0Rows.map Grid.ofRows
private theorem box12134_8_gram179_run0_eq : (box12134_8_gram178_left.bind (run row12134Orientation.signs 19 0x84b9b8a9b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_8_gram179_run0 := by decide +kernel

private theorem box12134_8_gram179_run : box12134_8_gram178_left.bind (run row12134Orientation.signs 19 0x84b9b8a9b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_8_gram179_run0 :=
  box12134_8_gram179_run0_eq

private def box12134_8_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram179_run0 0 0 3 9 (184002584813056) false).map Grid.toRows)
private def box12134_8_gram179_left : Option (Grid 12) := box12134_8_gram179_leftRows.map Grid.ofRows
private theorem box12134_8_gram179_left_eq : splitChild? row12134Orientation.signs box12134_8_gram179_run0 0 0 3 9 (184002584813056) false = box12134_8_gram179_left := by decide +kernel

private def box12134_8_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram179_run0 0 0 3 9 (184002584813056) true).map Grid.toRows)
private def box12134_8_gram179_right : Option (Grid 12) := box12134_8_gram179_rightRows.map Grid.ofRows
private theorem box12134_8_gram179_right_eq : splitChild? row12134Orientation.signs box12134_8_gram179_run0 0 0 3 9 (184002584813056) true = box12134_8_gram179_right := by decide +kernel

private def box12134_8_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram179_left.bind (run row12134Orientation.signs 3 0x903181939183))).map Grid.toRows)
private def box12134_8_gram180_run0 : Option (Grid 12) := box12134_8_gram180_run0Rows.map Grid.ofRows
private theorem box12134_8_gram180_run0_eq : (box12134_8_gram179_left.bind (run row12134Orientation.signs 3 0x903181939183)) = box12134_8_gram180_run0 := by decide +kernel

private theorem box12134_8_gram180_run : box12134_8_gram179_left.bind (run row12134Orientation.signs 3 0x903181939183) = box12134_8_gram180_run0 :=
  box12134_8_gram180_run0_eq

private def box12134_8_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram180_run0 0 0 3 10 (-91561698861648) false).map Grid.toRows)
private def box12134_8_gram180_left : Option (Grid 12) := box12134_8_gram180_leftRows.map Grid.ofRows
private theorem box12134_8_gram180_left_eq : splitChild? row12134Orientation.signs box12134_8_gram180_run0 0 0 3 10 (-91561698861648) false = box12134_8_gram180_left := by decide +kernel

private def box12134_8_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram180_run0 0 0 3 10 (-91561698861648) true).map Grid.toRows)
private def box12134_8_gram180_right : Option (Grid 12) := box12134_8_gram180_rightRows.map Grid.ofRows
private theorem box12134_8_gram180_right_eq : splitChild? row12134Orientation.signs box12134_8_gram180_run0 0 0 3 10 (-91561698861648) true = box12134_8_gram180_right := by decide +kernel

private def box12134_8_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram180_left.bind (run row12134Orientation.signs 10 0xa09490a3a073a04390437081403143a987a3a893))).map Grid.toRows)
private def box12134_8_gram181_run0 : Option (Grid 12) := box12134_8_gram181_run0Rows.map Grid.ofRows
private theorem box12134_8_gram181_run0_eq : (box12134_8_gram180_left.bind (run row12134Orientation.signs 10 0xa09490a3a073a04390437081403143a987a3a893)) = box12134_8_gram181_run0 := by decide +kernel

private theorem box12134_8_gram181_run : box12134_8_gram180_left.bind (run row12134Orientation.signs 10 0xa09490a3a073a04390437081403143a987a3a893) = box12134_8_gram181_run0 :=
  box12134_8_gram181_run0_eq

def box12134_8_gram181 : Tree 12 := .close 10 0xa09490a3a073a04390437081403143a987a3a893
private theorem box12134_8_gram181_checked : box12134_8_gram181.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram180_left = true :=
  Tree.checkToFrom_close_eq box12134_8_gram181_run (by decide +kernel)

private def box12134_8_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram180_right.bind (run row12134Orientation.signs 14 0x30a7a094709497a390a39783a073a04390437081403143a987a3a893))).map Grid.toRows)
private def box12134_8_gram182_run0 : Option (Grid 12) := box12134_8_gram182_run0Rows.map Grid.ofRows
private theorem box12134_8_gram182_run0_eq : (box12134_8_gram180_right.bind (run row12134Orientation.signs 14 0x30a7a094709497a390a39783a073a04390437081403143a987a3a893)) = box12134_8_gram182_run0 := by decide +kernel

private theorem box12134_8_gram182_run : box12134_8_gram180_right.bind (run row12134Orientation.signs 14 0x30a7a094709497a390a39783a073a04390437081403143a987a3a893) = box12134_8_gram182_run0 :=
  box12134_8_gram182_run0_eq

def box12134_8_gram182 : Tree 12 := .close 14 0x30a7a094709497a390a39783a073a04390437081403143a987a3a893
private theorem box12134_8_gram182_checked : box12134_8_gram182.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram180_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram182_run (by decide +kernel)

def box12134_8_gram180 : Tree 12 := .split 3 0x903181939183 3 10 (-91561698861648) box12134_8_gram181 box12134_8_gram182
private theorem box12134_8_gram180_checked : box12134_8_gram180.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram179_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram180_run box12134_8_gram180_left_eq box12134_8_gram180_right_eq box12134_8_gram181_checked box12134_8_gram182_checked

private def box12134_8_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram179_right.bind (run row12134Orientation.signs 32 0xa971a1b971a991a7a197b194a194917497838741849090a490a3a0737081408187418490a9b490a490a3a093a07370819741873190314031b4a943a94398a9b4819397839183))).map Grid.toRows)
private def box12134_8_gram183_run0 : Option (Grid 12) := box12134_8_gram183_run0Rows.map Grid.ofRows
private theorem box12134_8_gram183_run0_eq : (box12134_8_gram179_right.bind (run row12134Orientation.signs 32 0xa971a1b971a991a7a197b194a194917497838741849090a490a3a0737081408187418490a9b490a490a3a093a07370819741873190314031b4a943a94398a9b4819397839183)) = box12134_8_gram183_run0 := by decide +kernel

private def box12134_8_gram183_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram183_run0.bind (run row12134Orientation.signs 3 0xa971a1b971a9))).map Grid.toRows)
private def box12134_8_gram183_run32 : Option (Grid 12) := box12134_8_gram183_run32Rows.map Grid.ofRows
private theorem box12134_8_gram183_run32_eq : (box12134_8_gram183_run0.bind (run row12134Orientation.signs 3 0xa971a1b971a9)) = box12134_8_gram183_run32 := by decide +kernel

private theorem box12134_8_gram183_run : box12134_8_gram179_right.bind (run row12134Orientation.signs 35 0xa971a1b971a991a7a197b194a194917497838741849090a490a3a0737081408187418490a9b490a490a3a093a07370819741873190314031b4a943a94398a9b4819397839183) = box12134_8_gram183_run32 :=
  run_from_eq row12134Orientation.signs 32 3 0xa971a1b971a991a7a197b194a194917497838741849090a490a3a0737081408187418490a9b490a490a3a093a07370819741873190314031b4a943a94398a9b4819397839183 box12134_8_gram183_run0_eq (box12134_8_gram183_run32_eq)

def box12134_8_gram183 : Tree 12 := .close 35 0xa971a1b971a991a7a197b194a194917497838741849090a490a3a0737081408187418490a9b490a490a3a093a07370819741873190314031b4a943a94398a9b4819397839183
private theorem box12134_8_gram183_checked : box12134_8_gram183.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram179_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram183_run (by decide +kernel)

def box12134_8_gram179 : Tree 12 := .split 19 0x84b9b8a9b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9 3 9 (184002584813056) box12134_8_gram180 box12134_8_gram183
private theorem box12134_8_gram179_checked : box12134_8_gram179.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram178_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram179_run box12134_8_gram179_left_eq box12134_8_gram179_right_eq box12134_8_gram180_checked box12134_8_gram183_checked

private def box12134_8_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram178_right.bind (run row12134Orientation.signs 2 0x84b9b4a9))).map Grid.toRows)
private def box12134_8_gram184_run0 : Option (Grid 12) := box12134_8_gram184_run0Rows.map Grid.ofRows
private theorem box12134_8_gram184_run0_eq : (box12134_8_gram178_right.bind (run row12134Orientation.signs 2 0x84b9b4a9)) = box12134_8_gram184_run0 := by decide +kernel

private theorem box12134_8_gram184_run : box12134_8_gram178_right.bind (run row12134Orientation.signs 2 0x84b9b4a9) = box12134_8_gram184_run0 :=
  box12134_8_gram184_run0_eq

private def box12134_8_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram184_run0 0 0 3 9 (184002584813056) false).map Grid.toRows)
private def box12134_8_gram184_left : Option (Grid 12) := box12134_8_gram184_leftRows.map Grid.ofRows
private theorem box12134_8_gram184_left_eq : splitChild? row12134Orientation.signs box12134_8_gram184_run0 0 0 3 9 (184002584813056) false = box12134_8_gram184_left := by decide +kernel

private def box12134_8_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram184_run0 0 0 3 9 (184002584813056) true).map Grid.toRows)
private def box12134_8_gram184_right : Option (Grid 12) := box12134_8_gram184_rightRows.map Grid.ofRows
private theorem box12134_8_gram184_right_eq : splitChild? row12134Orientation.signs box12134_8_gram184_run0 0 0 3 9 (184002584813056) true = box12134_8_gram184_right := by decide +kernel

private def box12134_8_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram184_left.bind (run row12134Orientation.signs 2 0x81939183))).map Grid.toRows)
private def box12134_8_gram185_run0 : Option (Grid 12) := box12134_8_gram185_run0Rows.map Grid.ofRows
private theorem box12134_8_gram185_run0_eq : (box12134_8_gram184_left.bind (run row12134Orientation.signs 2 0x81939183)) = box12134_8_gram185_run0 := by decide +kernel

private theorem box12134_8_gram185_run : box12134_8_gram184_left.bind (run row12134Orientation.signs 2 0x81939183) = box12134_8_gram185_run0 :=
  box12134_8_gram185_run0_eq

private def box12134_8_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram185_run0 0 0 3 10 (-91561698861648) false).map Grid.toRows)
private def box12134_8_gram185_left : Option (Grid 12) := box12134_8_gram185_leftRows.map Grid.ofRows
private theorem box12134_8_gram185_left_eq : splitChild? row12134Orientation.signs box12134_8_gram185_run0 0 0 3 10 (-91561698861648) false = box12134_8_gram185_left := by decide +kernel

private def box12134_8_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram185_run0 0 0 3 10 (-91561698861648) true).map Grid.toRows)
private def box12134_8_gram185_right : Option (Grid 12) := box12134_8_gram185_rightRows.map Grid.ofRows
private theorem box12134_8_gram185_right_eq : splitChild? row12134Orientation.signs box12134_8_gram185_run0 0 0 3 10 (-91561698861648) true = box12134_8_gram185_right := by decide +kernel

private def box12134_8_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram185_left.bind (run row12134Orientation.signs 11 0x90a490a3a073a043403143987081847143a787a3a893))).map Grid.toRows)
private def box12134_8_gram186_run0 : Option (Grid 12) := box12134_8_gram186_run0Rows.map Grid.ofRows
private theorem box12134_8_gram186_run0_eq : (box12134_8_gram185_left.bind (run row12134Orientation.signs 11 0x90a490a3a073a043403143987081847143a787a3a893)) = box12134_8_gram186_run0 := by decide +kernel

private theorem box12134_8_gram186_run : box12134_8_gram185_left.bind (run row12134Orientation.signs 11 0x90a490a3a073a043403143987081847143a787a3a893) = box12134_8_gram186_run0 :=
  box12134_8_gram186_run0_eq

def box12134_8_gram186 : Tree 12 := .close 11 0x90a490a3a073a043403143987081847143a787a3a893
private theorem box12134_8_gram186_checked : box12134_8_gram186.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram185_left = true :=
  Tree.checkToFrom_close_eq box12134_8_gram186_run (by decide +kernel)

private theorem box12134_8_gram187_run : box12134_8_gram185_right.bind (run row12134Orientation.signs 0 0x0) = box12134_8_gram185_right :=
  run_from_zero row12134Orientation.signs 0 box12134_8_gram185_right

private def box12134_8_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram185_right 0 0 9 10 (91561698861648) false).map Grid.toRows)
private def box12134_8_gram187_left : Option (Grid 12) := box12134_8_gram187_leftRows.map Grid.ofRows
private theorem box12134_8_gram187_left_eq : splitChild? row12134Orientation.signs box12134_8_gram185_right 0 0 9 10 (91561698861648) false = box12134_8_gram187_left := by decide +kernel

private def box12134_8_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram185_right 0 0 9 10 (91561698861648) true).map Grid.toRows)
private def box12134_8_gram187_right : Option (Grid 12) := box12134_8_gram187_rightRows.map Grid.ofRows
private theorem box12134_8_gram187_right_eq : splitChild? row12134Orientation.signs box12134_8_gram185_right 0 0 9 10 (91561698861648) true = box12134_8_gram187_right := by decide +kernel

private def box12134_8_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram187_left.bind (run row12134Orientation.signs 2 0x87a3a893))).map Grid.toRows)
private def box12134_8_gram188_run0 : Option (Grid 12) := box12134_8_gram188_run0Rows.map Grid.ofRows
private theorem box12134_8_gram188_run0_eq : (box12134_8_gram187_left.bind (run row12134Orientation.signs 2 0x87a3a893)) = box12134_8_gram188_run0 := by decide +kernel

private theorem box12134_8_gram188_run : box12134_8_gram187_left.bind (run row12134Orientation.signs 2 0x87a3a893) = box12134_8_gram188_run0 :=
  box12134_8_gram188_run0_eq

private def box12134_8_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram188_run0 0 0 3 9 (172447474069130) false).map Grid.toRows)
private def box12134_8_gram188_left : Option (Grid 12) := box12134_8_gram188_leftRows.map Grid.ofRows
private theorem box12134_8_gram188_left_eq : splitChild? row12134Orientation.signs box12134_8_gram188_run0 0 0 3 9 (172447474069130) false = box12134_8_gram188_left := by decide +kernel

private def box12134_8_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram188_run0 0 0 3 9 (172447474069130) true).map Grid.toRows)
private def box12134_8_gram188_right : Option (Grid 12) := box12134_8_gram188_rightRows.map Grid.ofRows
private theorem box12134_8_gram188_right_eq : splitChild? row12134Orientation.signs box12134_8_gram188_run0 0 0 3 9 (172447474069130) true = box12134_8_gram188_right := by decide +kernel

private def box12134_8_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram188_left.bind (run row12134Orientation.signs 10 0xa093a073709190419031403143a9917497a39783))).map Grid.toRows)
private def box12134_8_gram189_run0 : Option (Grid 12) := box12134_8_gram189_run0Rows.map Grid.ofRows
private theorem box12134_8_gram189_run0_eq : (box12134_8_gram188_left.bind (run row12134Orientation.signs 10 0xa093a073709190419031403143a9917497a39783)) = box12134_8_gram189_run0 := by decide +kernel

private theorem box12134_8_gram189_run : box12134_8_gram188_left.bind (run row12134Orientation.signs 10 0xa093a073709190419031403143a9917497a39783) = box12134_8_gram189_run0 :=
  box12134_8_gram189_run0_eq

def box12134_8_gram189 : Tree 12 := .close 10 0xa093a073709190419031403143a9917497a39783
private theorem box12134_8_gram189_checked : box12134_8_gram189.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram188_left = true :=
  Tree.checkToFrom_close_eq box12134_8_gram189_run (by decide +kernel)

private def box12134_8_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram188_right.bind (run row12134Orientation.signs 15 0xa910a197a194917497a390a3a0939783a073708187a3a893819391839031))).map Grid.toRows)
private def box12134_8_gram190_run0 : Option (Grid 12) := box12134_8_gram190_run0Rows.map Grid.ofRows
private theorem box12134_8_gram190_run0_eq : (box12134_8_gram188_right.bind (run row12134Orientation.signs 15 0xa910a197a194917497a390a3a0939783a073708187a3a893819391839031)) = box12134_8_gram190_run0 := by decide +kernel

private theorem box12134_8_gram190_run : box12134_8_gram188_right.bind (run row12134Orientation.signs 15 0xa910a197a194917497a390a3a0939783a073708187a3a893819391839031) = box12134_8_gram190_run0 :=
  box12134_8_gram190_run0_eq

def box12134_8_gram190 : Tree 12 := .close 15 0xa910a197a194917497a390a3a0939783a073708187a3a893819391839031
private theorem box12134_8_gram190_checked : box12134_8_gram190.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram188_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram190_run (by decide +kernel)

def box12134_8_gram188 : Tree 12 := .split 2 0x87a3a893 3 9 (172447474069130) box12134_8_gram189 box12134_8_gram190
private theorem box12134_8_gram188_checked : box12134_8_gram188.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram187_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram188_run box12134_8_gram188_left_eq box12134_8_gram188_right_eq box12134_8_gram189_checked box12134_8_gram190_checked

private def box12134_8_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram187_right.bind (run row12134Orientation.signs 12 0x90a4a0414031439890a3a0737081847143a9a19487a3a893))).map Grid.toRows)
private def box12134_8_gram191_run0 : Option (Grid 12) := box12134_8_gram191_run0Rows.map Grid.ofRows
private theorem box12134_8_gram191_run0_eq : (box12134_8_gram187_right.bind (run row12134Orientation.signs 12 0x90a4a0414031439890a3a0737081847143a9a19487a3a893)) = box12134_8_gram191_run0 := by decide +kernel

private theorem box12134_8_gram191_run : box12134_8_gram187_right.bind (run row12134Orientation.signs 12 0x90a4a0414031439890a3a0737081847143a9a19487a3a893) = box12134_8_gram191_run0 :=
  box12134_8_gram191_run0_eq

def box12134_8_gram191 : Tree 12 := .close 12 0x90a4a0414031439890a3a0737081847143a9a19487a3a893
private theorem box12134_8_gram191_checked : box12134_8_gram191.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram187_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram191_run (by decide +kernel)

def box12134_8_gram187 : Tree 12 := .split 0 0x0 9 10 (91561698861648) box12134_8_gram188 box12134_8_gram191
private theorem box12134_8_gram187_checked : box12134_8_gram187.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram185_right = true :=
  Tree.checkToFrom_split_eq box12134_8_gram187_run box12134_8_gram187_left_eq box12134_8_gram187_right_eq box12134_8_gram188_checked box12134_8_gram191_checked

def box12134_8_gram185 : Tree 12 := .split 2 0x81939183 3 10 (-91561698861648) box12134_8_gram186 box12134_8_gram187
private theorem box12134_8_gram185_checked : box12134_8_gram185.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram184_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram185_run box12134_8_gram185_left_eq box12134_8_gram185_right_eq box12134_8_gram186_checked box12134_8_gram187_checked

private def box12134_8_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram184_right.bind (run row12134Orientation.signs 14 0x4031431040314310403143104031a093708187319031439881939183))).map Grid.toRows)
private def box12134_8_gram192_run0 : Option (Grid 12) := box12134_8_gram192_run0Rows.map Grid.ofRows
private theorem box12134_8_gram192_run0_eq : (box12134_8_gram184_right.bind (run row12134Orientation.signs 14 0x4031431040314310403143104031a093708187319031439881939183)) = box12134_8_gram192_run0 := by decide +kernel

private theorem box12134_8_gram192_run : box12134_8_gram184_right.bind (run row12134Orientation.signs 14 0x4031431040314310403143104031a093708187319031439881939183) = box12134_8_gram192_run0 :=
  box12134_8_gram192_run0_eq

private def box12134_8_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram192_run0 0 0 3 10 (-91561698861648) false).map Grid.toRows)
private def box12134_8_gram192_left : Option (Grid 12) := box12134_8_gram192_leftRows.map Grid.ofRows
private theorem box12134_8_gram192_left_eq : splitChild? row12134Orientation.signs box12134_8_gram192_run0 0 0 3 10 (-91561698861648) false = box12134_8_gram192_left := by decide +kernel

private def box12134_8_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram192_run0 0 0 3 10 (-91561698861648) true).map Grid.toRows)
private def box12134_8_gram192_right : Option (Grid 12) := box12134_8_gram192_rightRows.map Grid.ofRows
private theorem box12134_8_gram192_right_eq : splitChild? row12134Orientation.signs box12134_8_gram192_run0 0 0 3 10 (-91561698861648) true = box12134_8_gram192_right := by decide +kernel

private def box12134_8_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram192_left.bind (run row12134Orientation.signs 10 0xa094a093a07370814081849090a487a390a3a073))).map Grid.toRows)
private def box12134_8_gram193_run0 : Option (Grid 12) := box12134_8_gram193_run0Rows.map Grid.ofRows
private theorem box12134_8_gram193_run0_eq : (box12134_8_gram192_left.bind (run row12134Orientation.signs 10 0xa094a093a07370814081849090a487a390a3a073)) = box12134_8_gram193_run0 := by decide +kernel

private theorem box12134_8_gram193_run : box12134_8_gram192_left.bind (run row12134Orientation.signs 10 0xa094a093a07370814081849090a487a390a3a073) = box12134_8_gram193_run0 :=
  box12134_8_gram193_run0_eq

def box12134_8_gram193 : Tree 12 := .close 10 0xa094a093a07370814081849090a487a390a3a073
private theorem box12134_8_gram193_checked : box12134_8_gram193.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram192_left = true :=
  Tree.checkToFrom_close_eq box12134_8_gram193_run (by decide +kernel)

private def box12134_8_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram192_right.bind (run row12134Orientation.signs 15 0xa91090a4a194a0949174a093978340818741849090a490a3a07340314310))).map Grid.toRows)
private def box12134_8_gram194_run0 : Option (Grid 12) := box12134_8_gram194_run0Rows.map Grid.ofRows
private theorem box12134_8_gram194_run0_eq : (box12134_8_gram192_right.bind (run row12134Orientation.signs 15 0xa91090a4a194a0949174a093978340818741849090a490a3a07340314310)) = box12134_8_gram194_run0 := by decide +kernel

private theorem box12134_8_gram194_run : box12134_8_gram192_right.bind (run row12134Orientation.signs 15 0xa91090a4a194a0949174a093978340818741849090a490a3a07340314310) = box12134_8_gram194_run0 :=
  box12134_8_gram194_run0_eq

def box12134_8_gram194 : Tree 12 := .close 15 0xa91090a4a194a0949174a093978340818741849090a490a3a07340314310
private theorem box12134_8_gram194_checked : box12134_8_gram194.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram192_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram194_run (by decide +kernel)

def box12134_8_gram192 : Tree 12 := .split 14 0x4031431040314310403143104031a093708187319031439881939183 3 10 (-91561698861648) box12134_8_gram193 box12134_8_gram194
private theorem box12134_8_gram192_checked : box12134_8_gram192.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram184_right = true :=
  Tree.checkToFrom_split_eq box12134_8_gram192_run box12134_8_gram192_left_eq box12134_8_gram192_right_eq box12134_8_gram193_checked box12134_8_gram194_checked

def box12134_8_gram184 : Tree 12 := .split 2 0x84b9b4a9 3 9 (184002584813056) box12134_8_gram185 box12134_8_gram192
private theorem box12134_8_gram184_checked : box12134_8_gram184.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram178_right = true :=
  Tree.checkToFrom_split_eq box12134_8_gram184_run box12134_8_gram184_left_eq box12134_8_gram184_right_eq box12134_8_gram185_checked box12134_8_gram192_checked

def box12134_8_gram178 : Tree 12 := .split 0 0x0 9 10 (68451477373796) box12134_8_gram179 box12134_8_gram184
private theorem box12134_8_gram178_checked : box12134_8_gram178.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram177_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram178_run box12134_8_gram178_left_eq box12134_8_gram178_right_eq box12134_8_gram179_checked box12134_8_gram184_checked

private theorem box12134_8_gram195_run : box12134_8_gram177_right.bind (run row12134Orientation.signs 0 0x0) = box12134_8_gram177_right :=
  run_from_zero row12134Orientation.signs 0 box12134_8_gram177_right

private def box12134_8_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram177_right 0 0 9 10 (68451477373796) false).map Grid.toRows)
private def box12134_8_gram195_left : Option (Grid 12) := box12134_8_gram195_leftRows.map Grid.ofRows
private theorem box12134_8_gram195_left_eq : splitChild? row12134Orientation.signs box12134_8_gram177_right 0 0 9 10 (68451477373796) false = box12134_8_gram195_left := by decide +kernel

private def box12134_8_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram177_right 0 0 9 10 (68451477373796) true).map Grid.toRows)
private def box12134_8_gram195_right : Option (Grid 12) := box12134_8_gram195_rightRows.map Grid.ofRows
private theorem box12134_8_gram195_right_eq : splitChild? row12134Orientation.signs box12134_8_gram177_right 0 0 9 10 (68451477373796) true = box12134_8_gram195_right := by decide +kernel

private def box12134_8_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram195_left.bind (run row12134Orientation.signs 12 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a997a487a3a893))).map Grid.toRows)
private def box12134_8_gram196_run0 : Option (Grid 12) := box12134_8_gram196_run0Rows.map Grid.ofRows
private theorem box12134_8_gram196_run0_eq : (box12134_8_gram195_left.bind (run row12134Orientation.signs 12 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a997a487a3a893)) = box12134_8_gram196_run0 := by decide +kernel

private theorem box12134_8_gram196_run : box12134_8_gram195_left.bind (run row12134Orientation.signs 12 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a997a487a3a893) = box12134_8_gram196_run0 :=
  box12134_8_gram196_run0_eq

private def box12134_8_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram196_run0 0 0 3 9 (184002584813056) false).map Grid.toRows)
private def box12134_8_gram196_left : Option (Grid 12) := box12134_8_gram196_leftRows.map Grid.ofRows
private theorem box12134_8_gram196_left_eq : splitChild? row12134Orientation.signs box12134_8_gram196_run0 0 0 3 9 (184002584813056) false = box12134_8_gram196_left := by decide +kernel

private def box12134_8_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram196_run0 0 0 3 9 (184002584813056) true).map Grid.toRows)
private def box12134_8_gram196_right : Option (Grid 12) := box12134_8_gram196_rightRows.map Grid.ofRows
private theorem box12134_8_gram196_right_eq : splitChild? row12134Orientation.signs box12134_8_gram196_run0 0 0 3 9 (184002584813056) true = box12134_8_gram196_right := by decide +kernel

private def box12134_8_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram196_left.bind (run row12134Orientation.signs 12 0x304143a943bab3a9b3944391b4a943a9a9b4917497839183))).map Grid.toRows)
private def box12134_8_gram197_run0 : Option (Grid 12) := box12134_8_gram197_run0Rows.map Grid.ofRows
private theorem box12134_8_gram197_run0_eq : (box12134_8_gram196_left.bind (run row12134Orientation.signs 12 0x304143a943bab3a9b3944391b4a943a9a9b4917497839183)) = box12134_8_gram197_run0 := by decide +kernel

private theorem box12134_8_gram197_run : box12134_8_gram196_left.bind (run row12134Orientation.signs 12 0x304143a943bab3a9b3944391b4a943a9a9b4917497839183) = box12134_8_gram197_run0 :=
  box12134_8_gram197_run0_eq

def box12134_8_gram197 : Tree 12 := .close 12 0x304143a943bab3a9b3944391b4a943a9a9b4917497839183
private theorem box12134_8_gram197_checked : box12134_8_gram197.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram196_left = true :=
  Tree.checkToFrom_close_eq box12134_8_gram197_run (by decide +kernel)

private def box12134_8_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram196_right.bind (run row12134Orientation.signs 15 0x91a7a197a194978397a187919741a9b4a1949174978387a3a89381939183))).map Grid.toRows)
private def box12134_8_gram198_run0 : Option (Grid 12) := box12134_8_gram198_run0Rows.map Grid.ofRows
private theorem box12134_8_gram198_run0_eq : (box12134_8_gram196_right.bind (run row12134Orientation.signs 15 0x91a7a197a194978397a187919741a9b4a1949174978387a3a89381939183)) = box12134_8_gram198_run0 := by decide +kernel

private theorem box12134_8_gram198_run : box12134_8_gram196_right.bind (run row12134Orientation.signs 15 0x91a7a197a194978397a187919741a9b4a1949174978387a3a89381939183) = box12134_8_gram198_run0 :=
  box12134_8_gram198_run0_eq

def box12134_8_gram198 : Tree 12 := .close 15 0x91a7a197a194978397a187919741a9b4a1949174978387a3a89381939183
private theorem box12134_8_gram198_checked : box12134_8_gram198.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram196_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram198_run (by decide +kernel)

def box12134_8_gram196 : Tree 12 := .split 12 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a997a487a3a893 3 9 (184002584813056) box12134_8_gram197 box12134_8_gram198
private theorem box12134_8_gram196_checked : box12134_8_gram196.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram195_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram196_run box12134_8_gram196_left_eq box12134_8_gram196_right_eq box12134_8_gram197_checked box12134_8_gram198_checked

private def box12134_8_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram195_right.bind (run row12134Orientation.signs 2 0x84b9b4a9))).map Grid.toRows)
private def box12134_8_gram199_run0 : Option (Grid 12) := box12134_8_gram199_run0Rows.map Grid.ofRows
private theorem box12134_8_gram199_run0_eq : (box12134_8_gram195_right.bind (run row12134Orientation.signs 2 0x84b9b4a9)) = box12134_8_gram199_run0 := by decide +kernel

private theorem box12134_8_gram199_run : box12134_8_gram195_right.bind (run row12134Orientation.signs 2 0x84b9b4a9) = box12134_8_gram199_run0 :=
  box12134_8_gram199_run0_eq

private def box12134_8_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram199_run0 0 0 3 9 (184002584813056) false).map Grid.toRows)
private def box12134_8_gram199_left : Option (Grid 12) := box12134_8_gram199_leftRows.map Grid.ofRows
private theorem box12134_8_gram199_left_eq : splitChild? row12134Orientation.signs box12134_8_gram199_run0 0 0 3 9 (184002584813056) false = box12134_8_gram199_left := by decide +kernel

private def box12134_8_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram199_run0 0 0 3 9 (184002584813056) true).map Grid.toRows)
private def box12134_8_gram199_right : Option (Grid 12) := box12134_8_gram199_rightRows.map Grid.ofRows
private theorem box12134_8_gram199_right_eq : splitChild? row12134Orientation.signs box12134_8_gram199_run0 0 0 3 9 (184002584813056) true = box12134_8_gram199_right := by decide +kernel

private def box12134_8_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram199_left.bind (run row12134Orientation.signs 1 0x9183))).map Grid.toRows)
private def box12134_8_gram200_run0 : Option (Grid 12) := box12134_8_gram200_run0Rows.map Grid.ofRows
private theorem box12134_8_gram200_run0_eq : (box12134_8_gram199_left.bind (run row12134Orientation.signs 1 0x9183)) = box12134_8_gram200_run0 := by decide +kernel

private theorem box12134_8_gram200_run : box12134_8_gram199_left.bind (run row12134Orientation.signs 1 0x9183) = box12134_8_gram200_run0 :=
  box12134_8_gram200_run0_eq

private def box12134_8_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram200_run0 0 0 3 10 (-45341255885944) false).map Grid.toRows)
private def box12134_8_gram200_left : Option (Grid 12) := box12134_8_gram200_leftRows.map Grid.ofRows
private theorem box12134_8_gram200_left_eq : splitChild? row12134Orientation.signs box12134_8_gram200_run0 0 0 3 10 (-45341255885944) false = box12134_8_gram200_left := by decide +kernel

private def box12134_8_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram200_run0 0 0 3 10 (-45341255885944) true).map Grid.toRows)
private def box12134_8_gram200_right : Option (Grid 12) := box12134_8_gram200_rightRows.map Grid.ofRows
private theorem box12134_8_gram200_right_eq : splitChild? row12134Orientation.signs box12134_8_gram200_run0 0 0 3 10 (-45341255885944) true = box12134_8_gram200_right := by decide +kernel

private theorem box12134_8_gram201_run : box12134_8_gram200_left.bind (run row12134Orientation.signs 0 0x0) = box12134_8_gram200_left :=
  run_from_zero row12134Orientation.signs 0 box12134_8_gram200_left

private def box12134_8_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram200_left 0 0 9 10 (91561698861648) false).map Grid.toRows)
private def box12134_8_gram201_left : Option (Grid 12) := box12134_8_gram201_leftRows.map Grid.ofRows
private theorem box12134_8_gram201_left_eq : splitChild? row12134Orientation.signs box12134_8_gram200_left 0 0 9 10 (91561698861648) false = box12134_8_gram201_left := by decide +kernel

private def box12134_8_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram200_left 0 0 9 10 (91561698861648) true).map Grid.toRows)
private def box12134_8_gram201_right : Option (Grid 12) := box12134_8_gram201_rightRows.map Grid.ofRows
private theorem box12134_8_gram201_right_eq : splitChild? row12134Orientation.signs box12134_8_gram200_left 0 0 9 10 (91561698861648) true = box12134_8_gram201_right := by decide +kernel

private def box12134_8_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram201_left.bind (run row12134Orientation.signs 2 0x87a3a893))).map Grid.toRows)
private def box12134_8_gram202_run0 : Option (Grid 12) := box12134_8_gram202_run0Rows.map Grid.ofRows
private theorem box12134_8_gram202_run0_eq : (box12134_8_gram201_left.bind (run row12134Orientation.signs 2 0x87a3a893)) = box12134_8_gram202_run0 := by decide +kernel

private theorem box12134_8_gram202_run : box12134_8_gram201_left.bind (run row12134Orientation.signs 2 0x87a3a893) = box12134_8_gram202_run0 :=
  box12134_8_gram202_run0_eq

private def box12134_8_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram202_run0 0 0 3 9 (172447474069130) false).map Grid.toRows)
private def box12134_8_gram202_left : Option (Grid 12) := box12134_8_gram202_leftRows.map Grid.ofRows
private theorem box12134_8_gram202_left_eq : splitChild? row12134Orientation.signs box12134_8_gram202_run0 0 0 3 9 (172447474069130) false = box12134_8_gram202_left := by decide +kernel

private def box12134_8_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram202_run0 0 0 3 9 (172447474069130) true).map Grid.toRows)
private def box12134_8_gram202_right : Option (Grid 12) := box12134_8_gram202_rightRows.map Grid.ofRows
private theorem box12134_8_gram202_right_eq : splitChild? row12134Orientation.signs box12134_8_gram202_run0 0 0 3 9 (172447474069130) true = box12134_8_gram202_right := by decide +kernel

private def box12134_8_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram202_left.bind (run row12134Orientation.signs 5 0x304143a9439191749783))).map Grid.toRows)
private def box12134_8_gram203_run0 : Option (Grid 12) := box12134_8_gram203_run0Rows.map Grid.ofRows
private theorem box12134_8_gram203_run0_eq : (box12134_8_gram202_left.bind (run row12134Orientation.signs 5 0x304143a9439191749783)) = box12134_8_gram203_run0 := by decide +kernel

private theorem box12134_8_gram203_run : box12134_8_gram202_left.bind (run row12134Orientation.signs 5 0x304143a9439191749783) = box12134_8_gram203_run0 :=
  box12134_8_gram203_run0_eq

def box12134_8_gram203 : Tree 12 := .close 5 0x304143a9439191749783
private theorem box12134_8_gram203_checked : box12134_8_gram203.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram202_left = true :=
  Tree.checkToFrom_close_eq box12134_8_gram203_run (by decide +kernel)

private def box12134_8_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram202_right.bind (run row12134Orientation.signs 14 0xa91091a7a197a19490a3a0939173a073709197319031917497a39783))).map Grid.toRows)
private def box12134_8_gram204_run0 : Option (Grid 12) := box12134_8_gram204_run0Rows.map Grid.ofRows
private theorem box12134_8_gram204_run0_eq : (box12134_8_gram202_right.bind (run row12134Orientation.signs 14 0xa91091a7a197a19490a3a0939173a073709197319031917497a39783)) = box12134_8_gram204_run0 := by decide +kernel

private theorem box12134_8_gram204_run : box12134_8_gram202_right.bind (run row12134Orientation.signs 14 0xa91091a7a197a19490a3a0939173a073709197319031917497a39783) = box12134_8_gram204_run0 :=
  box12134_8_gram204_run0_eq

def box12134_8_gram204 : Tree 12 := .close 14 0xa91091a7a197a19490a3a0939173a073709197319031917497a39783
private theorem box12134_8_gram204_checked : box12134_8_gram204.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram202_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram204_run (by decide +kernel)

def box12134_8_gram202 : Tree 12 := .split 2 0x87a3a893 3 9 (172447474069130) box12134_8_gram203 box12134_8_gram204
private theorem box12134_8_gram202_checked : box12134_8_gram202.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram201_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram202_run box12134_8_gram202_left_eq box12134_8_gram202_right_eq box12134_8_gram203_checked box12134_8_gram204_checked

private theorem box12134_8_gram205_run : box12134_8_gram201_right.bind (run row12134Orientation.signs 0 0x0) = box12134_8_gram201_right :=
  run_from_zero row12134Orientation.signs 0 box12134_8_gram201_right

private def box12134_8_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram201_right 0 0 3 9 (172447474069130) false).map Grid.toRows)
private def box12134_8_gram205_left : Option (Grid 12) := box12134_8_gram205_leftRows.map Grid.ofRows
private theorem box12134_8_gram205_left_eq : splitChild? row12134Orientation.signs box12134_8_gram201_right 0 0 3 9 (172447474069130) false = box12134_8_gram205_left := by decide +kernel

private def box12134_8_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram201_right 0 0 3 9 (172447474069130) true).map Grid.toRows)
private def box12134_8_gram205_right : Option (Grid 12) := box12134_8_gram205_rightRows.map Grid.ofRows
private theorem box12134_8_gram205_right_eq : splitChild? row12134Orientation.signs box12134_8_gram201_right 0 0 3 9 (172447474069130) true = box12134_8_gram205_right := by decide +kernel

private def box12134_8_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram205_left.bind (run row12134Orientation.signs 2 0x304143a9))).map Grid.toRows)
private def box12134_8_gram206_run0 : Option (Grid 12) := box12134_8_gram206_run0Rows.map Grid.ofRows
private theorem box12134_8_gram206_run0_eq : (box12134_8_gram205_left.bind (run row12134Orientation.signs 2 0x304143a9)) = box12134_8_gram206_run0 := by decide +kernel

private theorem box12134_8_gram206_run : box12134_8_gram205_left.bind (run row12134Orientation.signs 2 0x304143a9) = box12134_8_gram206_run0 :=
  box12134_8_gram206_run0_eq

def box12134_8_gram206 : Tree 12 := .close 2 0x304143a9
private theorem box12134_8_gram206_checked : box12134_8_gram206.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram205_left = true :=
  Tree.checkToFrom_close_eq box12134_8_gram206_run (by decide +kernel)

private def box12134_8_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram205_right.bind (run row12134Orientation.signs 13 0x91a7a19497a39783879191749783974197a387a3a89381939183))).map Grid.toRows)
private def box12134_8_gram207_run0 : Option (Grid 12) := box12134_8_gram207_run0Rows.map Grid.ofRows
private theorem box12134_8_gram207_run0_eq : (box12134_8_gram205_right.bind (run row12134Orientation.signs 13 0x91a7a19497a39783879191749783974197a387a3a89381939183)) = box12134_8_gram207_run0 := by decide +kernel

private theorem box12134_8_gram207_run : box12134_8_gram205_right.bind (run row12134Orientation.signs 13 0x91a7a19497a39783879191749783974197a387a3a89381939183) = box12134_8_gram207_run0 :=
  box12134_8_gram207_run0_eq

def box12134_8_gram207 : Tree 12 := .close 13 0x91a7a19497a39783879191749783974197a387a3a89381939183
private theorem box12134_8_gram207_checked : box12134_8_gram207.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram205_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram207_run (by decide +kernel)

def box12134_8_gram205 : Tree 12 := .split 0 0x0 3 9 (172447474069130) box12134_8_gram206 box12134_8_gram207
private theorem box12134_8_gram205_checked : box12134_8_gram205.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram201_right = true :=
  Tree.checkToFrom_split_eq box12134_8_gram205_run box12134_8_gram205_left_eq box12134_8_gram205_right_eq box12134_8_gram206_checked box12134_8_gram207_checked

def box12134_8_gram201 : Tree 12 := .split 0 0x0 9 10 (91561698861648) box12134_8_gram202 box12134_8_gram205
private theorem box12134_8_gram201_checked : box12134_8_gram201.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram200_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram201_run box12134_8_gram201_left_eq box12134_8_gram201_right_eq box12134_8_gram202_checked box12134_8_gram205_checked

private def box12134_8_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram200_right.bind (run row12134Orientation.signs 19 0x807440a38493a07370434310a094904140314310403143a9a093439190319174978397a387a3))).map Grid.toRows)
private def box12134_8_gram208_run0 : Option (Grid 12) := box12134_8_gram208_run0Rows.map Grid.ofRows
private theorem box12134_8_gram208_run0_eq : (box12134_8_gram200_right.bind (run row12134Orientation.signs 19 0x807440a38493a07370434310a094904140314310403143a9a093439190319174978397a387a3)) = box12134_8_gram208_run0 := by decide +kernel

private theorem box12134_8_gram208_run : box12134_8_gram200_right.bind (run row12134Orientation.signs 19 0x807440a38493a07370434310a094904140314310403143a9a093439190319174978397a387a3) = box12134_8_gram208_run0 :=
  box12134_8_gram208_run0_eq

def box12134_8_gram208 : Tree 12 := .close 19 0x807440a38493a07370434310a094904140314310403143a9a093439190319174978397a387a3
private theorem box12134_8_gram208_checked : box12134_8_gram208.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram200_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram208_run (by decide +kernel)

def box12134_8_gram200 : Tree 12 := .split 1 0x9183 3 10 (-45341255885944) box12134_8_gram201 box12134_8_gram208
private theorem box12134_8_gram200_checked : box12134_8_gram200.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram199_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram200_run box12134_8_gram200_left_eq box12134_8_gram200_right_eq box12134_8_gram201_checked box12134_8_gram208_checked

private def box12134_8_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram199_right.bind (run row12134Orientation.signs 12 0x403143104031431040314310708140314398a19481939183))).map Grid.toRows)
private def box12134_8_gram209_run0 : Option (Grid 12) := box12134_8_gram209_run0Rows.map Grid.ofRows
private theorem box12134_8_gram209_run0_eq : (box12134_8_gram199_right.bind (run row12134Orientation.signs 12 0x403143104031431040314310708140314398a19481939183)) = box12134_8_gram209_run0 := by decide +kernel

private theorem box12134_8_gram209_run : box12134_8_gram199_right.bind (run row12134Orientation.signs 12 0x403143104031431040314310708140314398a19481939183) = box12134_8_gram209_run0 :=
  box12134_8_gram209_run0_eq

private def box12134_8_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram209_run0 0 0 3 10 (-45341255885944) false).map Grid.toRows)
private def box12134_8_gram209_left : Option (Grid 12) := box12134_8_gram209_leftRows.map Grid.ofRows
private theorem box12134_8_gram209_left_eq : splitChild? row12134Orientation.signs box12134_8_gram209_run0 0 0 3 10 (-45341255885944) false = box12134_8_gram209_left := by decide +kernel

private def box12134_8_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_8_gram209_run0 0 0 3 10 (-45341255885944) true).map Grid.toRows)
private def box12134_8_gram209_right : Option (Grid 12) := box12134_8_gram209_rightRows.map Grid.ofRows
private theorem box12134_8_gram209_right_eq : splitChild? row12134Orientation.signs box12134_8_gram209_run0 0 0 3 10 (-45341255885944) true = box12134_8_gram209_right := by decide +kernel

private def box12134_8_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram209_left.bind (run row12134Orientation.signs 21 0x30a1a130a094a0934081849090a4403143104398a07370814081849090a487a390a3a073a04140314310))).map Grid.toRows)
private def box12134_8_gram210_run0 : Option (Grid 12) := box12134_8_gram210_run0Rows.map Grid.ofRows
private theorem box12134_8_gram210_run0_eq : (box12134_8_gram209_left.bind (run row12134Orientation.signs 21 0x30a1a130a094a0934081849090a4403143104398a07370814081849090a487a390a3a073a04140314310)) = box12134_8_gram210_run0 := by decide +kernel

private theorem box12134_8_gram210_run : box12134_8_gram209_left.bind (run row12134Orientation.signs 21 0x30a1a130a094a0934081849090a4403143104398a07370814081849090a487a390a3a073a04140314310) = box12134_8_gram210_run0 :=
  box12134_8_gram210_run0_eq

def box12134_8_gram210 : Tree 12 := .close 21 0x30a1a130a094a0934081849090a4403143104398a07370814081849090a487a390a3a073a04140314310
private theorem box12134_8_gram210_checked : box12134_8_gram210.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram209_left = true :=
  Tree.checkToFrom_close_eq box12134_8_gram210_run (by decide +kernel)

private def box12134_8_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_8_gram209_right.bind (run row12134Orientation.signs 14 0xa320a043a03140314310a094a0419031403143919174978387a3a893))).map Grid.toRows)
private def box12134_8_gram211_run0 : Option (Grid 12) := box12134_8_gram211_run0Rows.map Grid.ofRows
private theorem box12134_8_gram211_run0_eq : (box12134_8_gram209_right.bind (run row12134Orientation.signs 14 0xa320a043a03140314310a094a0419031403143919174978387a3a893)) = box12134_8_gram211_run0 := by decide +kernel

private theorem box12134_8_gram211_run : box12134_8_gram209_right.bind (run row12134Orientation.signs 14 0xa320a043a03140314310a094a0419031403143919174978387a3a893) = box12134_8_gram211_run0 :=
  box12134_8_gram211_run0_eq

def box12134_8_gram211 : Tree 12 := .close 14 0xa320a043a03140314310a094a0419031403143919174978387a3a893
private theorem box12134_8_gram211_checked : box12134_8_gram211.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram209_right = true :=
  Tree.checkToFrom_close_eq box12134_8_gram211_run (by decide +kernel)

def box12134_8_gram209 : Tree 12 := .split 12 0x403143104031431040314310708140314398a19481939183 3 10 (-45341255885944) box12134_8_gram210 box12134_8_gram211
private theorem box12134_8_gram209_checked : box12134_8_gram209.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram199_right = true :=
  Tree.checkToFrom_split_eq box12134_8_gram209_run box12134_8_gram209_left_eq box12134_8_gram209_right_eq box12134_8_gram210_checked box12134_8_gram211_checked

def box12134_8_gram199 : Tree 12 := .split 2 0x84b9b4a9 3 9 (184002584813056) box12134_8_gram200 box12134_8_gram209
private theorem box12134_8_gram199_checked : box12134_8_gram199.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram195_right = true :=
  Tree.checkToFrom_split_eq box12134_8_gram199_run box12134_8_gram199_left_eq box12134_8_gram199_right_eq box12134_8_gram200_checked box12134_8_gram209_checked

def box12134_8_gram195 : Tree 12 := .split 0 0x0 9 10 (68451477373796) box12134_8_gram196 box12134_8_gram199
private theorem box12134_8_gram195_checked : box12134_8_gram195.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram177_right = true :=
  Tree.checkToFrom_split_eq box12134_8_gram195_run box12134_8_gram195_left_eq box12134_8_gram195_right_eq box12134_8_gram196_checked box12134_8_gram199_checked

def box12134_8_gram177 : Tree 12 := .split 0 0x0 3 10 (-68451477373796) box12134_8_gram178 box12134_8_gram195
private theorem box12134_8_gram177_checked : box12134_8_gram177.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram145_right = true :=
  Tree.checkToFrom_split_eq box12134_8_gram177_run box12134_8_gram177_left_eq box12134_8_gram177_right_eq box12134_8_gram178_checked box12134_8_gram195_checked

def box12134_8_gram145 : Tree 12 := .split 0 0x0 3 9 (160892363325204) box12134_8_gram146 box12134_8_gram177
theorem box12134_8_gram145_checked : box12134_8_gram145.checkToFrom row12134Orientation.signs (fun _ => false) box12134_8_gram144_left = true :=
  Tree.checkToFrom_split_eq box12134_8_gram145_run box12134_8_gram145_left_eq box12134_8_gram145_right_eq box12134_8_gram146_checked box12134_8_gram177_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
