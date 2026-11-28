module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box02.Bounds

/-! # Gram checks for row 12134 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12134_2_gram37_run : box12134_2_gram1_right.bind (run row12134Orientation.signs 0 0x0) = box12134_2_gram1_right :=
  run_from_zero row12134Orientation.signs 0 box12134_2_gram1_right

private def box12134_2_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram1_right 0 0 9 10 (110324860391599) false).map Grid.toRows)
private def box12134_2_gram37_left : Option (Grid 12) := box12134_2_gram37_leftRows.map Grid.ofRows
private theorem box12134_2_gram37_left_eq : splitChild? row12134Orientation.signs box12134_2_gram1_right 0 0 9 10 (110324860391599) false = box12134_2_gram37_left := by decide +kernel

private def box12134_2_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram1_right 0 0 9 10 (110324860391599) true).map Grid.toRows)
private def box12134_2_gram37_right : Option (Grid 12) := box12134_2_gram37_rightRows.map Grid.ofRows
private theorem box12134_2_gram37_right_eq : splitChild? row12134Orientation.signs box12134_2_gram1_right 0 0 9 10 (110324860391599) true = box12134_2_gram37_right := by decide +kernel

private def box12134_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram37_left.bind (run row12134Orientation.signs 2 0xb4a997a4))).map Grid.toRows)
private def box12134_2_gram38_run0 : Option (Grid 12) := box12134_2_gram38_run0Rows.map Grid.ofRows
private theorem box12134_2_gram38_run0_eq : (box12134_2_gram37_left.bind (run row12134Orientation.signs 2 0xb4a997a4)) = box12134_2_gram38_run0 := by decide +kernel

private theorem box12134_2_gram38_run : box12134_2_gram37_left.bind (run row12134Orientation.signs 2 0xb4a997a4) = box12134_2_gram38_run0 :=
  box12134_2_gram38_run0_eq

private def box12134_2_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram38_run0 0 0 3 9 (63039195157742) false).map Grid.toRows)
private def box12134_2_gram38_left : Option (Grid 12) := box12134_2_gram38_leftRows.map Grid.ofRows
private theorem box12134_2_gram38_left_eq : splitChild? row12134Orientation.signs box12134_2_gram38_run0 0 0 3 9 (63039195157742) false = box12134_2_gram38_left := by decide +kernel

private def box12134_2_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram38_run0 0 0 3 9 (63039195157742) true).map Grid.toRows)
private def box12134_2_gram38_right : Option (Grid 12) := box12134_2_gram38_rightRows.map Grid.ofRows
private theorem box12134_2_gram38_right_eq : splitChild? row12134Orientation.signs box12134_2_gram38_run0 0 0 3 9 (63039195157742) true = box12134_2_gram38_right := by decide +kernel

private theorem box12134_2_gram39_run : box12134_2_gram38_left.bind (run row12134Orientation.signs 0 0x0) = box12134_2_gram38_left :=
  run_from_zero row12134Orientation.signs 0 box12134_2_gram38_left

private def box12134_2_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram38_left 0 0 3 10 (-63039195157743) false).map Grid.toRows)
private def box12134_2_gram39_left : Option (Grid 12) := box12134_2_gram39_leftRows.map Grid.ofRows
private theorem box12134_2_gram39_left_eq : splitChild? row12134Orientation.signs box12134_2_gram38_left 0 0 3 10 (-63039195157743) false = box12134_2_gram39_left := by decide +kernel

private def box12134_2_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram38_left 0 0 3 10 (-63039195157743) true).map Grid.toRows)
private def box12134_2_gram39_right : Option (Grid 12) := box12134_2_gram39_rightRows.map Grid.ofRows
private theorem box12134_2_gram39_right_eq : splitChild? row12134Orientation.signs box12134_2_gram38_left 0 0 3 10 (-63039195157743) true = box12134_2_gram39_right := by decide +kernel

private def box12134_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram39_left.bind (run row12134Orientation.signs 8 0x403143109783403143b9b3a787a3a893))).map Grid.toRows)
private def box12134_2_gram40_run0 : Option (Grid 12) := box12134_2_gram40_run0Rows.map Grid.ofRows
private theorem box12134_2_gram40_run0_eq : (box12134_2_gram39_left.bind (run row12134Orientation.signs 8 0x403143109783403143b9b3a787a3a893)) = box12134_2_gram40_run0 := by decide +kernel

private theorem box12134_2_gram40_run : box12134_2_gram39_left.bind (run row12134Orientation.signs 8 0x403143109783403143b9b3a787a3a893) = box12134_2_gram40_run0 :=
  box12134_2_gram40_run0_eq

private def box12134_2_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram40_run0 0 0 9 10 (63039195157742) false).map Grid.toRows)
private def box12134_2_gram40_left : Option (Grid 12) := box12134_2_gram40_leftRows.map Grid.ofRows
private theorem box12134_2_gram40_left_eq : splitChild? row12134Orientation.signs box12134_2_gram40_run0 0 0 9 10 (63039195157742) false = box12134_2_gram40_left := by decide +kernel

private def box12134_2_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram40_run0 0 0 9 10 (63039195157742) true).map Grid.toRows)
private def box12134_2_gram40_right : Option (Grid 12) := box12134_2_gram40_rightRows.map Grid.ofRows
private theorem box12134_2_gram40_right_eq : splitChild? row12134Orientation.signs box12134_2_gram40_run0 0 0 9 10 (63039195157742) true = box12134_2_gram40_right := by decide +kernel

private def box12134_2_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram40_left.bind (run row12134Orientation.signs 15 0x304143baa3b9b3a9b3a7b765a9b4b7a975a9b4a9a9b4b39497a3b4a997a4))).map Grid.toRows)
private def box12134_2_gram41_run0 : Option (Grid 12) := box12134_2_gram41_run0Rows.map Grid.ofRows
private theorem box12134_2_gram41_run0_eq : (box12134_2_gram40_left.bind (run row12134Orientation.signs 15 0x304143baa3b9b3a9b3a7b765a9b4b7a975a9b4a9a9b4b39497a3b4a997a4)) = box12134_2_gram41_run0 := by decide +kernel

private theorem box12134_2_gram41_run : box12134_2_gram40_left.bind (run row12134Orientation.signs 15 0x304143baa3b9b3a9b3a7b765a9b4b7a975a9b4a9a9b4b39497a3b4a997a4) = box12134_2_gram41_run0 :=
  box12134_2_gram41_run0_eq

def box12134_2_gram41 : Tree 12 := .close 15 0x304143baa3b9b3a9b3a7b765a9b4b7a975a9b4a9a9b4b39497a3b4a997a4
private theorem box12134_2_gram41_checked : box12134_2_gram41.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram40_left = true :=
  Tree.checkToFrom_close_eq box12134_2_gram41_run (by decide +kernel)

private def box12134_2_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram40_right.bind (run row12134Orientation.signs 16 0xb3a7b794b49397838740431093ba84b9a3b9b3a9b39487a3a893849340314310))).map Grid.toRows)
private def box12134_2_gram42_run0 : Option (Grid 12) := box12134_2_gram42_run0Rows.map Grid.ofRows
private theorem box12134_2_gram42_run0_eq : (box12134_2_gram40_right.bind (run row12134Orientation.signs 16 0xb3a7b794b49397838740431093ba84b9a3b9b3a9b39487a3a893849340314310)) = box12134_2_gram42_run0 := by decide +kernel

private theorem box12134_2_gram42_run : box12134_2_gram40_right.bind (run row12134Orientation.signs 16 0xb3a7b794b49397838740431093ba84b9a3b9b3a9b39487a3a893849340314310) = box12134_2_gram42_run0 :=
  box12134_2_gram42_run0_eq

def box12134_2_gram42 : Tree 12 := .close 16 0xb3a7b794b49397838740431093ba84b9a3b9b3a9b39487a3a893849340314310
private theorem box12134_2_gram42_checked : box12134_2_gram42.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram40_right = true :=
  Tree.checkToFrom_close_eq box12134_2_gram42_run (by decide +kernel)

def box12134_2_gram40 : Tree 12 := .split 8 0x403143109783403143b9b3a787a3a893 9 10 (63039195157742) box12134_2_gram41 box12134_2_gram42
private theorem box12134_2_gram40_checked : box12134_2_gram40.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram39_left = true :=
  Tree.checkToFrom_split_eq box12134_2_gram40_run box12134_2_gram40_left_eq box12134_2_gram40_right_eq box12134_2_gram41_checked box12134_2_gram42_checked

private def box12134_2_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram39_right.bind (run row12134Orientation.signs 10 0x43bab3944310403143bab3944310403143b9b3a7))).map Grid.toRows)
private def box12134_2_gram43_run0 : Option (Grid 12) := box12134_2_gram43_run0Rows.map Grid.ofRows
private theorem box12134_2_gram43_run0_eq : (box12134_2_gram39_right.bind (run row12134Orientation.signs 10 0x43bab3944310403143bab3944310403143b9b3a7)) = box12134_2_gram43_run0 := by decide +kernel

private theorem box12134_2_gram43_run : box12134_2_gram39_right.bind (run row12134Orientation.signs 10 0x43bab3944310403143bab3944310403143b9b3a7) = box12134_2_gram43_run0 :=
  box12134_2_gram43_run0_eq

private def box12134_2_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram43_run0 0 0 9 10 (63039195157742) false).map Grid.toRows)
private def box12134_2_gram43_left : Option (Grid 12) := box12134_2_gram43_leftRows.map Grid.ofRows
private theorem box12134_2_gram43_left_eq : splitChild? row12134Orientation.signs box12134_2_gram43_run0 0 0 9 10 (63039195157742) false = box12134_2_gram43_left := by decide +kernel

private def box12134_2_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram43_run0 0 0 9 10 (63039195157742) true).map Grid.toRows)
private def box12134_2_gram43_right : Option (Grid 12) := box12134_2_gram43_rightRows.map Grid.ofRows
private theorem box12134_2_gram43_right_eq : splitChild? row12134Orientation.signs box12134_2_gram43_run0 0 0 9 10 (63039195157742) true = box12134_2_gram43_right := by decide +kernel

private def box12134_2_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram43_left.bind (run row12134Orientation.signs 32 0x43baa3b94398b3a7a385a9b4a894b7a384b9b4a953a995b8b398a9b4b89484939580431084b9b4a9a9b4b894904390314031431084b9b4a95398b8a3849391434031))).map Grid.toRows)
private def box12134_2_gram44_run0 : Option (Grid 12) := box12134_2_gram44_run0Rows.map Grid.ofRows
private theorem box12134_2_gram44_run0_eq : (box12134_2_gram43_left.bind (run row12134Orientation.signs 32 0x43baa3b94398b3a7a385a9b4a894b7a384b9b4a953a995b8b398a9b4b89484939580431084b9b4a9a9b4b894904390314031431084b9b4a95398b8a3849391434031)) = box12134_2_gram44_run0 := by decide +kernel

private def box12134_2_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram44_run0.bind (run row12134Orientation.signs 1 0x43ba))).map Grid.toRows)
private def box12134_2_gram44_run32 : Option (Grid 12) := box12134_2_gram44_run32Rows.map Grid.ofRows
private theorem box12134_2_gram44_run32_eq : (box12134_2_gram44_run0.bind (run row12134Orientation.signs 1 0x43ba)) = box12134_2_gram44_run32 := by decide +kernel

private theorem box12134_2_gram44_run : box12134_2_gram43_left.bind (run row12134Orientation.signs 33 0x43baa3b94398b3a7a385a9b4a894b7a384b9b4a953a995b8b398a9b4b89484939580431084b9b4a9a9b4b894904390314031431084b9b4a95398b8a3849391434031) = box12134_2_gram44_run32 :=
  run_from_eq row12134Orientation.signs 32 1 0x43baa3b94398b3a7a385a9b4a894b7a384b9b4a953a995b8b398a9b4b89484939580431084b9b4a9a9b4b894904390314031431084b9b4a95398b8a3849391434031 box12134_2_gram44_run0_eq (box12134_2_gram44_run32_eq)

def box12134_2_gram44 : Tree 12 := .close 33 0x43baa3b94398b3a7a385a9b4a894b7a384b9b4a953a995b8b398a9b4b89484939580431084b9b4a9a9b4b894904390314031431084b9b4a95398b8a3849391434031
private theorem box12134_2_gram44_checked : box12134_2_gram44.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram43_left = true :=
  Tree.checkToFrom_close_eq box12134_2_gram44_run (by decide +kernel)

private def box12134_2_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram43_right.bind (run row12134Orientation.signs 5 0x43105398403143104031))).map Grid.toRows)
private def box12134_2_gram45_run0 : Option (Grid 12) := box12134_2_gram45_run0Rows.map Grid.ofRows
private theorem box12134_2_gram45_run0_eq : (box12134_2_gram43_right.bind (run row12134Orientation.signs 5 0x43105398403143104031)) = box12134_2_gram45_run0 := by decide +kernel

private theorem box12134_2_gram45_run : box12134_2_gram43_right.bind (run row12134Orientation.signs 5 0x43105398403143104031) = box12134_2_gram45_run0 :=
  box12134_2_gram45_run0_eq

private def box12134_2_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram45_run0 0 0 3 10 (-39396362540815) false).map Grid.toRows)
private def box12134_2_gram45_left : Option (Grid 12) := box12134_2_gram45_leftRows.map Grid.ofRows
private theorem box12134_2_gram45_left_eq : splitChild? row12134Orientation.signs box12134_2_gram45_run0 0 0 3 10 (-39396362540815) false = box12134_2_gram45_left := by decide +kernel

private def box12134_2_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram45_run0 0 0 3 10 (-39396362540815) true).map Grid.toRows)
private def box12134_2_gram45_right : Option (Grid 12) := box12134_2_gram45_rightRows.map Grid.ofRows
private theorem box12134_2_gram45_right_eq : splitChild? row12134Orientation.signs box12134_2_gram45_run0 0 0 3 10 (-39396362540815) true = box12134_2_gram45_right := by decide +kernel

private def box12134_2_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram45_left.bind (run row12134Orientation.signs 3 0xa3b9b3a7b7a3))).map Grid.toRows)
private def box12134_2_gram46_run0 : Option (Grid 12) := box12134_2_gram46_run0Rows.map Grid.ofRows
private theorem box12134_2_gram46_run0_eq : (box12134_2_gram45_left.bind (run row12134Orientation.signs 3 0xa3b9b3a7b7a3)) = box12134_2_gram46_run0 := by decide +kernel

private theorem box12134_2_gram46_run : box12134_2_gram45_left.bind (run row12134Orientation.signs 3 0xa3b9b3a7b7a3) = box12134_2_gram46_run0 :=
  box12134_2_gram46_run0_eq

def box12134_2_gram46 : Tree 12 := .close 3 0xa3b9b3a7b7a3
private theorem box12134_2_gram46_checked : box12134_2_gram46.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram45_left = true :=
  Tree.checkToFrom_close_eq box12134_2_gram46_run (by decide +kernel)

private def box12134_2_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram45_right.bind (run row12134Orientation.signs 27 0xb076b7a4b0846074b7a3b4a3748384738043704340318740431084b964b996b5b0a495b3b8a3b4a38493a043403153ba43bab3a7b3a4))).map Grid.toRows)
private def box12134_2_gram47_run0 : Option (Grid 12) := box12134_2_gram47_run0Rows.map Grid.ofRows
private theorem box12134_2_gram47_run0_eq : (box12134_2_gram45_right.bind (run row12134Orientation.signs 27 0xb076b7a4b0846074b7a3b4a3748384738043704340318740431084b964b996b5b0a495b3b8a3b4a38493a043403153ba43bab3a7b3a4)) = box12134_2_gram47_run0 := by decide +kernel

private theorem box12134_2_gram47_run : box12134_2_gram45_right.bind (run row12134Orientation.signs 27 0xb076b7a4b0846074b7a3b4a3748384738043704340318740431084b964b996b5b0a495b3b8a3b4a38493a043403153ba43bab3a7b3a4) = box12134_2_gram47_run0 :=
  box12134_2_gram47_run0_eq

def box12134_2_gram47 : Tree 12 := .close 27 0xb076b7a4b0846074b7a3b4a3748384738043704340318740431084b964b996b5b0a495b3b8a3b4a38493a043403153ba43bab3a7b3a4
private theorem box12134_2_gram47_checked : box12134_2_gram47.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram45_right = true :=
  Tree.checkToFrom_close_eq box12134_2_gram47_run (by decide +kernel)

def box12134_2_gram45 : Tree 12 := .split 5 0x43105398403143104031 3 10 (-39396362540815) box12134_2_gram46 box12134_2_gram47
private theorem box12134_2_gram45_checked : box12134_2_gram45.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram43_right = true :=
  Tree.checkToFrom_split_eq box12134_2_gram45_run box12134_2_gram45_left_eq box12134_2_gram45_right_eq box12134_2_gram46_checked box12134_2_gram47_checked

def box12134_2_gram43 : Tree 12 := .split 10 0x43bab3944310403143bab3944310403143b9b3a7 9 10 (63039195157742) box12134_2_gram44 box12134_2_gram45
private theorem box12134_2_gram43_checked : box12134_2_gram43.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram39_right = true :=
  Tree.checkToFrom_split_eq box12134_2_gram43_run box12134_2_gram43_left_eq box12134_2_gram43_right_eq box12134_2_gram44_checked box12134_2_gram45_checked

def box12134_2_gram39 : Tree 12 := .split 0 0x0 3 10 (-63039195157743) box12134_2_gram40 box12134_2_gram43
private theorem box12134_2_gram39_checked : box12134_2_gram39.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram38_left = true :=
  Tree.checkToFrom_split_eq box12134_2_gram39_run box12134_2_gram39_left_eq box12134_2_gram39_right_eq box12134_2_gram40_checked box12134_2_gram43_checked

private theorem box12134_2_gram48_run : box12134_2_gram38_right.bind (run row12134Orientation.signs 0 0x0) = box12134_2_gram38_right :=
  run_from_zero row12134Orientation.signs 0 box12134_2_gram38_right

private def box12134_2_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram38_right 0 0 3 10 (-63039195157743) false).map Grid.toRows)
private def box12134_2_gram48_left : Option (Grid 12) := box12134_2_gram48_leftRows.map Grid.ofRows
private theorem box12134_2_gram48_left_eq : splitChild? row12134Orientation.signs box12134_2_gram38_right 0 0 3 10 (-63039195157743) false = box12134_2_gram48_left := by decide +kernel

private def box12134_2_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram38_right 0 0 3 10 (-63039195157743) true).map Grid.toRows)
private def box12134_2_gram48_right : Option (Grid 12) := box12134_2_gram48_rightRows.map Grid.ofRows
private theorem box12134_2_gram48_right_eq : splitChild? row12134Orientation.signs box12134_2_gram38_right 0 0 3 10 (-63039195157743) true = box12134_2_gram48_right := by decide +kernel

private def box12134_2_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram48_left.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_2_gram49_run0 : Option (Grid 12) := box12134_2_gram49_run0Rows.map Grid.ofRows
private theorem box12134_2_gram49_run0_eq : (box12134_2_gram48_left.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_2_gram49_run0 := by decide +kernel

private theorem box12134_2_gram49_run : box12134_2_gram48_left.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_2_gram49_run0 :=
  box12134_2_gram49_run0_eq

private def box12134_2_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram49_run0 0 0 9 10 (63039195157742) false).map Grid.toRows)
private def box12134_2_gram49_left : Option (Grid 12) := box12134_2_gram49_leftRows.map Grid.ofRows
private theorem box12134_2_gram49_left_eq : splitChild? row12134Orientation.signs box12134_2_gram49_run0 0 0 9 10 (63039195157742) false = box12134_2_gram49_left := by decide +kernel

private def box12134_2_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram49_run0 0 0 9 10 (63039195157742) true).map Grid.toRows)
private def box12134_2_gram49_right : Option (Grid 12) := box12134_2_gram49_rightRows.map Grid.ofRows
private theorem box12134_2_gram49_right_eq : splitChild? row12134Orientation.signs box12134_2_gram49_run0 0 0 9 10 (63039195157742) true = box12134_2_gram49_right := by decide +kernel

private def box12134_2_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram49_left.bind (run row12134Orientation.signs 17 0x93a7a3979783874084b9b8a3a893403143bab3a9a9b4b394b4a943a9a9b4b4a997a4))).map Grid.toRows)
private def box12134_2_gram50_run0 : Option (Grid 12) := box12134_2_gram50_run0Rows.map Grid.ofRows
private theorem box12134_2_gram50_run0_eq : (box12134_2_gram49_left.bind (run row12134Orientation.signs 17 0x93a7a3979783874084b9b8a3a893403143bab3a9a9b4b394b4a943a9a9b4b4a997a4)) = box12134_2_gram50_run0 := by decide +kernel

private theorem box12134_2_gram50_run : box12134_2_gram49_left.bind (run row12134Orientation.signs 17 0x93a7a3979783874084b9b8a3a893403143bab3a9a9b4b394b4a943a9a9b4b4a997a4) = box12134_2_gram50_run0 :=
  box12134_2_gram50_run0_eq

def box12134_2_gram50 : Tree 12 := .close 17 0x93a7a3979783874084b9b8a3a893403143bab3a9a9b4b394b4a943a9a9b4b4a997a4
private theorem box12134_2_gram50_checked : box12134_2_gram50.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram49_left = true :=
  Tree.checkToFrom_close_eq box12134_2_gram50_run (by decide +kernel)

private def box12134_2_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram49_right.bind (run row12134Orientation.signs 2 0x84b9b4a9))).map Grid.toRows)
private def box12134_2_gram51_run0 : Option (Grid 12) := box12134_2_gram51_run0Rows.map Grid.ofRows
private theorem box12134_2_gram51_run0_eq : (box12134_2_gram49_right.bind (run row12134Orientation.signs 2 0x84b9b4a9)) = box12134_2_gram51_run0 := by decide +kernel

private theorem box12134_2_gram51_run : box12134_2_gram49_right.bind (run row12134Orientation.signs 2 0x84b9b4a9) = box12134_2_gram51_run0 :=
  box12134_2_gram51_run0_eq

private def box12134_2_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram51_run0 0 0 3 9 (86682027774670) false).map Grid.toRows)
private def box12134_2_gram51_left : Option (Grid 12) := box12134_2_gram51_leftRows.map Grid.ofRows
private theorem box12134_2_gram51_left_eq : splitChild? row12134Orientation.signs box12134_2_gram51_run0 0 0 3 9 (86682027774670) false = box12134_2_gram51_left := by decide +kernel

private def box12134_2_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram51_run0 0 0 3 9 (86682027774670) true).map Grid.toRows)
private def box12134_2_gram51_right : Option (Grid 12) := box12134_2_gram51_rightRows.map Grid.ofRows
private theorem box12134_2_gram51_right_eq : splitChild? row12134Orientation.signs box12134_2_gram51_run0 0 0 3 9 (86682027774670) true = box12134_2_gram51_right := by decide +kernel

private def box12134_2_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram51_left.bind (run row12134Orientation.signs 16 0xa3b9b3a7b794b394978387404310403143b9b3a7b794b394978343a987a3a893))).map Grid.toRows)
private def box12134_2_gram52_run0 : Option (Grid 12) := box12134_2_gram52_run0Rows.map Grid.ofRows
private theorem box12134_2_gram52_run0_eq : (box12134_2_gram51_left.bind (run row12134Orientation.signs 16 0xa3b9b3a7b794b394978387404310403143b9b3a7b794b394978343a987a3a893)) = box12134_2_gram52_run0 := by decide +kernel

private theorem box12134_2_gram52_run : box12134_2_gram51_left.bind (run row12134Orientation.signs 16 0xa3b9b3a7b794b394978387404310403143b9b3a7b794b394978343a987a3a893) = box12134_2_gram52_run0 :=
  box12134_2_gram52_run0_eq

def box12134_2_gram52 : Tree 12 := .close 16 0xa3b9b3a7b794b394978387404310403143b9b3a7b794b394978343a987a3a893
private theorem box12134_2_gram52_checked : box12134_2_gram52.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram51_left = true :=
  Tree.checkToFrom_close_eq box12134_2_gram52_run (by decide +kernel)

private theorem box12134_2_gram53_run : box12134_2_gram51_right.bind (run row12134Orientation.signs 0 0x0) = box12134_2_gram51_right :=
  run_from_zero row12134Orientation.signs 0 box12134_2_gram51_right

private def box12134_2_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram51_right 0 0 9 10 (86682027774670) false).map Grid.toRows)
private def box12134_2_gram53_left : Option (Grid 12) := box12134_2_gram53_leftRows.map Grid.ofRows
private theorem box12134_2_gram53_left_eq : splitChild? row12134Orientation.signs box12134_2_gram51_right 0 0 9 10 (86682027774670) false = box12134_2_gram53_left := by decide +kernel

private def box12134_2_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram51_right 0 0 9 10 (86682027774670) true).map Grid.toRows)
private def box12134_2_gram53_right : Option (Grid 12) := box12134_2_gram53_rightRows.map Grid.ofRows
private theorem box12134_2_gram53_right_eq : splitChild? row12134Orientation.signs box12134_2_gram51_right 0 0 9 10 (86682027774670) true = box12134_2_gram53_right := by decide +kernel

private def box12134_2_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram53_left.bind (run row12134Orientation.signs 13 0xa3b9b3a9b3a7b79497838740b394403184b9b8a9b4a943a9a893))).map Grid.toRows)
private def box12134_2_gram54_run0 : Option (Grid 12) := box12134_2_gram54_run0Rows.map Grid.ofRows
private theorem box12134_2_gram54_run0_eq : (box12134_2_gram53_left.bind (run row12134Orientation.signs 13 0xa3b9b3a9b3a7b79497838740b394403184b9b8a9b4a943a9a893)) = box12134_2_gram54_run0 := by decide +kernel

private theorem box12134_2_gram54_run : box12134_2_gram53_left.bind (run row12134Orientation.signs 13 0xa3b9b3a9b3a7b79497838740b394403184b9b8a9b4a943a9a893) = box12134_2_gram54_run0 :=
  box12134_2_gram54_run0_eq

def box12134_2_gram54 : Tree 12 := .close 13 0xa3b9b3a9b3a7b79497838740b394403184b9b8a9b4a943a9a893
private theorem box12134_2_gram54_checked : box12134_2_gram54.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram53_left = true :=
  Tree.checkToFrom_close_eq box12134_2_gram54_run (by decide +kernel)

private def box12134_2_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram53_right.bind (run row12134Orientation.signs 12 0x43b9b3a7b794978387404310403184b9b4a943a987a3a893))).map Grid.toRows)
private def box12134_2_gram55_run0 : Option (Grid 12) := box12134_2_gram55_run0Rows.map Grid.ofRows
private theorem box12134_2_gram55_run0_eq : (box12134_2_gram53_right.bind (run row12134Orientation.signs 12 0x43b9b3a7b794978387404310403184b9b4a943a987a3a893)) = box12134_2_gram55_run0 := by decide +kernel

private theorem box12134_2_gram55_run : box12134_2_gram53_right.bind (run row12134Orientation.signs 12 0x43b9b3a7b794978387404310403184b9b4a943a987a3a893) = box12134_2_gram55_run0 :=
  box12134_2_gram55_run0_eq

def box12134_2_gram55 : Tree 12 := .close 12 0x43b9b3a7b794978387404310403184b9b4a943a987a3a893
private theorem box12134_2_gram55_checked : box12134_2_gram55.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram53_right = true :=
  Tree.checkToFrom_close_eq box12134_2_gram55_run (by decide +kernel)

def box12134_2_gram53 : Tree 12 := .split 0 0x0 9 10 (86682027774670) box12134_2_gram54 box12134_2_gram55
private theorem box12134_2_gram53_checked : box12134_2_gram53.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram51_right = true :=
  Tree.checkToFrom_split_eq box12134_2_gram53_run box12134_2_gram53_left_eq box12134_2_gram53_right_eq box12134_2_gram54_checked box12134_2_gram55_checked

def box12134_2_gram51 : Tree 12 := .split 2 0x84b9b4a9 3 9 (86682027774670) box12134_2_gram52 box12134_2_gram53
private theorem box12134_2_gram51_checked : box12134_2_gram51.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram49_right = true :=
  Tree.checkToFrom_split_eq box12134_2_gram51_run box12134_2_gram51_left_eq box12134_2_gram51_right_eq box12134_2_gram52_checked box12134_2_gram53_checked

def box12134_2_gram49 : Tree 12 := .split 1 0xb3a7 9 10 (63039195157742) box12134_2_gram50 box12134_2_gram51
private theorem box12134_2_gram49_checked : box12134_2_gram49.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram48_left = true :=
  Tree.checkToFrom_split_eq box12134_2_gram49_run box12134_2_gram49_left_eq box12134_2_gram49_right_eq box12134_2_gram50_checked box12134_2_gram51_checked

private def box12134_2_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram48_right.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_2_gram56_run0 : Option (Grid 12) := box12134_2_gram56_run0Rows.map Grid.ofRows
private theorem box12134_2_gram56_run0_eq : (box12134_2_gram48_right.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_2_gram56_run0 := by decide +kernel

private theorem box12134_2_gram56_run : box12134_2_gram48_right.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_2_gram56_run0 :=
  box12134_2_gram56_run0_eq

private def box12134_2_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram56_run0 0 0 9 10 (63039195157742) false).map Grid.toRows)
private def box12134_2_gram56_left : Option (Grid 12) := box12134_2_gram56_leftRows.map Grid.ofRows
private theorem box12134_2_gram56_left_eq : splitChild? row12134Orientation.signs box12134_2_gram56_run0 0 0 9 10 (63039195157742) false = box12134_2_gram56_left := by decide +kernel

private def box12134_2_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram56_run0 0 0 9 10 (63039195157742) true).map Grid.toRows)
private def box12134_2_gram56_right : Option (Grid 12) := box12134_2_gram56_rightRows.map Grid.ofRows
private theorem box12134_2_gram56_right_eq : splitChild? row12134Orientation.signs box12134_2_gram56_run0 0 0 9 10 (63039195157742) true = box12134_2_gram56_right := by decide +kernel

private def box12134_2_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram56_left.bind (run row12134Orientation.signs 24 0x93a7a3949783974387404310a9b4704340314310b4a943a9a9b440314310b4a943a9a9b44031b4a943a9a9b4b4a997a4))).map Grid.toRows)
private def box12134_2_gram57_run0 : Option (Grid 12) := box12134_2_gram57_run0Rows.map Grid.ofRows
private theorem box12134_2_gram57_run0_eq : (box12134_2_gram56_left.bind (run row12134Orientation.signs 24 0x93a7a3949783974387404310a9b4704340314310b4a943a9a9b440314310b4a943a9a9b44031b4a943a9a9b4b4a997a4)) = box12134_2_gram57_run0 := by decide +kernel

private theorem box12134_2_gram57_run : box12134_2_gram56_left.bind (run row12134Orientation.signs 24 0x93a7a3949783974387404310a9b4704340314310b4a943a9a9b440314310b4a943a9a9b44031b4a943a9a9b4b4a997a4) = box12134_2_gram57_run0 :=
  box12134_2_gram57_run0_eq

def box12134_2_gram57 : Tree 12 := .close 24 0x93a7a3949783974387404310a9b4704340314310b4a943a9a9b440314310b4a943a9a9b44031b4a943a9a9b4b4a997a4
private theorem box12134_2_gram57_checked : box12134_2_gram57.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram56_left = true :=
  Tree.checkToFrom_close_eq box12134_2_gram57_run (by decide +kernel)

private def box12134_2_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram56_right.bind (run row12134Orientation.signs 32 0xb076b0a4b794a094b4a390a3978374838473a073704340318740431043ba84b9b3a7b3a490a4b794a394b4a3a073a04370434031431043bab3a7b794b394a394b8a3b4a3978340318740431043baa3948493403143104031431043bab3a9b3944031431043bab394403143104031b4a943a9))).map Grid.toRows)
private def box12134_2_gram58_run0 : Option (Grid 12) := box12134_2_gram58_run0Rows.map Grid.ofRows
private theorem box12134_2_gram58_run0_eq : (box12134_2_gram56_right.bind (run row12134Orientation.signs 32 0xb076b0a4b794a094b4a390a3978374838473a073704340318740431043ba84b9b3a7b3a490a4b794a394b4a3a073a04370434031431043bab3a7b794b394a394b8a3b4a3978340318740431043baa3948493403143104031431043bab3a9b3944031431043bab394403143104031b4a943a9)) = box12134_2_gram58_run0 := by decide +kernel

private def box12134_2_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram58_run0.bind (run row12134Orientation.signs 25 0xb076b0a4b794a094b4a390a3978374838473a073704340318740431043ba84b9b3a7b3a490a4b794a394b4a3a073a0437043))).map Grid.toRows)
private def box12134_2_gram58_run32 : Option (Grid 12) := box12134_2_gram58_run32Rows.map Grid.ofRows
private theorem box12134_2_gram58_run32_eq : (box12134_2_gram58_run0.bind (run row12134Orientation.signs 25 0xb076b0a4b794a094b4a390a3978374838473a073704340318740431043ba84b9b3a7b3a490a4b794a394b4a3a073a0437043)) = box12134_2_gram58_run32 := by decide +kernel

private theorem box12134_2_gram58_run : box12134_2_gram56_right.bind (run row12134Orientation.signs 57 0xb076b0a4b794a094b4a390a3978374838473a073704340318740431043ba84b9b3a7b3a490a4b794a394b4a3a073a04370434031431043bab3a7b794b394a394b8a3b4a3978340318740431043baa3948493403143104031431043bab3a9b3944031431043bab394403143104031b4a943a9) = box12134_2_gram58_run32 :=
  run_from_eq row12134Orientation.signs 32 25 0xb076b0a4b794a094b4a390a3978374838473a073704340318740431043ba84b9b3a7b3a490a4b794a394b4a3a073a04370434031431043bab3a7b794b394a394b8a3b4a3978340318740431043baa3948493403143104031431043bab3a9b3944031431043bab394403143104031b4a943a9 box12134_2_gram58_run0_eq (box12134_2_gram58_run32_eq)

def box12134_2_gram58 : Tree 12 := .close 57 0xb076b0a4b794a094b4a390a3978374838473a073704340318740431043ba84b9b3a7b3a490a4b794a394b4a3a073a04370434031431043bab3a7b794b394a394b8a3b4a3978340318740431043baa3948493403143104031431043bab3a9b3944031431043bab394403143104031b4a943a9
private theorem box12134_2_gram58_checked : box12134_2_gram58.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram56_right = true :=
  Tree.checkToFrom_close_eq box12134_2_gram58_run (by decide +kernel)

def box12134_2_gram56 : Tree 12 := .split 1 0xb3a7 9 10 (63039195157742) box12134_2_gram57 box12134_2_gram58
private theorem box12134_2_gram56_checked : box12134_2_gram56.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram48_right = true :=
  Tree.checkToFrom_split_eq box12134_2_gram56_run box12134_2_gram56_left_eq box12134_2_gram56_right_eq box12134_2_gram57_checked box12134_2_gram58_checked

def box12134_2_gram48 : Tree 12 := .split 0 0x0 3 10 (-63039195157743) box12134_2_gram49 box12134_2_gram56
private theorem box12134_2_gram48_checked : box12134_2_gram48.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram38_right = true :=
  Tree.checkToFrom_split_eq box12134_2_gram48_run box12134_2_gram48_left_eq box12134_2_gram48_right_eq box12134_2_gram49_checked box12134_2_gram56_checked

def box12134_2_gram38 : Tree 12 := .split 2 0xb4a997a4 3 9 (63039195157742) box12134_2_gram39 box12134_2_gram48
private theorem box12134_2_gram38_checked : box12134_2_gram38.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram37_left = true :=
  Tree.checkToFrom_split_eq box12134_2_gram38_run box12134_2_gram38_left_eq box12134_2_gram38_right_eq box12134_2_gram39_checked box12134_2_gram48_checked

private def box12134_2_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram37_right.bind (run row12134Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12134_2_gram59_run0 : Option (Grid 12) := box12134_2_gram59_run0Rows.map Grid.ofRows
private theorem box12134_2_gram59_run0_eq : (box12134_2_gram37_right.bind (run row12134Orientation.signs 1 0x91a4)) = box12134_2_gram59_run0 := by decide +kernel

private theorem box12134_2_gram59_run : box12134_2_gram37_right.bind (run row12134Orientation.signs 1 0x91a4) = box12134_2_gram59_run0 :=
  box12134_2_gram59_run0_eq

private def box12134_2_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram59_run0 0 0 3 9 (63039195157742) false).map Grid.toRows)
private def box12134_2_gram59_left : Option (Grid 12) := box12134_2_gram59_leftRows.map Grid.ofRows
private theorem box12134_2_gram59_left_eq : splitChild? row12134Orientation.signs box12134_2_gram59_run0 0 0 3 9 (63039195157742) false = box12134_2_gram59_left := by decide +kernel

private def box12134_2_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram59_run0 0 0 3 9 (63039195157742) true).map Grid.toRows)
private def box12134_2_gram59_right : Option (Grid 12) := box12134_2_gram59_rightRows.map Grid.ofRows
private theorem box12134_2_gram59_right_eq : splitChild? row12134Orientation.signs box12134_2_gram59_run0 0 0 3 9 (63039195157742) true = box12134_2_gram59_right := by decide +kernel

private def box12134_2_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram59_left.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_2_gram60_run0 : Option (Grid 12) := box12134_2_gram60_run0Rows.map Grid.ofRows
private theorem box12134_2_gram60_run0_eq : (box12134_2_gram59_left.bind (run row12134Orientation.signs 1 0x8193)) = box12134_2_gram60_run0 := by decide +kernel

private theorem box12134_2_gram60_run : box12134_2_gram59_left.bind (run row12134Orientation.signs 1 0x8193) = box12134_2_gram60_run0 :=
  box12134_2_gram60_run0_eq

private def box12134_2_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram60_run0 0 0 3 10 (-63039195157743) false).map Grid.toRows)
private def box12134_2_gram60_left : Option (Grid 12) := box12134_2_gram60_leftRows.map Grid.ofRows
private theorem box12134_2_gram60_left_eq : splitChild? row12134Orientation.signs box12134_2_gram60_run0 0 0 3 10 (-63039195157743) false = box12134_2_gram60_left := by decide +kernel

private def box12134_2_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram60_run0 0 0 3 10 (-63039195157743) true).map Grid.toRows)
private def box12134_2_gram60_right : Option (Grid 12) := box12134_2_gram60_rightRows.map Grid.ofRows
private theorem box12134_2_gram60_right_eq : splitChild? row12134Orientation.signs box12134_2_gram60_run0 0 0 3 10 (-63039195157743) true = box12134_2_gram60_right := by decide +kernel

private def box12134_2_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram60_left.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_2_gram61_run0 : Option (Grid 12) := box12134_2_gram61_run0Rows.map Grid.ofRows
private theorem box12134_2_gram61_run0_eq : (box12134_2_gram60_left.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_2_gram61_run0 := by decide +kernel

private theorem box12134_2_gram61_run : box12134_2_gram60_left.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_2_gram61_run0 :=
  box12134_2_gram61_run0_eq

private def box12134_2_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram61_run0 0 0 9 10 (157610525625455) false).map Grid.toRows)
private def box12134_2_gram61_left : Option (Grid 12) := box12134_2_gram61_leftRows.map Grid.ofRows
private theorem box12134_2_gram61_left_eq : splitChild? row12134Orientation.signs box12134_2_gram61_run0 0 0 9 10 (157610525625455) false = box12134_2_gram61_left := by decide +kernel

private def box12134_2_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram61_run0 0 0 9 10 (157610525625455) true).map Grid.toRows)
private def box12134_2_gram61_right : Option (Grid 12) := box12134_2_gram61_rightRows.map Grid.ofRows
private theorem box12134_2_gram61_right_eq : splitChild? row12134Orientation.signs box12134_2_gram61_run0 0 0 9 10 (157610525625455) true = box12134_2_gram61_right := by decide +kernel

private def box12134_2_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram61_left.bind (run row12134Orientation.signs 2 0xb4a997a4))).map Grid.toRows)
private def box12134_2_gram62_run0 : Option (Grid 12) := box12134_2_gram62_run0Rows.map Grid.ofRows
private theorem box12134_2_gram62_run0_eq : (box12134_2_gram61_left.bind (run row12134Orientation.signs 2 0xb4a997a4)) = box12134_2_gram62_run0 := by decide +kernel

private theorem box12134_2_gram62_run : box12134_2_gram61_left.bind (run row12134Orientation.signs 2 0xb4a997a4) = box12134_2_gram62_run0 :=
  box12134_2_gram62_run0_eq

private def box12134_2_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram62_run0 0 0 3 9 (39396362540814) false).map Grid.toRows)
private def box12134_2_gram62_left : Option (Grid 12) := box12134_2_gram62_leftRows.map Grid.ofRows
private theorem box12134_2_gram62_left_eq : splitChild? row12134Orientation.signs box12134_2_gram62_run0 0 0 3 9 (39396362540814) false = box12134_2_gram62_left := by decide +kernel

private def box12134_2_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram62_run0 0 0 3 9 (39396362540814) true).map Grid.toRows)
private def box12134_2_gram62_right : Option (Grid 12) := box12134_2_gram62_rightRows.map Grid.ofRows
private theorem box12134_2_gram62_right_eq : splitChild? row12134Orientation.signs box12134_2_gram62_run0 0 0 3 9 (39396362540814) true = box12134_2_gram62_right := by decide +kernel

private def box12134_2_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram62_left.bind (run row12134Orientation.signs 15 0x807487a3a89384934031431093baa3b943b9b394403143b94398b3944391))).map Grid.toRows)
private def box12134_2_gram63_run0 : Option (Grid 12) := box12134_2_gram63_run0Rows.map Grid.ofRows
private theorem box12134_2_gram63_run0_eq : (box12134_2_gram62_left.bind (run row12134Orientation.signs 15 0x807487a3a89384934031431093baa3b943b9b394403143b94398b3944391)) = box12134_2_gram63_run0 := by decide +kernel

private theorem box12134_2_gram63_run : box12134_2_gram62_left.bind (run row12134Orientation.signs 15 0x807487a3a89384934031431093baa3b943b9b394403143b94398b3944391) = box12134_2_gram63_run0 :=
  box12134_2_gram63_run0_eq

def box12134_2_gram63 : Tree 12 := .close 15 0x807487a3a89384934031431093baa3b943b9b394403143b94398b3944391
private theorem box12134_2_gram63_checked : box12134_2_gram63.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram62_left = true :=
  Tree.checkToFrom_close_eq box12134_2_gram63_run (by decide +kernel)

private def box12134_2_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram62_right.bind (run row12134Orientation.signs 2 0x403143a9))).map Grid.toRows)
private def box12134_2_gram64_run0 : Option (Grid 12) := box12134_2_gram64_run0Rows.map Grid.ofRows
private theorem box12134_2_gram64_run0_eq : (box12134_2_gram62_right.bind (run row12134Orientation.signs 2 0x403143a9)) = box12134_2_gram64_run0 := by decide +kernel

private theorem box12134_2_gram64_run : box12134_2_gram62_right.bind (run row12134Orientation.signs 2 0x403143a9) = box12134_2_gram64_run0 :=
  box12134_2_gram64_run0_eq

private def box12134_2_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram64_run0 0 0 3 10 (-86682027774671) false).map Grid.toRows)
private def box12134_2_gram64_left : Option (Grid 12) := box12134_2_gram64_leftRows.map Grid.ofRows
private theorem box12134_2_gram64_left_eq : splitChild? row12134Orientation.signs box12134_2_gram64_run0 0 0 3 10 (-86682027774671) false = box12134_2_gram64_left := by decide +kernel

private def box12134_2_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram64_run0 0 0 3 10 (-86682027774671) true).map Grid.toRows)
private def box12134_2_gram64_right : Option (Grid 12) := box12134_2_gram64_rightRows.map Grid.ofRows
private theorem box12134_2_gram64_right_eq : splitChild? row12134Orientation.signs box12134_2_gram64_run0 0 0 3 10 (-86682027774671) true = box12134_2_gram64_right := by decide +kernel

private def box12134_2_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram64_left.bind (run row12134Orientation.signs 16 0xa3b9b3a9b394439143ba917497a391a4b3949783a183817343bab39487a3a893))).map Grid.toRows)
private def box12134_2_gram65_run0 : Option (Grid 12) := box12134_2_gram65_run0Rows.map Grid.ofRows
private theorem box12134_2_gram65_run0_eq : (box12134_2_gram64_left.bind (run row12134Orientation.signs 16 0xa3b9b3a9b394439143ba917497a391a4b3949783a183817343bab39487a3a893)) = box12134_2_gram65_run0 := by decide +kernel

private theorem box12134_2_gram65_run : box12134_2_gram64_left.bind (run row12134Orientation.signs 16 0xa3b9b3a9b394439143ba917497a391a4b3949783a183817343bab39487a3a893) = box12134_2_gram65_run0 :=
  box12134_2_gram65_run0_eq

def box12134_2_gram65 : Tree 12 := .close 16 0xa3b9b3a9b394439143ba917497a391a4b3949783a183817343bab39487a3a893
private theorem box12134_2_gram65_checked : box12134_2_gram65.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram64_left = true :=
  Tree.checkToFrom_close_eq box12134_2_gram65_run (by decide +kernel)

private def box12134_2_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram64_right.bind (run row12134Orientation.signs 6 0x304143b943a9b3a7b3944310))).map Grid.toRows)
private def box12134_2_gram66_run0 : Option (Grid 12) := box12134_2_gram66_run0Rows.map Grid.ofRows
private theorem box12134_2_gram66_run0_eq : (box12134_2_gram64_right.bind (run row12134Orientation.signs 6 0x304143b943a9b3a7b3944310)) = box12134_2_gram66_run0 := by decide +kernel

private theorem box12134_2_gram66_run : box12134_2_gram64_right.bind (run row12134Orientation.signs 6 0x304143b943a9b3a7b3944310) = box12134_2_gram66_run0 :=
  box12134_2_gram66_run0_eq

def box12134_2_gram66 : Tree 12 := .close 6 0x304143b943a9b3a7b3944310
private theorem box12134_2_gram66_checked : box12134_2_gram66.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram64_right = true :=
  Tree.checkToFrom_close_eq box12134_2_gram66_run (by decide +kernel)

def box12134_2_gram64 : Tree 12 := .split 2 0x403143a9 3 10 (-86682027774671) box12134_2_gram65 box12134_2_gram66
private theorem box12134_2_gram64_checked : box12134_2_gram64.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram62_right = true :=
  Tree.checkToFrom_split_eq box12134_2_gram64_run box12134_2_gram64_left_eq box12134_2_gram64_right_eq box12134_2_gram65_checked box12134_2_gram66_checked

def box12134_2_gram62 : Tree 12 := .split 2 0xb4a997a4 3 9 (39396362540814) box12134_2_gram63 box12134_2_gram64
private theorem box12134_2_gram62_checked : box12134_2_gram62.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram61_left = true :=
  Tree.checkToFrom_split_eq box12134_2_gram62_run box12134_2_gram62_left_eq box12134_2_gram62_right_eq box12134_2_gram63_checked box12134_2_gram64_checked

private def box12134_2_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram61_right.bind (run row12134Orientation.signs 32 0xa3b9b3a793b5b395b75493ba54b9a3b953b9b398b3a7b895b495b754958054b9903195809174903197bab495b76575b49174978397ba95ba54b9b4a991a4a19487a3a893))).map Grid.toRows)
private def box12134_2_gram67_run0 : Option (Grid 12) := box12134_2_gram67_run0Rows.map Grid.ofRows
private theorem box12134_2_gram67_run0_eq : (box12134_2_gram61_right.bind (run row12134Orientation.signs 32 0xa3b9b3a793b5b395b75493ba54b9a3b953b9b398b3a7b895b495b754958054b9903195809174903197bab495b76575b49174978397ba95ba54b9b4a991a4a19487a3a893)) = box12134_2_gram67_run0 := by decide +kernel

private def box12134_2_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram67_run0.bind (run row12134Orientation.signs 2 0xa3b9b3a7))).map Grid.toRows)
private def box12134_2_gram67_run32 : Option (Grid 12) := box12134_2_gram67_run32Rows.map Grid.ofRows
private theorem box12134_2_gram67_run32_eq : (box12134_2_gram67_run0.bind (run row12134Orientation.signs 2 0xa3b9b3a7)) = box12134_2_gram67_run32 := by decide +kernel

private theorem box12134_2_gram67_run : box12134_2_gram61_right.bind (run row12134Orientation.signs 34 0xa3b9b3a793b5b395b75493ba54b9a3b953b9b398b3a7b895b495b754958054b9903195809174903197bab495b76575b49174978397ba95ba54b9b4a991a4a19487a3a893) = box12134_2_gram67_run32 :=
  run_from_eq row12134Orientation.signs 32 2 0xa3b9b3a793b5b395b75493ba54b9a3b953b9b398b3a7b895b495b754958054b9903195809174903197bab495b76575b49174978397ba95ba54b9b4a991a4a19487a3a893 box12134_2_gram67_run0_eq (box12134_2_gram67_run32_eq)

def box12134_2_gram67 : Tree 12 := .close 34 0xa3b9b3a793b5b395b75493ba54b9a3b953b9b398b3a7b895b495b754958054b9903195809174903197bab495b76575b49174978397ba95ba54b9b4a991a4a19487a3a893
private theorem box12134_2_gram67_checked : box12134_2_gram67.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram61_right = true :=
  Tree.checkToFrom_close_eq box12134_2_gram67_run (by decide +kernel)

def box12134_2_gram61 : Tree 12 := .split 1 0xb3a7 9 10 (157610525625455) box12134_2_gram62 box12134_2_gram67
private theorem box12134_2_gram61_checked : box12134_2_gram61.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram60_left = true :=
  Tree.checkToFrom_split_eq box12134_2_gram61_run box12134_2_gram61_left_eq box12134_2_gram61_right_eq box12134_2_gram62_checked box12134_2_gram67_checked

private def box12134_2_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram60_right.bind (run row12134Orientation.signs 6 0x439191a4a183b3a7a893a983))).map Grid.toRows)
private def box12134_2_gram68_run0 : Option (Grid 12) := box12134_2_gram68_run0Rows.map Grid.ofRows
private theorem box12134_2_gram68_run0_eq : (box12134_2_gram60_right.bind (run row12134Orientation.signs 6 0x439191a4a183b3a7a893a983)) = box12134_2_gram68_run0 := by decide +kernel

private theorem box12134_2_gram68_run : box12134_2_gram60_right.bind (run row12134Orientation.signs 6 0x439191a4a183b3a7a893a983) = box12134_2_gram68_run0 :=
  box12134_2_gram68_run0_eq

private def box12134_2_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram68_run0 0 0 9 10 (150897064778506) false).map Grid.toRows)
private def box12134_2_gram68_left : Option (Grid 12) := box12134_2_gram68_leftRows.map Grid.ofRows
private theorem box12134_2_gram68_left_eq : splitChild? row12134Orientation.signs box12134_2_gram68_run0 0 0 9 10 (150897064778506) false = box12134_2_gram68_left := by decide +kernel

private def box12134_2_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram68_run0 0 0 9 10 (150897064778506) true).map Grid.toRows)
private def box12134_2_gram68_right : Option (Grid 12) := box12134_2_gram68_rightRows.map Grid.ofRows
private theorem box12134_2_gram68_right_eq : splitChild? row12134Orientation.signs box12134_2_gram68_run0 0 0 9 10 (150897064778506) true = box12134_2_gram68_right := by decide +kernel

private def box12134_2_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram68_left.bind (run row12134Orientation.signs 15 0x93a4431093baa3b9b3944031431043b9b39443914031b4a943a991a4a193))).map Grid.toRows)
private def box12134_2_gram69_run0 : Option (Grid 12) := box12134_2_gram69_run0Rows.map Grid.ofRows
private theorem box12134_2_gram69_run0_eq : (box12134_2_gram68_left.bind (run row12134Orientation.signs 15 0x93a4431093baa3b9b3944031431043b9b39443914031b4a943a991a4a193)) = box12134_2_gram69_run0 := by decide +kernel

private theorem box12134_2_gram69_run : box12134_2_gram68_left.bind (run row12134Orientation.signs 15 0x93a4431093baa3b9b3944031431043b9b39443914031b4a943a991a4a193) = box12134_2_gram69_run0 :=
  box12134_2_gram69_run0_eq

def box12134_2_gram69 : Tree 12 := .close 15 0x93a4431093baa3b9b3944031431043b9b39443914031b4a943a991a4a193
private theorem box12134_2_gram69_checked : box12134_2_gram69.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram68_left = true :=
  Tree.checkToFrom_close_eq box12134_2_gram69_run (by decide +kernel)

private def box12134_2_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram68_right.bind (run row12134Orientation.signs 7 0xa3b9b3a993a8b398b895a89395ba))).map Grid.toRows)
private def box12134_2_gram70_run0 : Option (Grid 12) := box12134_2_gram70_run0Rows.map Grid.ofRows
private theorem box12134_2_gram70_run0_eq : (box12134_2_gram68_right.bind (run row12134Orientation.signs 7 0xa3b9b3a993a8b398b895a89395ba)) = box12134_2_gram70_run0 := by decide +kernel

private theorem box12134_2_gram70_run : box12134_2_gram68_right.bind (run row12134Orientation.signs 7 0xa3b9b3a993a8b398b895a89395ba) = box12134_2_gram70_run0 :=
  box12134_2_gram70_run0_eq

def box12134_2_gram70 : Tree 12 := .close 7 0xa3b9b3a993a8b398b895a89395ba
private theorem box12134_2_gram70_checked : box12134_2_gram70.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram68_right = true :=
  Tree.checkToFrom_close_eq box12134_2_gram70_run (by decide +kernel)

def box12134_2_gram68 : Tree 12 := .split 6 0x439191a4a183b3a7a893a983 9 10 (150897064778506) box12134_2_gram69 box12134_2_gram70
private theorem box12134_2_gram68_checked : box12134_2_gram68.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram60_right = true :=
  Tree.checkToFrom_split_eq box12134_2_gram68_run box12134_2_gram68_left_eq box12134_2_gram68_right_eq box12134_2_gram69_checked box12134_2_gram70_checked

def box12134_2_gram60 : Tree 12 := .split 1 0x8193 3 10 (-63039195157743) box12134_2_gram61 box12134_2_gram68
private theorem box12134_2_gram60_checked : box12134_2_gram60.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram59_left = true :=
  Tree.checkToFrom_split_eq box12134_2_gram60_run box12134_2_gram60_left_eq box12134_2_gram60_right_eq box12134_2_gram61_checked box12134_2_gram68_checked

private theorem box12134_2_gram71_run : box12134_2_gram59_right.bind (run row12134Orientation.signs 0 0x0) = box12134_2_gram59_right :=
  run_from_zero row12134Orientation.signs 0 box12134_2_gram59_right

private def box12134_2_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram59_right 0 0 3 10 (-63039195157743) false).map Grid.toRows)
private def box12134_2_gram71_left : Option (Grid 12) := box12134_2_gram71_leftRows.map Grid.ofRows
private theorem box12134_2_gram71_left_eq : splitChild? row12134Orientation.signs box12134_2_gram59_right 0 0 3 10 (-63039195157743) false = box12134_2_gram71_left := by decide +kernel

private def box12134_2_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram59_right 0 0 3 10 (-63039195157743) true).map Grid.toRows)
private def box12134_2_gram71_right : Option (Grid 12) := box12134_2_gram71_rightRows.map Grid.ofRows
private theorem box12134_2_gram71_right_eq : splitChild? row12134Orientation.signs box12134_2_gram59_right 0 0 3 10 (-63039195157743) true = box12134_2_gram71_right := by decide +kernel

private theorem box12134_2_gram72_run : box12134_2_gram71_left.bind (run row12134Orientation.signs 0 0x0) = box12134_2_gram71_left :=
  run_from_zero row12134Orientation.signs 0 box12134_2_gram71_left

private def box12134_2_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram71_left 0 0 9 10 (157610525625455) false).map Grid.toRows)
private def box12134_2_gram72_left : Option (Grid 12) := box12134_2_gram72_leftRows.map Grid.ofRows
private theorem box12134_2_gram72_left_eq : splitChild? row12134Orientation.signs box12134_2_gram71_left 0 0 9 10 (157610525625455) false = box12134_2_gram72_left := by decide +kernel

private def box12134_2_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram71_left 0 0 9 10 (157610525625455) true).map Grid.toRows)
private def box12134_2_gram72_right : Option (Grid 12) := box12134_2_gram72_rightRows.map Grid.ofRows
private theorem box12134_2_gram72_right_eq : splitChild? row12134Orientation.signs box12134_2_gram71_left 0 0 9 10 (157610525625455) true = box12134_2_gram72_right := by decide +kernel

private def box12134_2_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram72_left.bind (run row12134Orientation.signs 2 0x97bab4a9))).map Grid.toRows)
private def box12134_2_gram73_run0 : Option (Grid 12) := box12134_2_gram73_run0Rows.map Grid.ofRows
private theorem box12134_2_gram73_run0_eq : (box12134_2_gram72_left.bind (run row12134Orientation.signs 2 0x97bab4a9)) = box12134_2_gram73_run0 := by decide +kernel

private theorem box12134_2_gram73_run : box12134_2_gram72_left.bind (run row12134Orientation.signs 2 0x97bab4a9) = box12134_2_gram73_run0 :=
  box12134_2_gram73_run0_eq

private def box12134_2_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram73_run0 0 0 3 9 (86682027774670) false).map Grid.toRows)
private def box12134_2_gram73_left : Option (Grid 12) := box12134_2_gram73_leftRows.map Grid.ofRows
private theorem box12134_2_gram73_left_eq : splitChild? row12134Orientation.signs box12134_2_gram73_run0 0 0 3 9 (86682027774670) false = box12134_2_gram73_left := by decide +kernel

private def box12134_2_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram73_run0 0 0 3 9 (86682027774670) true).map Grid.toRows)
private def box12134_2_gram73_right : Option (Grid 12) := box12134_2_gram73_rightRows.map Grid.ofRows
private theorem box12134_2_gram73_right_eq : splitChild? row12134Orientation.signs box12134_2_gram73_run0 0 0 3 9 (86682027774670) true = box12134_2_gram73_right := by decide +kernel

private theorem box12134_2_gram74_run : box12134_2_gram73_left.bind (run row12134Orientation.signs 0 0x0) = box12134_2_gram73_left :=
  run_from_zero row12134Orientation.signs 0 box12134_2_gram73_left

private def box12134_2_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram73_left 0 0 3 10 (-86682027774671) false).map Grid.toRows)
private def box12134_2_gram74_left : Option (Grid 12) := box12134_2_gram74_leftRows.map Grid.ofRows
private theorem box12134_2_gram74_left_eq : splitChild? row12134Orientation.signs box12134_2_gram73_left 0 0 3 10 (-86682027774671) false = box12134_2_gram74_left := by decide +kernel

private def box12134_2_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram73_left 0 0 3 10 (-86682027774671) true).map Grid.toRows)
private def box12134_2_gram74_right : Option (Grid 12) := box12134_2_gram74_rightRows.map Grid.ofRows
private theorem box12134_2_gram74_right_eq : splitChild? row12134Orientation.signs box12134_2_gram73_left 0 0 3 10 (-86682027774671) true = box12134_2_gram74_right := by decide +kernel

private def box12134_2_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram74_left.bind (run row12134Orientation.signs 11 0x917491a791a4a19497a39783a1839183817387a3a893))).map Grid.toRows)
private def box12134_2_gram75_run0 : Option (Grid 12) := box12134_2_gram75_run0Rows.map Grid.ofRows
private theorem box12134_2_gram75_run0_eq : (box12134_2_gram74_left.bind (run row12134Orientation.signs 11 0x917491a791a4a19497a39783a1839183817387a3a893)) = box12134_2_gram75_run0 := by decide +kernel

private theorem box12134_2_gram75_run : box12134_2_gram74_left.bind (run row12134Orientation.signs 11 0x917491a791a4a19497a39783a1839183817387a3a893) = box12134_2_gram75_run0 :=
  box12134_2_gram75_run0_eq

def box12134_2_gram75 : Tree 12 := .close 11 0x917491a791a4a19497a39783a1839183817387a3a893
private theorem box12134_2_gram75_checked : box12134_2_gram75.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram74_left = true :=
  Tree.checkToFrom_close_eq box12134_2_gram75_run (by decide +kernel)

private def box12134_2_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram74_right.bind (run row12134Orientation.signs 7 0xa3b9b3a9b3944310403143a9b3a7))).map Grid.toRows)
private def box12134_2_gram76_run0 : Option (Grid 12) := box12134_2_gram76_run0Rows.map Grid.ofRows
private theorem box12134_2_gram76_run0_eq : (box12134_2_gram74_right.bind (run row12134Orientation.signs 7 0xa3b9b3a9b3944310403143a9b3a7)) = box12134_2_gram76_run0 := by decide +kernel

private theorem box12134_2_gram76_run : box12134_2_gram74_right.bind (run row12134Orientation.signs 7 0xa3b9b3a9b3944310403143a9b3a7) = box12134_2_gram76_run0 :=
  box12134_2_gram76_run0_eq

def box12134_2_gram76 : Tree 12 := .close 7 0xa3b9b3a9b3944310403143a9b3a7
private theorem box12134_2_gram76_checked : box12134_2_gram76.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram74_right = true :=
  Tree.checkToFrom_close_eq box12134_2_gram76_run (by decide +kernel)

def box12134_2_gram74 : Tree 12 := .split 0 0x0 3 10 (-86682027774671) box12134_2_gram75 box12134_2_gram76
private theorem box12134_2_gram74_checked : box12134_2_gram74.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram73_left = true :=
  Tree.checkToFrom_split_eq box12134_2_gram74_run box12134_2_gram74_left_eq box12134_2_gram74_right_eq box12134_2_gram75_checked box12134_2_gram76_checked

private def box12134_2_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram73_right.bind (run row12134Orientation.signs 5 0x817343a987a3a8938193))).map Grid.toRows)
private def box12134_2_gram77_run0 : Option (Grid 12) := box12134_2_gram77_run0Rows.map Grid.ofRows
private theorem box12134_2_gram77_run0_eq : (box12134_2_gram73_right.bind (run row12134Orientation.signs 5 0x817343a987a3a8938193)) = box12134_2_gram77_run0 := by decide +kernel

private theorem box12134_2_gram77_run : box12134_2_gram73_right.bind (run row12134Orientation.signs 5 0x817343a987a3a8938193) = box12134_2_gram77_run0 :=
  box12134_2_gram77_run0_eq

private def box12134_2_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram77_run0 0 0 3 10 (-86682027774671) false).map Grid.toRows)
private def box12134_2_gram77_left : Option (Grid 12) := box12134_2_gram77_leftRows.map Grid.ofRows
private theorem box12134_2_gram77_left_eq : splitChild? row12134Orientation.signs box12134_2_gram77_run0 0 0 3 10 (-86682027774671) false = box12134_2_gram77_left := by decide +kernel

private def box12134_2_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram77_run0 0 0 3 10 (-86682027774671) true).map Grid.toRows)
private def box12134_2_gram77_right : Option (Grid 12) := box12134_2_gram77_rightRows.map Grid.ofRows
private theorem box12134_2_gram77_right_eq : splitChild? row12134Orientation.signs box12134_2_gram77_run0 0 0 3 10 (-86682027774671) true = box12134_2_gram77_right := by decide +kernel

private def box12134_2_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram77_left.bind (run row12134Orientation.signs 20 0xa930a31090a4a09490a3a093a0319031403143bab394a19491838173a0737081b3a743a787a3a893))).map Grid.toRows)
private def box12134_2_gram78_run0 : Option (Grid 12) := box12134_2_gram78_run0Rows.map Grid.ofRows
private theorem box12134_2_gram78_run0_eq : (box12134_2_gram77_left.bind (run row12134Orientation.signs 20 0xa930a31090a4a09490a3a093a0319031403143bab394a19491838173a0737081b3a743a787a3a893)) = box12134_2_gram78_run0 := by decide +kernel

private theorem box12134_2_gram78_run : box12134_2_gram77_left.bind (run row12134Orientation.signs 20 0xa930a31090a4a09490a3a093a0319031403143bab394a19491838173a0737081b3a743a787a3a893) = box12134_2_gram78_run0 :=
  box12134_2_gram78_run0_eq

def box12134_2_gram78 : Tree 12 := .close 20 0xa930a31090a4a09490a3a093a0319031403143bab394a19491838173a0737081b3a743a787a3a893
private theorem box12134_2_gram78_checked : box12134_2_gram78.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram77_left = true :=
  Tree.checkToFrom_close_eq box12134_2_gram78_run (by decide +kernel)

private def box12134_2_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram77_right.bind (run row12134Orientation.signs 32 0xa91091a7a194a094917497a390a3a0939783a073403187409130431090a4708490a38493a073a04140314310a194918370838173403143ba43a9b3a787a3a893))).map Grid.toRows)
private def box12134_2_gram79_run0 : Option (Grid 12) := box12134_2_gram79_run0Rows.map Grid.ofRows
private theorem box12134_2_gram79_run0_eq : (box12134_2_gram77_right.bind (run row12134Orientation.signs 32 0xa91091a7a194a094917497a390a3a0939783a073403187409130431090a4708490a38493a073a04140314310a194918370838173403143ba43a9b3a787a3a893)) = box12134_2_gram79_run0 := by decide +kernel

private theorem box12134_2_gram79_run : box12134_2_gram77_right.bind (run row12134Orientation.signs 32 0xa91091a7a194a094917497a390a3a0939783a073403187409130431090a4708490a38493a073a04140314310a194918370838173403143ba43a9b3a787a3a893) = box12134_2_gram79_run0 :=
  box12134_2_gram79_run0_eq

def box12134_2_gram79 : Tree 12 := .close 32 0xa91091a7a194a094917497a390a3a0939783a073403187409130431090a4708490a38493a073a04140314310a194918370838173403143ba43a9b3a787a3a893
private theorem box12134_2_gram79_checked : box12134_2_gram79.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram77_right = true :=
  Tree.checkToFrom_close_eq box12134_2_gram79_run (by decide +kernel)

def box12134_2_gram77 : Tree 12 := .split 5 0x817343a987a3a8938193 3 10 (-86682027774671) box12134_2_gram78 box12134_2_gram79
private theorem box12134_2_gram77_checked : box12134_2_gram77.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram73_right = true :=
  Tree.checkToFrom_split_eq box12134_2_gram77_run box12134_2_gram77_left_eq box12134_2_gram77_right_eq box12134_2_gram78_checked box12134_2_gram79_checked

def box12134_2_gram73 : Tree 12 := .split 2 0x97bab4a9 3 9 (86682027774670) box12134_2_gram74 box12134_2_gram77
private theorem box12134_2_gram73_checked : box12134_2_gram73.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram72_left = true :=
  Tree.checkToFrom_split_eq box12134_2_gram73_run box12134_2_gram73_left_eq box12134_2_gram73_right_eq box12134_2_gram74_checked box12134_2_gram77_checked

private def box12134_2_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram72_right.bind (run row12134Orientation.signs 32 0xa09490a3a093a0734031431070a84398a09890a4a8948471403143bab4a84398a0938173a07370818471903187a381938173b3a7a8959174978397ba95ba84bab4a991a4a19487a3a893))).map Grid.toRows)
private def box12134_2_gram80_run0 : Option (Grid 12) := box12134_2_gram80_run0Rows.map Grid.ofRows
private theorem box12134_2_gram80_run0_eq : (box12134_2_gram72_right.bind (run row12134Orientation.signs 32 0xa09490a3a093a0734031431070a84398a09890a4a8948471403143bab4a84398a0938173a07370818471903187a381938173b3a7a8959174978397ba95ba84bab4a991a4a19487a3a893)) = box12134_2_gram80_run0 := by decide +kernel

private def box12134_2_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram80_run0.bind (run row12134Orientation.signs 5 0xa09490a3a093a0734031))).map Grid.toRows)
private def box12134_2_gram80_run32 : Option (Grid 12) := box12134_2_gram80_run32Rows.map Grid.ofRows
private theorem box12134_2_gram80_run32_eq : (box12134_2_gram80_run0.bind (run row12134Orientation.signs 5 0xa09490a3a093a0734031)) = box12134_2_gram80_run32 := by decide +kernel

private theorem box12134_2_gram80_run : box12134_2_gram72_right.bind (run row12134Orientation.signs 37 0xa09490a3a093a0734031431070a84398a09890a4a8948471403143bab4a84398a0938173a07370818471903187a381938173b3a7a8959174978397ba95ba84bab4a991a4a19487a3a893) = box12134_2_gram80_run32 :=
  run_from_eq row12134Orientation.signs 32 5 0xa09490a3a093a0734031431070a84398a09890a4a8948471403143bab4a84398a0938173a07370818471903187a381938173b3a7a8959174978397ba95ba84bab4a991a4a19487a3a893 box12134_2_gram80_run0_eq (box12134_2_gram80_run32_eq)

def box12134_2_gram80 : Tree 12 := .close 37 0xa09490a3a093a0734031431070a84398a09890a4a8948471403143bab4a84398a0938173a07370818471903187a381938173b3a7a8959174978397ba95ba84bab4a991a4a19487a3a893
private theorem box12134_2_gram80_checked : box12134_2_gram80.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram72_right = true :=
  Tree.checkToFrom_close_eq box12134_2_gram80_run (by decide +kernel)

def box12134_2_gram72 : Tree 12 := .split 0 0x0 9 10 (157610525625455) box12134_2_gram73 box12134_2_gram80
private theorem box12134_2_gram72_checked : box12134_2_gram72.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram71_left = true :=
  Tree.checkToFrom_split_eq box12134_2_gram72_run box12134_2_gram72_left_eq box12134_2_gram72_right_eq box12134_2_gram73_checked box12134_2_gram80_checked

private def box12134_2_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram71_right.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_2_gram81_run0 : Option (Grid 12) := box12134_2_gram81_run0Rows.map Grid.ofRows
private theorem box12134_2_gram81_run0_eq : (box12134_2_gram71_right.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_2_gram81_run0 := by decide +kernel

private theorem box12134_2_gram81_run : box12134_2_gram71_right.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_2_gram81_run0 :=
  box12134_2_gram81_run0_eq

private def box12134_2_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram81_run0 0 0 9 10 (157610525625455) false).map Grid.toRows)
private def box12134_2_gram81_left : Option (Grid 12) := box12134_2_gram81_leftRows.map Grid.ofRows
private theorem box12134_2_gram81_left_eq : splitChild? row12134Orientation.signs box12134_2_gram81_run0 0 0 9 10 (157610525625455) false = box12134_2_gram81_left := by decide +kernel

private def box12134_2_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram81_run0 0 0 9 10 (157610525625455) true).map Grid.toRows)
private def box12134_2_gram81_right : Option (Grid 12) := box12134_2_gram81_rightRows.map Grid.ofRows
private theorem box12134_2_gram81_right_eq : splitChild? row12134Orientation.signs box12134_2_gram81_run0 0 0 9 10 (157610525625455) true = box12134_2_gram81_right := by decide +kernel

private def box12134_2_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram81_left.bind (run row12134Orientation.signs 18 0xa394431093ba43bab3a9b3a7b765b394a39475a340314310a394403143104031b4a943a9))).map Grid.toRows)
private def box12134_2_gram82_run0 : Option (Grid 12) := box12134_2_gram82_run0Rows.map Grid.ofRows
private theorem box12134_2_gram82_run0_eq : (box12134_2_gram81_left.bind (run row12134Orientation.signs 18 0xa394431093ba43bab3a9b3a7b765b394a39475a340314310a394403143104031b4a943a9)) = box12134_2_gram82_run0 := by decide +kernel

private theorem box12134_2_gram82_run : box12134_2_gram81_left.bind (run row12134Orientation.signs 18 0xa394431093ba43bab3a9b3a7b765b394a39475a340314310a394403143104031b4a943a9) = box12134_2_gram82_run0 :=
  box12134_2_gram82_run0_eq

def box12134_2_gram82 : Tree 12 := .close 18 0xa394431093ba43bab3a9b3a7b765b394a39475a340314310a394403143104031b4a943a9
private theorem box12134_2_gram82_checked : box12134_2_gram82.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram81_left = true :=
  Tree.checkToFrom_close_eq box12134_2_gram82_run (by decide +kernel)

private def box12134_2_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram81_right.bind (run row12134Orientation.signs 7 0x917497ba95ba43a991a4a19497a3))).map Grid.toRows)
private def box12134_2_gram83_run0 : Option (Grid 12) := box12134_2_gram83_run0Rows.map Grid.ofRows
private theorem box12134_2_gram83_run0_eq : (box12134_2_gram81_right.bind (run row12134Orientation.signs 7 0x917497ba95ba43a991a4a19497a3)) = box12134_2_gram83_run0 := by decide +kernel

private theorem box12134_2_gram83_run : box12134_2_gram81_right.bind (run row12134Orientation.signs 7 0x917497ba95ba43a991a4a19497a3) = box12134_2_gram83_run0 :=
  box12134_2_gram83_run0_eq

private def box12134_2_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram83_run0 0 0 3 9 (86682027774670) false).map Grid.toRows)
private def box12134_2_gram83_left : Option (Grid 12) := box12134_2_gram83_leftRows.map Grid.ofRows
private theorem box12134_2_gram83_left_eq : splitChild? row12134Orientation.signs box12134_2_gram83_run0 0 0 3 9 (86682027774670) false = box12134_2_gram83_left := by decide +kernel

private def box12134_2_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram83_run0 0 0 3 9 (86682027774670) true).map Grid.toRows)
private def box12134_2_gram83_right : Option (Grid 12) := box12134_2_gram83_rightRows.map Grid.ofRows
private theorem box12134_2_gram83_right_eq : splitChild? row12134Orientation.signs box12134_2_gram83_run0 0 0 3 9 (86682027774670) true = box12134_2_gram83_right := by decide +kernel

private def box12134_2_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram83_left.bind (run row12134Orientation.signs 21 0xa3b9b3a7b395b394a3944310b495b76575a340319580431054bab4a943a953a85398a893a98390314031))).map Grid.toRows)
private def box12134_2_gram84_run0 : Option (Grid 12) := box12134_2_gram84_run0Rows.map Grid.ofRows
private theorem box12134_2_gram84_run0_eq : (box12134_2_gram83_left.bind (run row12134Orientation.signs 21 0xa3b9b3a7b395b394a3944310b495b76575a340319580431054bab4a943a953a85398a893a98390314031)) = box12134_2_gram84_run0 := by decide +kernel

private theorem box12134_2_gram84_run : box12134_2_gram83_left.bind (run row12134Orientation.signs 21 0xa3b9b3a7b395b394a3944310b495b76575a340319580431054bab4a943a953a85398a893a98390314031) = box12134_2_gram84_run0 :=
  box12134_2_gram84_run0_eq

def box12134_2_gram84 : Tree 12 := .close 21 0xa3b9b3a7b395b394a3944310b495b76575a340319580431054bab4a943a953a85398a893a98390314031
private theorem box12134_2_gram84_checked : box12134_2_gram84.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram83_left = true :=
  Tree.checkToFrom_close_eq box12134_2_gram84_run (by decide +kernel)

private def box12134_2_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram83_right.bind (run row12134Orientation.signs 32 0xb3955398819340319580903191749783874097bab765a19475a384934310b3985398b89570814031958043109031403143109174819397834031431043a987a3a893a09390314031))).map Grid.toRows)
private def box12134_2_gram85_run0 : Option (Grid 12) := box12134_2_gram85_run0Rows.map Grid.ofRows
private theorem box12134_2_gram85_run0_eq : (box12134_2_gram83_right.bind (run row12134Orientation.signs 32 0xb3955398819340319580903191749783874097bab765a19475a384934310b3985398b89570814031958043109031403143109174819397834031431043a987a3a893a09390314031)) = box12134_2_gram85_run0 := by decide +kernel

private def box12134_2_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram85_run0.bind (run row12134Orientation.signs 4 0xb395539881934031))).map Grid.toRows)
private def box12134_2_gram85_run32 : Option (Grid 12) := box12134_2_gram85_run32Rows.map Grid.ofRows
private theorem box12134_2_gram85_run32_eq : (box12134_2_gram85_run0.bind (run row12134Orientation.signs 4 0xb395539881934031)) = box12134_2_gram85_run32 := by decide +kernel

private theorem box12134_2_gram85_run : box12134_2_gram83_right.bind (run row12134Orientation.signs 36 0xb3955398819340319580903191749783874097bab765a19475a384934310b3985398b89570814031958043109031403143109174819397834031431043a987a3a893a09390314031) = box12134_2_gram85_run32 :=
  run_from_eq row12134Orientation.signs 32 4 0xb3955398819340319580903191749783874097bab765a19475a384934310b3985398b89570814031958043109031403143109174819397834031431043a987a3a893a09390314031 box12134_2_gram85_run0_eq (box12134_2_gram85_run32_eq)

private def box12134_2_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram85_run32 0 0 3 10 (-39396362540815) false).map Grid.toRows)
private def box12134_2_gram85_left : Option (Grid 12) := box12134_2_gram85_leftRows.map Grid.ofRows
private theorem box12134_2_gram85_left_eq : splitChild? row12134Orientation.signs box12134_2_gram85_run32 0 0 3 10 (-39396362540815) false = box12134_2_gram85_left := by decide +kernel

private def box12134_2_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_2_gram85_run32 0 0 3 10 (-39396362540815) true).map Grid.toRows)
private def box12134_2_gram85_right : Option (Grid 12) := box12134_2_gram85_rightRows.map Grid.ofRows
private theorem box12134_2_gram85_right_eq : splitChild? row12134Orientation.signs box12134_2_gram85_run32 0 0 3 10 (-39396362540815) true = box12134_2_gram85_right := by decide +kernel

private def box12134_2_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram85_left.bind (run row12134Orientation.signs 26 0x817487a38493748381734381873184a0a890431093baa098b3a790a48174b7a387a390a380a3a893a983a073a081708140314310))).map Grid.toRows)
private def box12134_2_gram86_run0 : Option (Grid 12) := box12134_2_gram86_run0Rows.map Grid.ofRows
private theorem box12134_2_gram86_run0_eq : (box12134_2_gram85_left.bind (run row12134Orientation.signs 26 0x817487a38493748381734381873184a0a890431093baa098b3a790a48174b7a387a390a380a3a893a983a073a081708140314310)) = box12134_2_gram86_run0 := by decide +kernel

private theorem box12134_2_gram86_run : box12134_2_gram85_left.bind (run row12134Orientation.signs 26 0x817487a38493748381734381873184a0a890431093baa098b3a790a48174b7a387a390a380a3a893a983a073a081708140314310) = box12134_2_gram86_run0 :=
  box12134_2_gram86_run0_eq

def box12134_2_gram86 : Tree 12 := .close 26 0x817487a38493748381734381873184a0a890431093baa098b3a790a48174b7a387a390a380a3a893a983a073a081708140314310
private theorem box12134_2_gram86_checked : box12134_2_gram86.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram85_left = true :=
  Tree.checkToFrom_close_eq box12134_2_gram86_run (by decide +kernel)

private def box12134_2_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_2_gram85_right.bind (run row12134Orientation.signs 5 0xa3b9b3a7a394b7a3a983))).map Grid.toRows)
private def box12134_2_gram87_run0 : Option (Grid 12) := box12134_2_gram87_run0Rows.map Grid.ofRows
private theorem box12134_2_gram87_run0_eq : (box12134_2_gram85_right.bind (run row12134Orientation.signs 5 0xa3b9b3a7a394b7a3a983)) = box12134_2_gram87_run0 := by decide +kernel

private theorem box12134_2_gram87_run : box12134_2_gram85_right.bind (run row12134Orientation.signs 5 0xa3b9b3a7a394b7a3a983) = box12134_2_gram87_run0 :=
  box12134_2_gram87_run0_eq

def box12134_2_gram87 : Tree 12 := .close 5 0xa3b9b3a7a394b7a3a983
private theorem box12134_2_gram87_checked : box12134_2_gram87.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram85_right = true :=
  Tree.checkToFrom_close_eq box12134_2_gram87_run (by decide +kernel)

def box12134_2_gram85 : Tree 12 := .split 36 0xb3955398819340319580903191749783874097bab765a19475a384934310b3985398b89570814031958043109031403143109174819397834031431043a987a3a893a09390314031 3 10 (-39396362540815) box12134_2_gram86 box12134_2_gram87
private theorem box12134_2_gram85_checked : box12134_2_gram85.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram83_right = true :=
  Tree.checkToFrom_split_eq box12134_2_gram85_run box12134_2_gram85_left_eq box12134_2_gram85_right_eq box12134_2_gram86_checked box12134_2_gram87_checked

def box12134_2_gram83 : Tree 12 := .split 7 0x917497ba95ba43a991a4a19497a3 3 9 (86682027774670) box12134_2_gram84 box12134_2_gram85
private theorem box12134_2_gram83_checked : box12134_2_gram83.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram81_right = true :=
  Tree.checkToFrom_split_eq box12134_2_gram83_run box12134_2_gram83_left_eq box12134_2_gram83_right_eq box12134_2_gram84_checked box12134_2_gram85_checked

def box12134_2_gram81 : Tree 12 := .split 1 0xb3a7 9 10 (157610525625455) box12134_2_gram82 box12134_2_gram83
private theorem box12134_2_gram81_checked : box12134_2_gram81.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram71_right = true :=
  Tree.checkToFrom_split_eq box12134_2_gram81_run box12134_2_gram81_left_eq box12134_2_gram81_right_eq box12134_2_gram82_checked box12134_2_gram83_checked

def box12134_2_gram71 : Tree 12 := .split 0 0x0 3 10 (-63039195157743) box12134_2_gram72 box12134_2_gram81
private theorem box12134_2_gram71_checked : box12134_2_gram71.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram59_right = true :=
  Tree.checkToFrom_split_eq box12134_2_gram71_run box12134_2_gram71_left_eq box12134_2_gram71_right_eq box12134_2_gram72_checked box12134_2_gram81_checked

def box12134_2_gram59 : Tree 12 := .split 1 0x91a4 3 9 (63039195157742) box12134_2_gram60 box12134_2_gram71
private theorem box12134_2_gram59_checked : box12134_2_gram59.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram37_right = true :=
  Tree.checkToFrom_split_eq box12134_2_gram59_run box12134_2_gram59_left_eq box12134_2_gram59_right_eq box12134_2_gram60_checked box12134_2_gram71_checked

def box12134_2_gram37 : Tree 12 := .split 0 0x0 9 10 (110324860391599) box12134_2_gram38 box12134_2_gram59
theorem box12134_2_gram37_checked : box12134_2_gram37.checkToFrom row12134Orientation.signs (fun _ => false) box12134_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box12134_2_gram37_run box12134_2_gram37_left_eq box12134_2_gram37_right_eq box12134_2_gram38_checked box12134_2_gram59_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
