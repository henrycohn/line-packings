module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box00.Bounds

/-! # Gram checks for row 12134 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12134_0_gram39_run : box12134_0_gram1_right.bind (run row12134Orientation.signs 0 0x0) = box12134_0_gram1_right :=
  run_from_zero row12134Orientation.signs 0 box12134_0_gram1_right

private def box12134_0_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram1_right 0 0 9 10 (108883598559678) false).map Grid.toRows)
private def box12134_0_gram39_left : Option (Grid 12) := box12134_0_gram39_leftRows.map Grid.ofRows
private theorem box12134_0_gram39_left_eq : splitChild? row12134Orientation.signs box12134_0_gram1_right 0 0 9 10 (108883598559678) false = box12134_0_gram39_left := by decide +kernel

private def box12134_0_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram1_right 0 0 9 10 (108883598559678) true).map Grid.toRows)
private def box12134_0_gram39_right : Option (Grid 12) := box12134_0_gram39_rightRows.map Grid.ofRows
private theorem box12134_0_gram39_right_eq : splitChild? row12134Orientation.signs box12134_0_gram1_right 0 0 9 10 (108883598559678) true = box12134_0_gram39_right := by decide +kernel

private def box12134_0_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram39_left.bind (run row12134Orientation.signs 2 0xb4a997a4))).map Grid.toRows)
private def box12134_0_gram40_run0 : Option (Grid 12) := box12134_0_gram40_run0Rows.map Grid.ofRows
private theorem box12134_0_gram40_run0_eq : (box12134_0_gram39_left.bind (run row12134Orientation.signs 2 0xb4a997a4)) = box12134_0_gram40_run0 := by decide +kernel

private theorem box12134_0_gram40_run : box12134_0_gram39_left.bind (run row12134Orientation.signs 2 0xb4a997a4) = box12134_0_gram40_run0 :=
  box12134_0_gram40_run0_eq

private def box12134_0_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram40_run0 0 0 3 9 (61246738316794) false).map Grid.toRows)
private def box12134_0_gram40_left : Option (Grid 12) := box12134_0_gram40_leftRows.map Grid.ofRows
private theorem box12134_0_gram40_left_eq : splitChild? row12134Orientation.signs box12134_0_gram40_run0 0 0 3 9 (61246738316794) false = box12134_0_gram40_left := by decide +kernel

private def box12134_0_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram40_run0 0 0 3 9 (61246738316794) true).map Grid.toRows)
private def box12134_0_gram40_right : Option (Grid 12) := box12134_0_gram40_rightRows.map Grid.ofRows
private theorem box12134_0_gram40_right_eq : splitChild? row12134Orientation.signs box12134_0_gram40_run0 0 0 3 9 (61246738316794) true = box12134_0_gram40_right := by decide +kernel

private def box12134_0_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram40_left.bind (run row12134Orientation.signs 2 0xb3989083))).map Grid.toRows)
private def box12134_0_gram41_run0 : Option (Grid 12) := box12134_0_gram41_run0Rows.map Grid.ofRows
private theorem box12134_0_gram41_run0_eq : (box12134_0_gram40_left.bind (run row12134Orientation.signs 2 0xb3989083)) = box12134_0_gram41_run0 := by decide +kernel

private theorem box12134_0_gram41_run : box12134_0_gram40_left.bind (run row12134Orientation.signs 2 0xb3989083) = box12134_0_gram41_run0 :=
  box12134_0_gram41_run0_eq

private def box12134_0_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram41_run0 0 0 3 10 (-61246738316794) false).map Grid.toRows)
private def box12134_0_gram41_left : Option (Grid 12) := box12134_0_gram41_leftRows.map Grid.ofRows
private theorem box12134_0_gram41_left_eq : splitChild? row12134Orientation.signs box12134_0_gram41_run0 0 0 3 10 (-61246738316794) false = box12134_0_gram41_left := by decide +kernel

private def box12134_0_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram41_run0 0 0 3 10 (-61246738316794) true).map Grid.toRows)
private def box12134_0_gram41_right : Option (Grid 12) := box12134_0_gram41_rightRows.map Grid.ofRows
private theorem box12134_0_gram41_right_eq : splitChild? row12134Orientation.signs box12134_0_gram41_run0 0 0 3 10 (-61246738316794) true = box12134_0_gram41_right := by decide +kernel

private def box12134_0_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram41_left.bind (run row12134Orientation.signs 10 0x40314310403143109783403143b9b3a787a3a893))).map Grid.toRows)
private def box12134_0_gram42_run0 : Option (Grid 12) := box12134_0_gram42_run0Rows.map Grid.ofRows
private theorem box12134_0_gram42_run0_eq : (box12134_0_gram41_left.bind (run row12134Orientation.signs 10 0x40314310403143109783403143b9b3a787a3a893)) = box12134_0_gram42_run0 := by decide +kernel

private theorem box12134_0_gram42_run : box12134_0_gram41_left.bind (run row12134Orientation.signs 10 0x40314310403143109783403143b9b3a787a3a893) = box12134_0_gram42_run0 :=
  box12134_0_gram42_run0_eq

private def box12134_0_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram42_run0 0 0 9 10 (61246738316794) false).map Grid.toRows)
private def box12134_0_gram42_left : Option (Grid 12) := box12134_0_gram42_leftRows.map Grid.ofRows
private theorem box12134_0_gram42_left_eq : splitChild? row12134Orientation.signs box12134_0_gram42_run0 0 0 9 10 (61246738316794) false = box12134_0_gram42_left := by decide +kernel

private def box12134_0_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram42_run0 0 0 9 10 (61246738316794) true).map Grid.toRows)
private def box12134_0_gram42_right : Option (Grid 12) := box12134_0_gram42_rightRows.map Grid.ofRows
private theorem box12134_0_gram42_right_eq : splitChild? row12134Orientation.signs box12134_0_gram42_run0 0 0 9 10 (61246738316794) true = box12134_0_gram42_right := by decide +kernel

private def box12134_0_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram42_left.bind (run row12134Orientation.signs 18 0x304143baa3b9b3a9b3a7b765a9b4b7a975a9b4a9a9b4b39497a39580b4a997a490434310))).map Grid.toRows)
private def box12134_0_gram43_run0 : Option (Grid 12) := box12134_0_gram43_run0Rows.map Grid.ofRows
private theorem box12134_0_gram43_run0_eq : (box12134_0_gram42_left.bind (run row12134Orientation.signs 18 0x304143baa3b9b3a9b3a7b765a9b4b7a975a9b4a9a9b4b39497a39580b4a997a490434310)) = box12134_0_gram43_run0 := by decide +kernel

private theorem box12134_0_gram43_run : box12134_0_gram42_left.bind (run row12134Orientation.signs 18 0x304143baa3b9b3a9b3a7b765a9b4b7a975a9b4a9a9b4b39497a39580b4a997a490434310) = box12134_0_gram43_run0 :=
  box12134_0_gram43_run0_eq

def box12134_0_gram43 : Tree 12 := .close 18 0x304143baa3b9b3a9b3a7b765a9b4b7a975a9b4a9a9b4b39497a39580b4a997a490434310
private theorem box12134_0_gram43_checked : box12134_0_gram43.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram42_left = true :=
  Tree.checkToFrom_close_eq box12134_0_gram43_run (by decide +kernel)

private def box12134_0_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram42_right.bind (run row12134Orientation.signs 13 0xb3a7b794b49397838740431093ba84b9a3b9b3a9b39487a3a893))).map Grid.toRows)
private def box12134_0_gram44_run0 : Option (Grid 12) := box12134_0_gram44_run0Rows.map Grid.ofRows
private theorem box12134_0_gram44_run0_eq : (box12134_0_gram42_right.bind (run row12134Orientation.signs 13 0xb3a7b794b49397838740431093ba84b9a3b9b3a9b39487a3a893)) = box12134_0_gram44_run0 := by decide +kernel

private theorem box12134_0_gram44_run : box12134_0_gram42_right.bind (run row12134Orientation.signs 13 0xb3a7b794b49397838740431093ba84b9a3b9b3a9b39487a3a893) = box12134_0_gram44_run0 :=
  box12134_0_gram44_run0_eq

def box12134_0_gram44 : Tree 12 := .close 13 0xb3a7b794b49397838740431093ba84b9a3b9b3a9b39487a3a893
private theorem box12134_0_gram44_checked : box12134_0_gram44.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram42_right = true :=
  Tree.checkToFrom_close_eq box12134_0_gram44_run (by decide +kernel)

def box12134_0_gram42 : Tree 12 := .split 10 0x40314310403143109783403143b9b3a787a3a893 9 10 (61246738316794) box12134_0_gram43 box12134_0_gram44
private theorem box12134_0_gram42_checked : box12134_0_gram42.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram41_left = true :=
  Tree.checkToFrom_split_eq box12134_0_gram42_run box12134_0_gram42_left_eq box12134_0_gram42_right_eq box12134_0_gram43_checked box12134_0_gram44_checked

private def box12134_0_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram41_right.bind (run row12134Orientation.signs 26 0x84b995b8b894b394b493849370434031431084b94031431043bab0a4b394a0744031431043bab39440314310403143b9b3a7a073))).map Grid.toRows)
private def box12134_0_gram45_run0 : Option (Grid 12) := box12134_0_gram45_run0Rows.map Grid.ofRows
private theorem box12134_0_gram45_run0_eq : (box12134_0_gram41_right.bind (run row12134Orientation.signs 26 0x84b995b8b894b394b493849370434031431084b94031431043bab0a4b394a0744031431043bab39440314310403143b9b3a7a073)) = box12134_0_gram45_run0 := by decide +kernel

private theorem box12134_0_gram45_run : box12134_0_gram41_right.bind (run row12134Orientation.signs 26 0x84b995b8b894b394b493849370434031431084b94031431043bab0a4b394a0744031431043bab39440314310403143b9b3a7a073) = box12134_0_gram45_run0 :=
  box12134_0_gram45_run0_eq

private def box12134_0_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram45_run0 0 0 9 10 (61246738316794) false).map Grid.toRows)
private def box12134_0_gram45_left : Option (Grid 12) := box12134_0_gram45_leftRows.map Grid.ofRows
private theorem box12134_0_gram45_left_eq : splitChild? row12134Orientation.signs box12134_0_gram45_run0 0 0 9 10 (61246738316794) false = box12134_0_gram45_left := by decide +kernel

private def box12134_0_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram45_run0 0 0 9 10 (61246738316794) true).map Grid.toRows)
private def box12134_0_gram45_right : Option (Grid 12) := box12134_0_gram45_rightRows.map Grid.ofRows
private theorem box12134_0_gram45_right_eq : splitChild? row12134Orientation.signs box12134_0_gram45_run0 0 0 9 10 (61246738316794) true = box12134_0_gram45_right := by decide +kernel

private def box12134_0_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram45_left.bind (run row12134Orientation.signs 28 0xb076b7a4b0847084807474837043403184b9b4a9b765a9b4b894758384738740431084b9b4a953a995b85398b894b4938473403187404310))).map Grid.toRows)
private def box12134_0_gram46_run0 : Option (Grid 12) := box12134_0_gram46_run0Rows.map Grid.ofRows
private theorem box12134_0_gram46_run0_eq : (box12134_0_gram45_left.bind (run row12134Orientation.signs 28 0xb076b7a4b0847084807474837043403184b9b4a9b765a9b4b894758384738740431084b9b4a953a995b85398b894b4938473403187404310)) = box12134_0_gram46_run0 := by decide +kernel

private theorem box12134_0_gram46_run : box12134_0_gram45_left.bind (run row12134Orientation.signs 28 0xb076b7a4b0847084807474837043403184b9b4a9b765a9b4b894758384738740431084b9b4a953a995b85398b894b4938473403187404310) = box12134_0_gram46_run0 :=
  box12134_0_gram46_run0_eq

def box12134_0_gram46 : Tree 12 := .close 28 0xb076b7a4b0847084807474837043403184b9b4a9b765a9b4b894758384738740431084b9b4a953a995b85398b894b4938473403187404310
private theorem box12134_0_gram46_checked : box12134_0_gram46.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram45_left = true :=
  Tree.checkToFrom_close_eq box12134_0_gram46_run (by decide +kernel)

private def box12134_0_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram45_right.bind (run row12134Orientation.signs 8 0x431084b9b49340318740431040314310))).map Grid.toRows)
private def box12134_0_gram47_run0 : Option (Grid 12) := box12134_0_gram47_run0Rows.map Grid.ofRows
private theorem box12134_0_gram47_run0_eq : (box12134_0_gram45_right.bind (run row12134Orientation.signs 8 0x431084b9b49340318740431040314310)) = box12134_0_gram47_run0 := by decide +kernel

private theorem box12134_0_gram47_run : box12134_0_gram45_right.bind (run row12134Orientation.signs 8 0x431084b9b49340318740431040314310) = box12134_0_gram47_run0 :=
  box12134_0_gram47_run0_eq

private def box12134_0_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram47_run0 0 0 3 9 (37428308195352) false).map Grid.toRows)
private def box12134_0_gram47_left : Option (Grid 12) := box12134_0_gram47_leftRows.map Grid.ofRows
private theorem box12134_0_gram47_left_eq : splitChild? row12134Orientation.signs box12134_0_gram47_run0 0 0 3 9 (37428308195352) false = box12134_0_gram47_left := by decide +kernel

private def box12134_0_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram47_run0 0 0 3 9 (37428308195352) true).map Grid.toRows)
private def box12134_0_gram47_right : Option (Grid 12) := box12134_0_gram47_rightRows.map Grid.ofRows
private theorem box12134_0_gram47_right_eq : splitChild? row12134Orientation.signs box12134_0_gram47_run0 0 0 3 9 (37428308195352) true = box12134_0_gram47_right := by decide +kernel

private def box12134_0_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram47_left.bind (run row12134Orientation.signs 16 0xb076b0847084b7a384937043403184b943b9b3984398b89487a3a893b4938493))).map Grid.toRows)
private def box12134_0_gram48_run0 : Option (Grid 12) := box12134_0_gram48_run0Rows.map Grid.ofRows
private theorem box12134_0_gram48_run0_eq : (box12134_0_gram47_left.bind (run row12134Orientation.signs 16 0xb076b0847084b7a384937043403184b943b9b3984398b89487a3a893b4938493)) = box12134_0_gram48_run0 := by decide +kernel

private theorem box12134_0_gram48_run : box12134_0_gram47_left.bind (run row12134Orientation.signs 16 0xb076b0847084b7a384937043403184b943b9b3984398b89487a3a893b4938493) = box12134_0_gram48_run0 :=
  box12134_0_gram48_run0_eq

def box12134_0_gram48 : Tree 12 := .close 16 0xb076b0847084b7a384937043403184b943b9b3984398b89487a3a893b4938493
private theorem box12134_0_gram48_checked : box12134_0_gram48.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram47_left = true :=
  Tree.checkToFrom_close_eq box12134_0_gram48_run (by decide +kernel)

private def box12134_0_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram47_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794a394b4939783))).map Grid.toRows)
private def box12134_0_gram49_run0 : Option (Grid 12) := box12134_0_gram49_run0Rows.map Grid.ofRows
private theorem box12134_0_gram49_run0_eq : (box12134_0_gram47_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794a394b4939783)) = box12134_0_gram49_run0 := by decide +kernel

private theorem box12134_0_gram49_run : box12134_0_gram47_right.bind (run row12134Orientation.signs 7 0x304143b9b3a7b794a394b4939783) = box12134_0_gram49_run0 :=
  box12134_0_gram49_run0_eq

def box12134_0_gram49 : Tree 12 := .close 7 0x304143b9b3a7b794a394b4939783
private theorem box12134_0_gram49_checked : box12134_0_gram49.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram47_right = true :=
  Tree.checkToFrom_close_eq box12134_0_gram49_run (by decide +kernel)

def box12134_0_gram47 : Tree 12 := .split 8 0x431084b9b49340318740431040314310 3 9 (37428308195352) box12134_0_gram48 box12134_0_gram49
private theorem box12134_0_gram47_checked : box12134_0_gram47.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram45_right = true :=
  Tree.checkToFrom_split_eq box12134_0_gram47_run box12134_0_gram47_left_eq box12134_0_gram47_right_eq box12134_0_gram48_checked box12134_0_gram49_checked

def box12134_0_gram45 : Tree 12 := .split 26 0x84b995b8b894b394b493849370434031431084b94031431043bab0a4b394a0744031431043bab39440314310403143b9b3a7a073 9 10 (61246738316794) box12134_0_gram46 box12134_0_gram47
private theorem box12134_0_gram45_checked : box12134_0_gram45.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram41_right = true :=
  Tree.checkToFrom_split_eq box12134_0_gram45_run box12134_0_gram45_left_eq box12134_0_gram45_right_eq box12134_0_gram46_checked box12134_0_gram47_checked

def box12134_0_gram41 : Tree 12 := .split 2 0xb3989083 3 10 (-61246738316794) box12134_0_gram42 box12134_0_gram45
private theorem box12134_0_gram41_checked : box12134_0_gram41.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram40_left = true :=
  Tree.checkToFrom_split_eq box12134_0_gram41_run box12134_0_gram41_left_eq box12134_0_gram41_right_eq box12134_0_gram42_checked box12134_0_gram45_checked

private theorem box12134_0_gram50_run : box12134_0_gram40_right.bind (run row12134Orientation.signs 0 0x0) = box12134_0_gram40_right :=
  run_from_zero row12134Orientation.signs 0 box12134_0_gram40_right

private def box12134_0_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram40_right 0 0 3 10 (-61246738316794) false).map Grid.toRows)
private def box12134_0_gram50_left : Option (Grid 12) := box12134_0_gram50_leftRows.map Grid.ofRows
private theorem box12134_0_gram50_left_eq : splitChild? row12134Orientation.signs box12134_0_gram40_right 0 0 3 10 (-61246738316794) false = box12134_0_gram50_left := by decide +kernel

private def box12134_0_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram40_right 0 0 3 10 (-61246738316794) true).map Grid.toRows)
private def box12134_0_gram50_right : Option (Grid 12) := box12134_0_gram50_rightRows.map Grid.ofRows
private theorem box12134_0_gram50_right_eq : splitChild? row12134Orientation.signs box12134_0_gram40_right 0 0 3 10 (-61246738316794) true = box12134_0_gram50_right := by decide +kernel

private theorem box12134_0_gram51_run : box12134_0_gram50_left.bind (run row12134Orientation.signs 0 0x0) = box12134_0_gram50_left :=
  run_from_zero row12134Orientation.signs 0 box12134_0_gram50_left

private def box12134_0_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram50_left 0 0 9 10 (61246738316794) false).map Grid.toRows)
private def box12134_0_gram51_left : Option (Grid 12) := box12134_0_gram51_leftRows.map Grid.ofRows
private theorem box12134_0_gram51_left_eq : splitChild? row12134Orientation.signs box12134_0_gram50_left 0 0 9 10 (61246738316794) false = box12134_0_gram51_left := by decide +kernel

private def box12134_0_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram50_left 0 0 9 10 (61246738316794) true).map Grid.toRows)
private def box12134_0_gram51_right : Option (Grid 12) := box12134_0_gram51_rightRows.map Grid.ofRows
private theorem box12134_0_gram51_right_eq : splitChild? row12134Orientation.signs box12134_0_gram50_left 0 0 9 10 (61246738316794) true = box12134_0_gram51_right := by decide +kernel

private def box12134_0_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram51_left.bind (run row12134Orientation.signs 16 0x93a7a397a9b49783874084b9b4a9403143a9a9b4b8a9b4a9a9b4b4a997a4a893))).map Grid.toRows)
private def box12134_0_gram52_run0 : Option (Grid 12) := box12134_0_gram52_run0Rows.map Grid.ofRows
private theorem box12134_0_gram52_run0_eq : (box12134_0_gram51_left.bind (run row12134Orientation.signs 16 0x93a7a397a9b49783874084b9b4a9403143a9a9b4b8a9b4a9a9b4b4a997a4a893)) = box12134_0_gram52_run0 := by decide +kernel

private theorem box12134_0_gram52_run : box12134_0_gram51_left.bind (run row12134Orientation.signs 16 0x93a7a397a9b49783874084b9b4a9403143a9a9b4b8a9b4a9a9b4b4a997a4a893) = box12134_0_gram52_run0 :=
  box12134_0_gram52_run0_eq

def box12134_0_gram52 : Tree 12 := .close 16 0x93a7a397a9b49783874084b9b4a9403143a9a9b4b8a9b4a9a9b4b4a997a4a893
private theorem box12134_0_gram52_checked : box12134_0_gram52.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram51_left = true :=
  Tree.checkToFrom_close_eq box12134_0_gram52_run (by decide +kernel)

private def box12134_0_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram51_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_0_gram53_run0 : Option (Grid 12) := box12134_0_gram53_run0Rows.map Grid.ofRows
private theorem box12134_0_gram53_run0_eq : (box12134_0_gram51_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_0_gram53_run0 := by decide +kernel

private theorem box12134_0_gram53_run : box12134_0_gram51_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_0_gram53_run0 :=
  box12134_0_gram53_run0_eq

private def box12134_0_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram53_run0 0 0 3 9 (85065168438236) false).map Grid.toRows)
private def box12134_0_gram53_left : Option (Grid 12) := box12134_0_gram53_leftRows.map Grid.ofRows
private theorem box12134_0_gram53_left_eq : splitChild? row12134Orientation.signs box12134_0_gram53_run0 0 0 3 9 (85065168438236) false = box12134_0_gram53_left := by decide +kernel

private def box12134_0_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram53_run0 0 0 3 9 (85065168438236) true).map Grid.toRows)
private def box12134_0_gram53_right : Option (Grid 12) := box12134_0_gram53_rightRows.map Grid.ofRows
private theorem box12134_0_gram53_right_eq : splitChild? row12134Orientation.signs box12134_0_gram53_run0 0 0 3 9 (85065168438236) true = box12134_0_gram53_right := by decide +kernel

private def box12134_0_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram53_left.bind (run row12134Orientation.signs 16 0xb3a7b794b39497838740431084b9403143b9b3a7b794b394978343a987a3a893))).map Grid.toRows)
private def box12134_0_gram54_run0 : Option (Grid 12) := box12134_0_gram54_run0Rows.map Grid.ofRows
private theorem box12134_0_gram54_run0_eq : (box12134_0_gram53_left.bind (run row12134Orientation.signs 16 0xb3a7b794b39497838740431084b9403143b9b3a7b794b394978343a987a3a893)) = box12134_0_gram54_run0 := by decide +kernel

private theorem box12134_0_gram54_run : box12134_0_gram53_left.bind (run row12134Orientation.signs 16 0xb3a7b794b39497838740431084b9403143b9b3a7b794b394978343a987a3a893) = box12134_0_gram54_run0 :=
  box12134_0_gram54_run0_eq

def box12134_0_gram54 : Tree 12 := .close 16 0xb3a7b794b39497838740431084b9403143b9b3a7b794b394978343a987a3a893
private theorem box12134_0_gram54_checked : box12134_0_gram54.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram53_left = true :=
  Tree.checkToFrom_close_eq box12134_0_gram54_run (by decide +kernel)

private def box12134_0_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram53_right.bind (run row12134Orientation.signs 2 0x403143a9))).map Grid.toRows)
private def box12134_0_gram55_run0 : Option (Grid 12) := box12134_0_gram55_run0Rows.map Grid.ofRows
private theorem box12134_0_gram55_run0_eq : (box12134_0_gram53_right.bind (run row12134Orientation.signs 2 0x403143a9)) = box12134_0_gram55_run0 := by decide +kernel

private theorem box12134_0_gram55_run : box12134_0_gram53_right.bind (run row12134Orientation.signs 2 0x403143a9) = box12134_0_gram55_run0 :=
  box12134_0_gram55_run0_eq

private def box12134_0_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram55_run0 0 0 3 10 (-85065168438236) false).map Grid.toRows)
private def box12134_0_gram55_left : Option (Grid 12) := box12134_0_gram55_leftRows.map Grid.ofRows
private theorem box12134_0_gram55_left_eq : splitChild? row12134Orientation.signs box12134_0_gram55_run0 0 0 3 10 (-85065168438236) false = box12134_0_gram55_left := by decide +kernel

private def box12134_0_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram55_run0 0 0 3 10 (-85065168438236) true).map Grid.toRows)
private def box12134_0_gram55_right : Option (Grid 12) := box12134_0_gram55_rightRows.map Grid.ofRows
private theorem box12134_0_gram55_right_eq : splitChild? row12134Orientation.signs box12134_0_gram55_run0 0 0 3 10 (-85065168438236) true = box12134_0_gram55_right := by decide +kernel

private def box12134_0_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram55_left.bind (run row12134Orientation.signs 9 0x43b9b3a9b3a7b794a97497a3978387a3a893))).map Grid.toRows)
private def box12134_0_gram56_run0 : Option (Grid 12) := box12134_0_gram56_run0Rows.map Grid.ofRows
private theorem box12134_0_gram56_run0_eq : (box12134_0_gram55_left.bind (run row12134Orientation.signs 9 0x43b9b3a9b3a7b794a97497a3978387a3a893)) = box12134_0_gram56_run0 := by decide +kernel

private theorem box12134_0_gram56_run : box12134_0_gram55_left.bind (run row12134Orientation.signs 9 0x43b9b3a9b3a7b794a97497a3978387a3a893) = box12134_0_gram56_run0 :=
  box12134_0_gram56_run0_eq

def box12134_0_gram56 : Tree 12 := .close 9 0x43b9b3a9b3a7b794a97497a3978387a3a893
private theorem box12134_0_gram56_checked : box12134_0_gram56.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram55_left = true :=
  Tree.checkToFrom_close_eq box12134_0_gram56_run (by decide +kernel)

private def box12134_0_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram55_right.bind (run row12134Orientation.signs 12 0x431043b9b3a7b79497834031431043a987a3a89340314310))).map Grid.toRows)
private def box12134_0_gram57_run0 : Option (Grid 12) := box12134_0_gram57_run0Rows.map Grid.ofRows
private theorem box12134_0_gram57_run0_eq : (box12134_0_gram55_right.bind (run row12134Orientation.signs 12 0x431043b9b3a7b79497834031431043a987a3a89340314310)) = box12134_0_gram57_run0 := by decide +kernel

private theorem box12134_0_gram57_run : box12134_0_gram55_right.bind (run row12134Orientation.signs 12 0x431043b9b3a7b79497834031431043a987a3a89340314310) = box12134_0_gram57_run0 :=
  box12134_0_gram57_run0_eq

def box12134_0_gram57 : Tree 12 := .close 12 0x431043b9b3a7b79497834031431043a987a3a89340314310
private theorem box12134_0_gram57_checked : box12134_0_gram57.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram55_right = true :=
  Tree.checkToFrom_close_eq box12134_0_gram57_run (by decide +kernel)

def box12134_0_gram55 : Tree 12 := .split 2 0x403143a9 3 10 (-85065168438236) box12134_0_gram56 box12134_0_gram57
private theorem box12134_0_gram55_checked : box12134_0_gram55.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram53_right = true :=
  Tree.checkToFrom_split_eq box12134_0_gram55_run box12134_0_gram55_left_eq box12134_0_gram55_right_eq box12134_0_gram56_checked box12134_0_gram57_checked

def box12134_0_gram53 : Tree 12 := .split 1 0xb4a9 3 9 (85065168438236) box12134_0_gram54 box12134_0_gram55
private theorem box12134_0_gram53_checked : box12134_0_gram53.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram51_right = true :=
  Tree.checkToFrom_split_eq box12134_0_gram53_run box12134_0_gram53_left_eq box12134_0_gram53_right_eq box12134_0_gram54_checked box12134_0_gram55_checked

def box12134_0_gram51 : Tree 12 := .split 0 0x0 9 10 (61246738316794) box12134_0_gram52 box12134_0_gram53
private theorem box12134_0_gram51_checked : box12134_0_gram51.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram50_left = true :=
  Tree.checkToFrom_split_eq box12134_0_gram51_run box12134_0_gram51_left_eq box12134_0_gram51_right_eq box12134_0_gram52_checked box12134_0_gram53_checked

private def box12134_0_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram50_right.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_0_gram58_run0 : Option (Grid 12) := box12134_0_gram58_run0Rows.map Grid.ofRows
private theorem box12134_0_gram58_run0_eq : (box12134_0_gram50_right.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_0_gram58_run0 := by decide +kernel

private theorem box12134_0_gram58_run : box12134_0_gram50_right.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_0_gram58_run0 :=
  box12134_0_gram58_run0_eq

private def box12134_0_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram58_run0 0 0 9 10 (61246738316794) false).map Grid.toRows)
private def box12134_0_gram58_left : Option (Grid 12) := box12134_0_gram58_leftRows.map Grid.ofRows
private theorem box12134_0_gram58_left_eq : splitChild? row12134Orientation.signs box12134_0_gram58_run0 0 0 9 10 (61246738316794) false = box12134_0_gram58_left := by decide +kernel

private def box12134_0_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram58_run0 0 0 9 10 (61246738316794) true).map Grid.toRows)
private def box12134_0_gram58_right : Option (Grid 12) := box12134_0_gram58_rightRows.map Grid.ofRows
private theorem box12134_0_gram58_right_eq : splitChild? row12134Orientation.signs box12134_0_gram58_run0 0 0 9 10 (61246738316794) true = box12134_0_gram58_right := by decide +kernel

private def box12134_0_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram58_left.bind (run row12134Orientation.signs 32 0xb3a9b3a793a7a397a9b4a3949374978397438740431084b9b4a943a9a9b4b794b8a3978340314310b4a9b3a943a9a9b4b3944031b4a943a9a9b4b4a997a487a3a893))).map Grid.toRows)
private def box12134_0_gram59_run0 : Option (Grid 12) := box12134_0_gram59_run0Rows.map Grid.ofRows
private theorem box12134_0_gram59_run0_eq : (box12134_0_gram58_left.bind (run row12134Orientation.signs 32 0xb3a9b3a793a7a397a9b4a3949374978397438740431084b9b4a943a9a9b4b794b8a3978340314310b4a9b3a943a9a9b4b3944031b4a943a9a9b4b4a997a487a3a893)) = box12134_0_gram59_run0 := by decide +kernel

private def box12134_0_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram59_run0.bind (run row12134Orientation.signs 1 0xb3a9))).map Grid.toRows)
private def box12134_0_gram59_run32 : Option (Grid 12) := box12134_0_gram59_run32Rows.map Grid.ofRows
private theorem box12134_0_gram59_run32_eq : (box12134_0_gram59_run0.bind (run row12134Orientation.signs 1 0xb3a9)) = box12134_0_gram59_run32 := by decide +kernel

private theorem box12134_0_gram59_run : box12134_0_gram58_left.bind (run row12134Orientation.signs 33 0xb3a9b3a793a7a397a9b4a3949374978397438740431084b9b4a943a9a9b4b794b8a3978340314310b4a9b3a943a9a9b4b3944031b4a943a9a9b4b4a997a487a3a893) = box12134_0_gram59_run32 :=
  run_from_eq row12134Orientation.signs 32 1 0xb3a9b3a793a7a397a9b4a3949374978397438740431084b9b4a943a9a9b4b794b8a3978340314310b4a9b3a943a9a9b4b3944031b4a943a9a9b4b4a997a487a3a893 box12134_0_gram59_run0_eq (box12134_0_gram59_run32_eq)

def box12134_0_gram59 : Tree 12 := .close 33 0xb3a9b3a793a7a397a9b4a3949374978397438740431084b9b4a943a9a9b4b794b8a3978340314310b4a9b3a943a9a9b4b3944031b4a943a9a9b4b4a997a487a3a893
private theorem box12134_0_gram59_checked : box12134_0_gram59.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram58_left = true :=
  Tree.checkToFrom_close_eq box12134_0_gram59_run (by decide +kernel)

private def box12134_0_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram58_right.bind (run row12134Orientation.signs 32 0x43baa3b9b3a793a4b794a394b4a397838740431043bab3a7b3a4b794b394a394b4a3849397834031874043104031431043bab3a9b39440314310403184b9b4a943a9))).map Grid.toRows)
private def box12134_0_gram60_run0 : Option (Grid 12) := box12134_0_gram60_run0Rows.map Grid.ofRows
private theorem box12134_0_gram60_run0_eq : (box12134_0_gram58_right.bind (run row12134Orientation.signs 32 0x43baa3b9b3a793a4b794a394b4a397838740431043bab3a7b3a4b794b394a394b4a3849397834031874043104031431043bab3a9b39440314310403184b9b4a943a9)) = box12134_0_gram60_run0 := by decide +kernel

private def box12134_0_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram60_run0.bind (run row12134Orientation.signs 1 0x43ba))).map Grid.toRows)
private def box12134_0_gram60_run32 : Option (Grid 12) := box12134_0_gram60_run32Rows.map Grid.ofRows
private theorem box12134_0_gram60_run32_eq : (box12134_0_gram60_run0.bind (run row12134Orientation.signs 1 0x43ba)) = box12134_0_gram60_run32 := by decide +kernel

private theorem box12134_0_gram60_run : box12134_0_gram58_right.bind (run row12134Orientation.signs 33 0x43baa3b9b3a793a4b794a394b4a397838740431043bab3a7b3a4b794b394a394b4a3849397834031874043104031431043bab3a9b39440314310403184b9b4a943a9) = box12134_0_gram60_run32 :=
  run_from_eq row12134Orientation.signs 32 1 0x43baa3b9b3a793a4b794a394b4a397838740431043bab3a7b3a4b794b394a394b4a3849397834031874043104031431043bab3a9b39440314310403184b9b4a943a9 box12134_0_gram60_run0_eq (box12134_0_gram60_run32_eq)

def box12134_0_gram60 : Tree 12 := .close 33 0x43baa3b9b3a793a4b794a394b4a397838740431043bab3a7b3a4b794b394a394b4a3849397834031874043104031431043bab3a9b39440314310403184b9b4a943a9
private theorem box12134_0_gram60_checked : box12134_0_gram60.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram58_right = true :=
  Tree.checkToFrom_close_eq box12134_0_gram60_run (by decide +kernel)

def box12134_0_gram58 : Tree 12 := .split 1 0xb3a7 9 10 (61246738316794) box12134_0_gram59 box12134_0_gram60
private theorem box12134_0_gram58_checked : box12134_0_gram58.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram50_right = true :=
  Tree.checkToFrom_split_eq box12134_0_gram58_run box12134_0_gram58_left_eq box12134_0_gram58_right_eq box12134_0_gram59_checked box12134_0_gram60_checked

def box12134_0_gram50 : Tree 12 := .split 0 0x0 3 10 (-61246738316794) box12134_0_gram51 box12134_0_gram58
private theorem box12134_0_gram50_checked : box12134_0_gram50.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram40_right = true :=
  Tree.checkToFrom_split_eq box12134_0_gram50_run box12134_0_gram50_left_eq box12134_0_gram50_right_eq box12134_0_gram51_checked box12134_0_gram58_checked

def box12134_0_gram40 : Tree 12 := .split 2 0xb4a997a4 3 9 (61246738316794) box12134_0_gram41 box12134_0_gram50
private theorem box12134_0_gram40_checked : box12134_0_gram40.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram39_left = true :=
  Tree.checkToFrom_split_eq box12134_0_gram40_run box12134_0_gram40_left_eq box12134_0_gram40_right_eq box12134_0_gram41_checked box12134_0_gram50_checked

private def box12134_0_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram39_right.bind (run row12134Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12134_0_gram61_run0 : Option (Grid 12) := box12134_0_gram61_run0Rows.map Grid.ofRows
private theorem box12134_0_gram61_run0_eq : (box12134_0_gram39_right.bind (run row12134Orientation.signs 1 0x91a4)) = box12134_0_gram61_run0 := by decide +kernel

private theorem box12134_0_gram61_run : box12134_0_gram39_right.bind (run row12134Orientation.signs 1 0x91a4) = box12134_0_gram61_run0 :=
  box12134_0_gram61_run0_eq

private def box12134_0_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram61_run0 0 0 3 9 (61246738316794) false).map Grid.toRows)
private def box12134_0_gram61_left : Option (Grid 12) := box12134_0_gram61_leftRows.map Grid.ofRows
private theorem box12134_0_gram61_left_eq : splitChild? row12134Orientation.signs box12134_0_gram61_run0 0 0 3 9 (61246738316794) false = box12134_0_gram61_left := by decide +kernel

private def box12134_0_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram61_run0 0 0 3 9 (61246738316794) true).map Grid.toRows)
private def box12134_0_gram61_right : Option (Grid 12) := box12134_0_gram61_rightRows.map Grid.ofRows
private theorem box12134_0_gram61_right_eq : splitChild? row12134Orientation.signs box12134_0_gram61_run0 0 0 3 9 (61246738316794) true = box12134_0_gram61_right := by decide +kernel

private theorem box12134_0_gram62_run : box12134_0_gram61_left.bind (run row12134Orientation.signs 0 0x0) = box12134_0_gram61_left :=
  run_from_zero row12134Orientation.signs 0 box12134_0_gram61_left

private def box12134_0_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram61_left 0 0 3 10 (-61246738316794) false).map Grid.toRows)
private def box12134_0_gram62_left : Option (Grid 12) := box12134_0_gram62_leftRows.map Grid.ofRows
private theorem box12134_0_gram62_left_eq : splitChild? row12134Orientation.signs box12134_0_gram61_left 0 0 3 10 (-61246738316794) false = box12134_0_gram62_left := by decide +kernel

private def box12134_0_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram61_left 0 0 3 10 (-61246738316794) true).map Grid.toRows)
private def box12134_0_gram62_right : Option (Grid 12) := box12134_0_gram62_rightRows.map Grid.ofRows
private theorem box12134_0_gram62_right_eq : splitChild? row12134Orientation.signs box12134_0_gram61_left 0 0 3 10 (-61246738316794) true = box12134_0_gram62_right := by decide +kernel

private def box12134_0_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram62_left.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_0_gram63_run0 : Option (Grid 12) := box12134_0_gram63_run0Rows.map Grid.ofRows
private theorem box12134_0_gram63_run0_eq : (box12134_0_gram62_left.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_0_gram63_run0 := by decide +kernel

private theorem box12134_0_gram63_run : box12134_0_gram62_left.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_0_gram63_run0 :=
  box12134_0_gram63_run0_eq

private def box12134_0_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram63_run0 0 0 9 10 (156520458802562) false).map Grid.toRows)
private def box12134_0_gram63_left : Option (Grid 12) := box12134_0_gram63_leftRows.map Grid.ofRows
private theorem box12134_0_gram63_left_eq : splitChild? row12134Orientation.signs box12134_0_gram63_run0 0 0 9 10 (156520458802562) false = box12134_0_gram63_left := by decide +kernel

private def box12134_0_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram63_run0 0 0 9 10 (156520458802562) true).map Grid.toRows)
private def box12134_0_gram63_right : Option (Grid 12) := box12134_0_gram63_rightRows.map Grid.ofRows
private theorem box12134_0_gram63_right_eq : splitChild? row12134Orientation.signs box12134_0_gram63_run0 0 0 9 10 (156520458802562) true = box12134_0_gram63_right := by decide +kernel

private def box12134_0_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram63_left.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_0_gram64_run0 : Option (Grid 12) := box12134_0_gram64_run0Rows.map Grid.ofRows
private theorem box12134_0_gram64_run0_eq : (box12134_0_gram63_left.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_0_gram64_run0 := by decide +kernel

private theorem box12134_0_gram64_run : box12134_0_gram63_left.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_0_gram64_run0 :=
  box12134_0_gram64_run0_eq

private def box12134_0_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram64_run0 0 0 3 9 (37428308195352) false).map Grid.toRows)
private def box12134_0_gram64_left : Option (Grid 12) := box12134_0_gram64_leftRows.map Grid.ofRows
private theorem box12134_0_gram64_left_eq : splitChild? row12134Orientation.signs box12134_0_gram64_run0 0 0 3 9 (37428308195352) false = box12134_0_gram64_left := by decide +kernel

private def box12134_0_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram64_run0 0 0 3 9 (37428308195352) true).map Grid.toRows)
private def box12134_0_gram64_right : Option (Grid 12) := box12134_0_gram64_rightRows.map Grid.ofRows
private theorem box12134_0_gram64_right_eq : splitChild? row12134Orientation.signs box12134_0_gram64_run0 0 0 3 9 (37428308195352) true = box12134_0_gram64_right := by decide +kernel

private def box12134_0_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram64_left.bind (run row12134Orientation.signs 7 0x93baa3b9b39443b94398b3944391))).map Grid.toRows)
private def box12134_0_gram65_run0 : Option (Grid 12) := box12134_0_gram65_run0Rows.map Grid.ofRows
private theorem box12134_0_gram65_run0_eq : (box12134_0_gram64_left.bind (run row12134Orientation.signs 7 0x93baa3b9b39443b94398b3944391)) = box12134_0_gram65_run0 := by decide +kernel

private theorem box12134_0_gram65_run : box12134_0_gram64_left.bind (run row12134Orientation.signs 7 0x93baa3b9b39443b94398b3944391) = box12134_0_gram65_run0 :=
  box12134_0_gram65_run0_eq

def box12134_0_gram65 : Tree 12 := .close 7 0x93baa3b9b39443b94398b3944391
private theorem box12134_0_gram65_checked : box12134_0_gram65.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram64_left = true :=
  Tree.checkToFrom_close_eq box12134_0_gram65_run (by decide +kernel)

private def box12134_0_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram64_right.bind (run row12134Orientation.signs 4 0x403143ba43a9b394))).map Grid.toRows)
private def box12134_0_gram66_run0 : Option (Grid 12) := box12134_0_gram66_run0Rows.map Grid.ofRows
private theorem box12134_0_gram66_run0_eq : (box12134_0_gram64_right.bind (run row12134Orientation.signs 4 0x403143ba43a9b394)) = box12134_0_gram66_run0 := by decide +kernel

private theorem box12134_0_gram66_run : box12134_0_gram64_right.bind (run row12134Orientation.signs 4 0x403143ba43a9b394) = box12134_0_gram66_run0 :=
  box12134_0_gram66_run0_eq

private def box12134_0_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram66_run0 0 0 9 10 (132702028681120) false).map Grid.toRows)
private def box12134_0_gram66_left : Option (Grid 12) := box12134_0_gram66_leftRows.map Grid.ofRows
private theorem box12134_0_gram66_left_eq : splitChild? row12134Orientation.signs box12134_0_gram66_run0 0 0 9 10 (132702028681120) false = box12134_0_gram66_left := by decide +kernel

private def box12134_0_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram66_run0 0 0 9 10 (132702028681120) true).map Grid.toRows)
private def box12134_0_gram66_right : Option (Grid 12) := box12134_0_gram66_rightRows.map Grid.ofRows
private theorem box12134_0_gram66_right_eq : splitChild? row12134Orientation.signs box12134_0_gram66_run0 0 0 9 10 (132702028681120) true = box12134_0_gram66_right := by decide +kernel

private def box12134_0_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram66_left.bind (run row12134Orientation.signs 4 0xa3b9b3a9b3944310))).map Grid.toRows)
private def box12134_0_gram67_run0 : Option (Grid 12) := box12134_0_gram67_run0Rows.map Grid.ofRows
private theorem box12134_0_gram67_run0_eq : (box12134_0_gram66_left.bind (run row12134Orientation.signs 4 0xa3b9b3a9b3944310)) = box12134_0_gram67_run0 := by decide +kernel

private theorem box12134_0_gram67_run : box12134_0_gram66_left.bind (run row12134Orientation.signs 4 0xa3b9b3a9b3944310) = box12134_0_gram67_run0 :=
  box12134_0_gram67_run0_eq

def box12134_0_gram67 : Tree 12 := .close 4 0xa3b9b3a9b3944310
private theorem box12134_0_gram67_checked : box12134_0_gram67.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram66_left = true :=
  Tree.checkToFrom_close_eq box12134_0_gram67_run (by decide +kernel)

private def box12134_0_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram66_right.bind (run row12134Orientation.signs 4 0xa3b9b3a9b3944310))).map Grid.toRows)
private def box12134_0_gram68_run0 : Option (Grid 12) := box12134_0_gram68_run0Rows.map Grid.ofRows
private theorem box12134_0_gram68_run0_eq : (box12134_0_gram66_right.bind (run row12134Orientation.signs 4 0xa3b9b3a9b3944310)) = box12134_0_gram68_run0 := by decide +kernel

private theorem box12134_0_gram68_run : box12134_0_gram66_right.bind (run row12134Orientation.signs 4 0xa3b9b3a9b3944310) = box12134_0_gram68_run0 :=
  box12134_0_gram68_run0_eq

def box12134_0_gram68 : Tree 12 := .close 4 0xa3b9b3a9b3944310
private theorem box12134_0_gram68_checked : box12134_0_gram68.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram66_right = true :=
  Tree.checkToFrom_close_eq box12134_0_gram68_run (by decide +kernel)

def box12134_0_gram66 : Tree 12 := .split 4 0x403143ba43a9b394 9 10 (132702028681120) box12134_0_gram67 box12134_0_gram68
private theorem box12134_0_gram66_checked : box12134_0_gram66.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram64_right = true :=
  Tree.checkToFrom_split_eq box12134_0_gram66_run box12134_0_gram66_left_eq box12134_0_gram66_right_eq box12134_0_gram67_checked box12134_0_gram68_checked

def box12134_0_gram64 : Tree 12 := .split 1 0xb4a9 3 9 (37428308195352) box12134_0_gram65 box12134_0_gram66
private theorem box12134_0_gram64_checked : box12134_0_gram64.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram63_left = true :=
  Tree.checkToFrom_split_eq box12134_0_gram64_run box12134_0_gram64_left_eq box12134_0_gram64_right_eq box12134_0_gram65_checked box12134_0_gram66_checked

private def box12134_0_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram63_right.bind (run row12134Orientation.signs 32 0xa3b9b39593baa3b953b9b3a7b765759197ba93baa3b9b398b3a7b895b76575b45193958054b953b9b398b3a7b895b495903195809174903197ba5398b76575b451949174978397ba95ba54ba54b9b4a991a4a19487a3a893))).map Grid.toRows)
private def box12134_0_gram69_run0 : Option (Grid 12) := box12134_0_gram69_run0Rows.map Grid.ofRows
private theorem box12134_0_gram69_run0_eq : (box12134_0_gram63_right.bind (run row12134Orientation.signs 32 0xa3b9b39593baa3b953b9b3a7b765759197ba93baa3b9b398b3a7b895b76575b45193958054b953b9b398b3a7b895b495903195809174903197ba5398b76575b451949174978397ba95ba54ba54b9b4a991a4a19487a3a893)) = box12134_0_gram69_run0 := by decide +kernel

private def box12134_0_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram69_run0.bind (run row12134Orientation.signs 12 0xa3b9b39593baa3b953b9b3a7b765759197ba93baa3b9b398))).map Grid.toRows)
private def box12134_0_gram69_run32 : Option (Grid 12) := box12134_0_gram69_run32Rows.map Grid.ofRows
private theorem box12134_0_gram69_run32_eq : (box12134_0_gram69_run0.bind (run row12134Orientation.signs 12 0xa3b9b39593baa3b953b9b3a7b765759197ba93baa3b9b398)) = box12134_0_gram69_run32 := by decide +kernel

private theorem box12134_0_gram69_run : box12134_0_gram63_right.bind (run row12134Orientation.signs 44 0xa3b9b39593baa3b953b9b3a7b765759197ba93baa3b9b398b3a7b895b76575b45193958054b953b9b398b3a7b895b495903195809174903197ba5398b76575b451949174978397ba95ba54ba54b9b4a991a4a19487a3a893) = box12134_0_gram69_run32 :=
  run_from_eq row12134Orientation.signs 32 12 0xa3b9b39593baa3b953b9b3a7b765759197ba93baa3b9b398b3a7b895b76575b45193958054b953b9b398b3a7b895b495903195809174903197ba5398b76575b451949174978397ba95ba54ba54b9b4a991a4a19487a3a893 box12134_0_gram69_run0_eq (box12134_0_gram69_run32_eq)

def box12134_0_gram69 : Tree 12 := .close 44 0xa3b9b39593baa3b953b9b3a7b765759197ba93baa3b9b398b3a7b895b76575b45193958054b953b9b398b3a7b895b495903195809174903197ba5398b76575b451949174978397ba95ba54ba54b9b4a991a4a19487a3a893
private theorem box12134_0_gram69_checked : box12134_0_gram69.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram63_right = true :=
  Tree.checkToFrom_close_eq box12134_0_gram69_run (by decide +kernel)

def box12134_0_gram63 : Tree 12 := .split 1 0xb3a7 9 10 (156520458802562) box12134_0_gram64 box12134_0_gram69
private theorem box12134_0_gram63_checked : box12134_0_gram63.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram62_left = true :=
  Tree.checkToFrom_split_eq box12134_0_gram63_run box12134_0_gram63_left_eq box12134_0_gram63_right_eq box12134_0_gram64_checked box12134_0_gram69_checked

private def box12134_0_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram62_right.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_0_gram70_run0 : Option (Grid 12) := box12134_0_gram70_run0Rows.map Grid.ofRows
private theorem box12134_0_gram70_run0_eq : (box12134_0_gram62_right.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_0_gram70_run0 := by decide +kernel

private theorem box12134_0_gram70_run : box12134_0_gram62_right.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_0_gram70_run0 :=
  box12134_0_gram70_run0_eq

private def box12134_0_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram70_run0 0 0 9 10 (151007399824150) false).map Grid.toRows)
private def box12134_0_gram70_left : Option (Grid 12) := box12134_0_gram70_leftRows.map Grid.ofRows
private theorem box12134_0_gram70_left_eq : splitChild? row12134Orientation.signs box12134_0_gram70_run0 0 0 9 10 (151007399824150) false = box12134_0_gram70_left := by decide +kernel

private def box12134_0_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram70_run0 0 0 9 10 (151007399824150) true).map Grid.toRows)
private def box12134_0_gram70_right : Option (Grid 12) := box12134_0_gram70_rightRows.map Grid.ofRows
private theorem box12134_0_gram70_right_eq : splitChild? row12134Orientation.signs box12134_0_gram70_run0 0 0 9 10 (151007399824150) true = box12134_0_gram70_right := by decide +kernel

private def box12134_0_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram70_left.bind (run row12134Orientation.signs 11 0xa943431093ba43baa3b9b394403143104031b4a943a9))).map Grid.toRows)
private def box12134_0_gram71_run0 : Option (Grid 12) := box12134_0_gram71_run0Rows.map Grid.ofRows
private theorem box12134_0_gram71_run0_eq : (box12134_0_gram70_left.bind (run row12134Orientation.signs 11 0xa943431093ba43baa3b9b394403143104031b4a943a9)) = box12134_0_gram71_run0 := by decide +kernel

private theorem box12134_0_gram71_run : box12134_0_gram70_left.bind (run row12134Orientation.signs 11 0xa943431093ba43baa3b9b394403143104031b4a943a9) = box12134_0_gram71_run0 :=
  box12134_0_gram71_run0_eq

def box12134_0_gram71 : Tree 12 := .close 11 0xa943431093ba43baa3b9b394403143104031b4a943a9
private theorem box12134_0_gram71_checked : box12134_0_gram71.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram70_left = true :=
  Tree.checkToFrom_close_eq box12134_0_gram71_run (by decide +kernel)

private def box12134_0_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram70_right.bind (run row12134Orientation.signs 9 0xa3b9b3a993a8b398b895a893a98395baa398))).map Grid.toRows)
private def box12134_0_gram72_run0 : Option (Grid 12) := box12134_0_gram72_run0Rows.map Grid.ofRows
private theorem box12134_0_gram72_run0_eq : (box12134_0_gram70_right.bind (run row12134Orientation.signs 9 0xa3b9b3a993a8b398b895a893a98395baa398)) = box12134_0_gram72_run0 := by decide +kernel

private theorem box12134_0_gram72_run : box12134_0_gram70_right.bind (run row12134Orientation.signs 9 0xa3b9b3a993a8b398b895a893a98395baa398) = box12134_0_gram72_run0 :=
  box12134_0_gram72_run0_eq

def box12134_0_gram72 : Tree 12 := .close 9 0xa3b9b3a993a8b398b895a893a98395baa398
private theorem box12134_0_gram72_checked : box12134_0_gram72.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram70_right = true :=
  Tree.checkToFrom_close_eq box12134_0_gram72_run (by decide +kernel)

def box12134_0_gram70 : Tree 12 := .split 1 0xb3a7 9 10 (151007399824150) box12134_0_gram71 box12134_0_gram72
private theorem box12134_0_gram70_checked : box12134_0_gram70.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram62_right = true :=
  Tree.checkToFrom_split_eq box12134_0_gram70_run box12134_0_gram70_left_eq box12134_0_gram70_right_eq box12134_0_gram71_checked box12134_0_gram72_checked

def box12134_0_gram62 : Tree 12 := .split 0 0x0 3 10 (-61246738316794) box12134_0_gram63 box12134_0_gram70
private theorem box12134_0_gram62_checked : box12134_0_gram62.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram61_left = true :=
  Tree.checkToFrom_split_eq box12134_0_gram62_run box12134_0_gram62_left_eq box12134_0_gram62_right_eq box12134_0_gram63_checked box12134_0_gram70_checked

private theorem box12134_0_gram73_run : box12134_0_gram61_right.bind (run row12134Orientation.signs 0 0x0) = box12134_0_gram61_right :=
  run_from_zero row12134Orientation.signs 0 box12134_0_gram61_right

private def box12134_0_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram61_right 0 0 3 10 (-61246738316794) false).map Grid.toRows)
private def box12134_0_gram73_left : Option (Grid 12) := box12134_0_gram73_leftRows.map Grid.ofRows
private theorem box12134_0_gram73_left_eq : splitChild? row12134Orientation.signs box12134_0_gram61_right 0 0 3 10 (-61246738316794) false = box12134_0_gram73_left := by decide +kernel

private def box12134_0_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram61_right 0 0 3 10 (-61246738316794) true).map Grid.toRows)
private def box12134_0_gram73_right : Option (Grid 12) := box12134_0_gram73_rightRows.map Grid.ofRows
private theorem box12134_0_gram73_right_eq : splitChild? row12134Orientation.signs box12134_0_gram61_right 0 0 3 10 (-61246738316794) true = box12134_0_gram73_right := by decide +kernel

private theorem box12134_0_gram74_run : box12134_0_gram73_left.bind (run row12134Orientation.signs 0 0x0) = box12134_0_gram73_left :=
  run_from_zero row12134Orientation.signs 0 box12134_0_gram73_left

private def box12134_0_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram73_left 0 0 9 10 (156520458802562) false).map Grid.toRows)
private def box12134_0_gram74_left : Option (Grid 12) := box12134_0_gram74_leftRows.map Grid.ofRows
private theorem box12134_0_gram74_left_eq : splitChild? row12134Orientation.signs box12134_0_gram73_left 0 0 9 10 (156520458802562) false = box12134_0_gram74_left := by decide +kernel

private def box12134_0_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram73_left 0 0 9 10 (156520458802562) true).map Grid.toRows)
private def box12134_0_gram74_right : Option (Grid 12) := box12134_0_gram74_rightRows.map Grid.ofRows
private theorem box12134_0_gram74_right_eq : splitChild? row12134Orientation.signs box12134_0_gram73_left 0 0 9 10 (156520458802562) true = box12134_0_gram74_right := by decide +kernel

private def box12134_0_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram74_left.bind (run row12134Orientation.signs 2 0x97bab4a9))).map Grid.toRows)
private def box12134_0_gram75_run0 : Option (Grid 12) := box12134_0_gram75_run0Rows.map Grid.ofRows
private theorem box12134_0_gram75_run0_eq : (box12134_0_gram74_left.bind (run row12134Orientation.signs 2 0x97bab4a9)) = box12134_0_gram75_run0 := by decide +kernel

private theorem box12134_0_gram75_run : box12134_0_gram74_left.bind (run row12134Orientation.signs 2 0x97bab4a9) = box12134_0_gram75_run0 :=
  box12134_0_gram75_run0_eq

private def box12134_0_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram75_run0 0 0 3 9 (85065168438236) false).map Grid.toRows)
private def box12134_0_gram75_left : Option (Grid 12) := box12134_0_gram75_leftRows.map Grid.ofRows
private theorem box12134_0_gram75_left_eq : splitChild? row12134Orientation.signs box12134_0_gram75_run0 0 0 3 9 (85065168438236) false = box12134_0_gram75_left := by decide +kernel

private def box12134_0_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram75_run0 0 0 3 9 (85065168438236) true).map Grid.toRows)
private def box12134_0_gram75_right : Option (Grid 12) := box12134_0_gram75_rightRows.map Grid.ofRows
private theorem box12134_0_gram75_right_eq : splitChild? row12134Orientation.signs box12134_0_gram75_run0 0 0 3 9 (85065168438236) true = box12134_0_gram75_right := by decide +kernel

private def box12134_0_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram75_left.bind (run row12134Orientation.signs 2 0x403143a9))).map Grid.toRows)
private def box12134_0_gram76_run0 : Option (Grid 12) := box12134_0_gram76_run0Rows.map Grid.ofRows
private theorem box12134_0_gram76_run0_eq : (box12134_0_gram75_left.bind (run row12134Orientation.signs 2 0x403143a9)) = box12134_0_gram76_run0 := by decide +kernel

private theorem box12134_0_gram76_run : box12134_0_gram75_left.bind (run row12134Orientation.signs 2 0x403143a9) = box12134_0_gram76_run0 :=
  box12134_0_gram76_run0_eq

private def box12134_0_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram76_run0 0 0 3 10 (-85065168438236) false).map Grid.toRows)
private def box12134_0_gram76_left : Option (Grid 12) := box12134_0_gram76_leftRows.map Grid.ofRows
private theorem box12134_0_gram76_left_eq : splitChild? row12134Orientation.signs box12134_0_gram76_run0 0 0 3 10 (-85065168438236) false = box12134_0_gram76_left := by decide +kernel

private def box12134_0_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram76_run0 0 0 3 10 (-85065168438236) true).map Grid.toRows)
private def box12134_0_gram76_right : Option (Grid 12) := box12134_0_gram76_rightRows.map Grid.ofRows
private theorem box12134_0_gram76_right_eq : splitChild? row12134Orientation.signs box12134_0_gram76_run0 0 0 3 10 (-85065168438236) true = box12134_0_gram76_right := by decide +kernel

private def box12134_0_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram76_left.bind (run row12134Orientation.signs 11 0x917491a791a4a19497a39783a1839183817387a3a893))).map Grid.toRows)
private def box12134_0_gram77_run0 : Option (Grid 12) := box12134_0_gram77_run0Rows.map Grid.ofRows
private theorem box12134_0_gram77_run0_eq : (box12134_0_gram76_left.bind (run row12134Orientation.signs 11 0x917491a791a4a19497a39783a1839183817387a3a893)) = box12134_0_gram77_run0 := by decide +kernel

private theorem box12134_0_gram77_run : box12134_0_gram76_left.bind (run row12134Orientation.signs 11 0x917491a791a4a19497a39783a1839183817387a3a893) = box12134_0_gram77_run0 :=
  box12134_0_gram77_run0_eq

def box12134_0_gram77 : Tree 12 := .close 11 0x917491a791a4a19497a39783a1839183817387a3a893
private theorem box12134_0_gram77_checked : box12134_0_gram77.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram76_left = true :=
  Tree.checkToFrom_close_eq box12134_0_gram77_run (by decide +kernel)

private def box12134_0_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram76_right.bind (run row12134Orientation.signs 8 0xa3b9b3a9b394431043a9b3a740314310))).map Grid.toRows)
private def box12134_0_gram78_run0 : Option (Grid 12) := box12134_0_gram78_run0Rows.map Grid.ofRows
private theorem box12134_0_gram78_run0_eq : (box12134_0_gram76_right.bind (run row12134Orientation.signs 8 0xa3b9b3a9b394431043a9b3a740314310)) = box12134_0_gram78_run0 := by decide +kernel

private theorem box12134_0_gram78_run : box12134_0_gram76_right.bind (run row12134Orientation.signs 8 0xa3b9b3a9b394431043a9b3a740314310) = box12134_0_gram78_run0 :=
  box12134_0_gram78_run0_eq

def box12134_0_gram78 : Tree 12 := .close 8 0xa3b9b3a9b394431043a9b3a740314310
private theorem box12134_0_gram78_checked : box12134_0_gram78.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram76_right = true :=
  Tree.checkToFrom_close_eq box12134_0_gram78_run (by decide +kernel)

def box12134_0_gram76 : Tree 12 := .split 2 0x403143a9 3 10 (-85065168438236) box12134_0_gram77 box12134_0_gram78
private theorem box12134_0_gram76_checked : box12134_0_gram76.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram75_left = true :=
  Tree.checkToFrom_split_eq box12134_0_gram76_run box12134_0_gram76_left_eq box12134_0_gram76_right_eq box12134_0_gram77_checked box12134_0_gram78_checked

private def box12134_0_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram75_right.bind (run row12134Orientation.signs 11 0x40314310403143108173403143a987a3a89381939031))).map Grid.toRows)
private def box12134_0_gram79_run0 : Option (Grid 12) := box12134_0_gram79_run0Rows.map Grid.ofRows
private theorem box12134_0_gram79_run0_eq : (box12134_0_gram75_right.bind (run row12134Orientation.signs 11 0x40314310403143108173403143a987a3a89381939031)) = box12134_0_gram79_run0 := by decide +kernel

private theorem box12134_0_gram79_run : box12134_0_gram75_right.bind (run row12134Orientation.signs 11 0x40314310403143108173403143a987a3a89381939031) = box12134_0_gram79_run0 :=
  box12134_0_gram79_run0_eq

private def box12134_0_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram79_run0 0 0 3 10 (-85065168438236) false).map Grid.toRows)
private def box12134_0_gram79_left : Option (Grid 12) := box12134_0_gram79_leftRows.map Grid.ofRows
private theorem box12134_0_gram79_left_eq : splitChild? row12134Orientation.signs box12134_0_gram79_run0 0 0 3 10 (-85065168438236) false = box12134_0_gram79_left := by decide +kernel

private def box12134_0_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram79_run0 0 0 3 10 (-85065168438236) true).map Grid.toRows)
private def box12134_0_gram79_right : Option (Grid 12) := box12134_0_gram79_rightRows.map Grid.ofRows
private theorem box12134_0_gram79_right_eq : splitChild? row12134Orientation.signs box12134_0_gram79_run0 0 0 3 10 (-85065168438236) true = box12134_0_gram79_right := by decide +kernel

private def box12134_0_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram79_left.bind (run row12134Orientation.signs 11 0xa09490a3a093a031a19491838173a073708187a3a893))).map Grid.toRows)
private def box12134_0_gram80_run0 : Option (Grid 12) := box12134_0_gram80_run0Rows.map Grid.ofRows
private theorem box12134_0_gram80_run0_eq : (box12134_0_gram79_left.bind (run row12134Orientation.signs 11 0xa09490a3a093a031a19491838173a073708187a3a893)) = box12134_0_gram80_run0 := by decide +kernel

private theorem box12134_0_gram80_run : box12134_0_gram79_left.bind (run row12134Orientation.signs 11 0xa09490a3a093a031a19491838173a073708187a3a893) = box12134_0_gram80_run0 :=
  box12134_0_gram80_run0_eq

def box12134_0_gram80 : Tree 12 := .close 11 0xa09490a3a093a031a19491838173a073708187a3a893
private theorem box12134_0_gram80_checked : box12134_0_gram80.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram79_left = true :=
  Tree.checkToFrom_close_eq box12134_0_gram80_run (by decide +kernel)

private def box12134_0_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram79_right.bind (run row12134Orientation.signs 29 0xa0737043403143104398a094708490a38493a0938471403184908740431090a4708484938173a07370814031431043a987a3a893a09340314310))).map Grid.toRows)
private def box12134_0_gram81_run0 : Option (Grid 12) := box12134_0_gram81_run0Rows.map Grid.ofRows
private theorem box12134_0_gram81_run0_eq : (box12134_0_gram79_right.bind (run row12134Orientation.signs 29 0xa0737043403143104398a094708490a38493a0938471403184908740431090a4708484938173a07370814031431043a987a3a893a09340314310)) = box12134_0_gram81_run0 := by decide +kernel

private theorem box12134_0_gram81_run : box12134_0_gram79_right.bind (run row12134Orientation.signs 29 0xa0737043403143104398a094708490a38493a0938471403184908740431090a4708484938173a07370814031431043a987a3a893a09340314310) = box12134_0_gram81_run0 :=
  box12134_0_gram81_run0_eq

def box12134_0_gram81 : Tree 12 := .close 29 0xa0737043403143104398a094708490a38493a0938471403184908740431090a4708484938173a07370814031431043a987a3a893a09340314310
private theorem box12134_0_gram81_checked : box12134_0_gram81.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram79_right = true :=
  Tree.checkToFrom_close_eq box12134_0_gram81_run (by decide +kernel)

def box12134_0_gram79 : Tree 12 := .split 11 0x40314310403143108173403143a987a3a89381939031 3 10 (-85065168438236) box12134_0_gram80 box12134_0_gram81
private theorem box12134_0_gram79_checked : box12134_0_gram79.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram75_right = true :=
  Tree.checkToFrom_split_eq box12134_0_gram79_run box12134_0_gram79_left_eq box12134_0_gram79_right_eq box12134_0_gram80_checked box12134_0_gram81_checked

def box12134_0_gram75 : Tree 12 := .split 2 0x97bab4a9 3 9 (85065168438236) box12134_0_gram76 box12134_0_gram79
private theorem box12134_0_gram75_checked : box12134_0_gram75.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram74_left = true :=
  Tree.checkToFrom_split_eq box12134_0_gram75_run box12134_0_gram75_left_eq box12134_0_gram75_right_eq box12134_0_gram76_checked box12134_0_gram79_checked

private def box12134_0_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram74_right.bind (run row12134Orientation.signs 32 0xa09490a3a093a07370814031431090a487a38193a093a073903140314398a894917497817081847187a38193a89591749783817397ba95ba91a4a19487a3a893))).map Grid.toRows)
private def box12134_0_gram82_run0 : Option (Grid 12) := box12134_0_gram82_run0Rows.map Grid.ofRows
private theorem box12134_0_gram82_run0_eq : (box12134_0_gram74_right.bind (run row12134Orientation.signs 32 0xa09490a3a093a07370814031431090a487a38193a093a073903140314398a894917497817081847187a38193a89591749783817397ba95ba91a4a19487a3a893)) = box12134_0_gram82_run0 := by decide +kernel

private theorem box12134_0_gram82_run : box12134_0_gram74_right.bind (run row12134Orientation.signs 32 0xa09490a3a093a07370814031431090a487a38193a093a073903140314398a894917497817081847187a38193a89591749783817397ba95ba91a4a19487a3a893) = box12134_0_gram82_run0 :=
  box12134_0_gram82_run0_eq

def box12134_0_gram82 : Tree 12 := .close 32 0xa09490a3a093a07370814031431090a487a38193a093a073903140314398a894917497817081847187a38193a89591749783817397ba95ba91a4a19487a3a893
private theorem box12134_0_gram82_checked : box12134_0_gram82.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram74_right = true :=
  Tree.checkToFrom_close_eq box12134_0_gram82_run (by decide +kernel)

def box12134_0_gram74 : Tree 12 := .split 0 0x0 9 10 (156520458802562) box12134_0_gram75 box12134_0_gram82
private theorem box12134_0_gram74_checked : box12134_0_gram74.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram73_left = true :=
  Tree.checkToFrom_split_eq box12134_0_gram74_run box12134_0_gram74_left_eq box12134_0_gram74_right_eq box12134_0_gram75_checked box12134_0_gram82_checked

private theorem box12134_0_gram83_run : box12134_0_gram73_right.bind (run row12134Orientation.signs 0 0x0) = box12134_0_gram73_right :=
  run_from_zero row12134Orientation.signs 0 box12134_0_gram73_right

private def box12134_0_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram73_right 0 0 9 10 (156520458802562) false).map Grid.toRows)
private def box12134_0_gram83_left : Option (Grid 12) := box12134_0_gram83_leftRows.map Grid.ofRows
private theorem box12134_0_gram83_left_eq : splitChild? row12134Orientation.signs box12134_0_gram73_right 0 0 9 10 (156520458802562) false = box12134_0_gram83_left := by decide +kernel

private def box12134_0_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram73_right 0 0 9 10 (156520458802562) true).map Grid.toRows)
private def box12134_0_gram83_right : Option (Grid 12) := box12134_0_gram83_rightRows.map Grid.ofRows
private theorem box12134_0_gram83_right_eq : splitChild? row12134Orientation.signs box12134_0_gram73_right 0 0 9 10 (156520458802562) true = box12134_0_gram83_right := by decide +kernel

private def box12134_0_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram83_left.bind (run row12134Orientation.signs 11 0x93a4431043bab3a9b3a7b394403143104031b4a943a9))).map Grid.toRows)
private def box12134_0_gram84_run0 : Option (Grid 12) := box12134_0_gram84_run0Rows.map Grid.ofRows
private theorem box12134_0_gram84_run0_eq : (box12134_0_gram83_left.bind (run row12134Orientation.signs 11 0x93a4431043bab3a9b3a7b394403143104031b4a943a9)) = box12134_0_gram84_run0 := by decide +kernel

private theorem box12134_0_gram84_run : box12134_0_gram83_left.bind (run row12134Orientation.signs 11 0x93a4431043bab3a9b3a7b394403143104031b4a943a9) = box12134_0_gram84_run0 :=
  box12134_0_gram84_run0_eq

def box12134_0_gram84 : Tree 12 := .close 11 0x93a4431043bab3a9b3a7b394403143104031b4a943a9
private theorem box12134_0_gram84_checked : box12134_0_gram84.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram83_left = true :=
  Tree.checkToFrom_close_eq box12134_0_gram84_run (by decide +kernel)

private def box12134_0_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram83_right.bind (run row12134Orientation.signs 24 0x958097bab765917475a390314031431097ba5398b765917475a3403197ba95ba54bab4a943a9539895a491a4a19497a3))).map Grid.toRows)
private def box12134_0_gram85_run0 : Option (Grid 12) := box12134_0_gram85_run0Rows.map Grid.ofRows
private theorem box12134_0_gram85_run0_eq : (box12134_0_gram83_right.bind (run row12134Orientation.signs 24 0x958097bab765917475a390314031431097ba5398b765917475a3403197ba95ba54bab4a943a9539895a491a4a19497a3)) = box12134_0_gram85_run0 := by decide +kernel

private theorem box12134_0_gram85_run : box12134_0_gram83_right.bind (run row12134Orientation.signs 24 0x958097bab765917475a390314031431097ba5398b765917475a3403197ba95ba54bab4a943a9539895a491a4a19497a3) = box12134_0_gram85_run0 :=
  box12134_0_gram85_run0_eq

private def box12134_0_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram85_run0 0 0 3 9 (85065168438236) false).map Grid.toRows)
private def box12134_0_gram85_left : Option (Grid 12) := box12134_0_gram85_leftRows.map Grid.ofRows
private theorem box12134_0_gram85_left_eq : splitChild? row12134Orientation.signs box12134_0_gram85_run0 0 0 3 9 (85065168438236) false = box12134_0_gram85_left := by decide +kernel

private def box12134_0_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram85_run0 0 0 3 9 (85065168438236) true).map Grid.toRows)
private def box12134_0_gram85_right : Option (Grid 12) := box12134_0_gram85_rightRows.map Grid.ofRows
private theorem box12134_0_gram85_right_eq : splitChild? row12134Orientation.signs box12134_0_gram85_run0 0 0 3 9 (85065168438236) true = box12134_0_gram85_right := by decide +kernel

private def box12134_0_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram85_left.bind (run row12134Orientation.signs 12 0xa3b9b3a7b395b394a3944310b4954031431043a953a8a893))).map Grid.toRows)
private def box12134_0_gram86_run0 : Option (Grid 12) := box12134_0_gram86_run0Rows.map Grid.ofRows
private theorem box12134_0_gram86_run0_eq : (box12134_0_gram85_left.bind (run row12134Orientation.signs 12 0xa3b9b3a7b395b394a3944310b4954031431043a953a8a893)) = box12134_0_gram86_run0 := by decide +kernel

private theorem box12134_0_gram86_run : box12134_0_gram85_left.bind (run row12134Orientation.signs 12 0xa3b9b3a7b395b394a3944310b4954031431043a953a8a893) = box12134_0_gram86_run0 :=
  box12134_0_gram86_run0_eq

def box12134_0_gram86 : Tree 12 := .close 12 0xa3b9b3a7b395b394a3944310b4954031431043a953a8a893
private theorem box12134_0_gram86_checked : box12134_0_gram86.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram85_left = true :=
  Tree.checkToFrom_close_eq box12134_0_gram86_run (by decide +kernel)

private def box12134_0_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram85_right.bind (run row12134Orientation.signs 32 0x43b9b3a743a74397b79597a4b794b394a394978374834391973184a0b4508740431054b9a098509891a490a4a194b0847084917487a380a3a89384939783a073a081708187419731403184909580a130431090a4a394a194917487a3a893849381939783a073a0817081403187404310a394a194917484938193978340318740431097bab895b765b0a4917475a384939783a081708187314031431043a95398a19487a3a8938193a093903140314310))).map Grid.toRows)
private def box12134_0_gram87_run0 : Option (Grid 12) := box12134_0_gram87_run0Rows.map Grid.ofRows
private theorem box12134_0_gram87_run0_eq : (box12134_0_gram85_right.bind (run row12134Orientation.signs 32 0x43b9b3a743a74397b79597a4b794b394a394978374834391973184a0b4508740431054b9a098509891a490a4a194b0847084917487a380a3a89384939783a073a081708187419731403184909580a130431090a4a394a194917487a3a893849381939783a073a0817081403187404310a394a194917484938193978340318740431097bab895b765b0a4917475a384939783a081708187314031431043a95398a19487a3a8938193a093903140314310)) = box12134_0_gram87_run0 := by decide +kernel

private def box12134_0_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram87_run0.bind (run row12134Orientation.signs 32 0x43b9b3a743a74397b79597a4b794b394a394978374834391973184a0b4508740431054b9a098509891a490a4a194b0847084917487a380a3a89384939783a073a081708187419731403184909580a130431090a4a394a194917487a3a893849381939783a073a0817081403187404310))).map Grid.toRows)
private def box12134_0_gram87_run32 : Option (Grid 12) := box12134_0_gram87_run32Rows.map Grid.ofRows
private theorem box12134_0_gram87_run32_eq : (box12134_0_gram87_run0.bind (run row12134Orientation.signs 32 0x43b9b3a743a74397b79597a4b794b394a394978374834391973184a0b4508740431054b9a098509891a490a4a194b0847084917487a380a3a89384939783a073a081708187419731403184909580a130431090a4a394a194917487a3a893849381939783a073a0817081403187404310)) = box12134_0_gram87_run32 := by decide +kernel

private def box12134_0_gram87_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_gram87_run32.bind (run row12134Orientation.signs 24 0x43b9b3a743a74397b79597a4b794b394a394978374834391973184a0b4508740431054b9a098509891a490a4a194b084))).map Grid.toRows)
private def box12134_0_gram87_run64 : Option (Grid 12) := box12134_0_gram87_run64Rows.map Grid.ofRows
private theorem box12134_0_gram87_run64_eq : (box12134_0_gram87_run32.bind (run row12134Orientation.signs 24 0x43b9b3a743a74397b79597a4b794b394a394978374834391973184a0b4508740431054b9a098509891a490a4a194b084)) = box12134_0_gram87_run64 := by decide +kernel

private theorem box12134_0_gram87_run : box12134_0_gram85_right.bind (run row12134Orientation.signs 88 0x43b9b3a743a74397b79597a4b794b394a394978374834391973184a0b4508740431054b9a098509891a490a4a194b0847084917487a380a3a89384939783a073a081708187419731403184909580a130431090a4a394a194917487a3a893849381939783a073a0817081403187404310a394a194917484938193978340318740431097bab895b765b0a4917475a384939783a081708187314031431043a95398a19487a3a8938193a093903140314310) = box12134_0_gram87_run64 :=
  run_from_eq row12134Orientation.signs 32 56 0x43b9b3a743a74397b79597a4b794b394a394978374834391973184a0b4508740431054b9a098509891a490a4a194b0847084917487a380a3a89384939783a073a081708187419731403184909580a130431090a4a394a194917487a3a893849381939783a073a0817081403187404310a394a194917484938193978340318740431097bab895b765b0a4917475a384939783a081708187314031431043a95398a19487a3a8938193a093903140314310 box12134_0_gram87_run0_eq (run_from_eq row12134Orientation.signs 32 24 0x43b9b3a743a74397b79597a4b794b394a394978374834391973184a0b4508740431054b9a098509891a490a4a194b0847084917487a380a3a89384939783a073a081708187419731403184909580a130431090a4a394a194917487a3a893849381939783a073a0817081403187404310 box12134_0_gram87_run32_eq (box12134_0_gram87_run64_eq))

def box12134_0_gram87 : Tree 12 := .close 88 0x43b9b3a743a74397b79597a4b794b394a394978374834391973184a0b4508740431054b9a098509891a490a4a194b0847084917487a380a3a89384939783a073a081708187419731403184909580a130431090a4a394a194917487a3a893849381939783a073a0817081403187404310a394a194917484938193978340318740431097bab895b765b0a4917475a384939783a081708187314031431043a95398a19487a3a8938193a093903140314310
private theorem box12134_0_gram87_checked : box12134_0_gram87.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram85_right = true :=
  Tree.checkToFrom_close_eq box12134_0_gram87_run (by decide +kernel)

def box12134_0_gram85 : Tree 12 := .split 24 0x958097bab765917475a390314031431097ba5398b765917475a3403197ba95ba54bab4a943a9539895a491a4a19497a3 3 9 (85065168438236) box12134_0_gram86 box12134_0_gram87
private theorem box12134_0_gram85_checked : box12134_0_gram85.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram83_right = true :=
  Tree.checkToFrom_split_eq box12134_0_gram85_run box12134_0_gram85_left_eq box12134_0_gram85_right_eq box12134_0_gram86_checked box12134_0_gram87_checked

def box12134_0_gram83 : Tree 12 := .split 0 0x0 9 10 (156520458802562) box12134_0_gram84 box12134_0_gram85
private theorem box12134_0_gram83_checked : box12134_0_gram83.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram73_right = true :=
  Tree.checkToFrom_split_eq box12134_0_gram83_run box12134_0_gram83_left_eq box12134_0_gram83_right_eq box12134_0_gram84_checked box12134_0_gram85_checked

def box12134_0_gram73 : Tree 12 := .split 0 0x0 3 10 (-61246738316794) box12134_0_gram74 box12134_0_gram83
private theorem box12134_0_gram73_checked : box12134_0_gram73.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram61_right = true :=
  Tree.checkToFrom_split_eq box12134_0_gram73_run box12134_0_gram73_left_eq box12134_0_gram73_right_eq box12134_0_gram74_checked box12134_0_gram83_checked

def box12134_0_gram61 : Tree 12 := .split 1 0x91a4 3 9 (61246738316794) box12134_0_gram62 box12134_0_gram73
private theorem box12134_0_gram61_checked : box12134_0_gram61.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram39_right = true :=
  Tree.checkToFrom_split_eq box12134_0_gram61_run box12134_0_gram61_left_eq box12134_0_gram61_right_eq box12134_0_gram62_checked box12134_0_gram73_checked

def box12134_0_gram39 : Tree 12 := .split 0 0x0 9 10 (108883598559678) box12134_0_gram40 box12134_0_gram61
theorem box12134_0_gram39_checked : box12134_0_gram39.checkToFrom row12134Orientation.signs (fun _ => false) box12134_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box12134_0_gram39_run box12134_0_gram39_left_eq box12134_0_gram39_right_eq box12134_0_gram40_checked box12134_0_gram61_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
