module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box07.Bounds

/-! # Gram checks for row 12134 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_7_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram138_left.bind (run row12134Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box12134_7_gram139_run0 : Option (Grid 12) := box12134_7_gram139_run0Rows.map Grid.ofRows
private theorem box12134_7_gram139_run0_eq : (box12134_7_gram138_left.bind (run row12134Orientation.signs 1 0x97a4)) = box12134_7_gram139_run0 := by decide +kernel

private theorem box12134_7_gram139_run : box12134_7_gram138_left.bind (run row12134Orientation.signs 1 0x97a4) = box12134_7_gram139_run0 :=
  box12134_7_gram139_run0_eq

private def box12134_7_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram139_run0 0 0 3 9 (160344178163677) false).map Grid.toRows)
private def box12134_7_gram139_left : Option (Grid 12) := box12134_7_gram139_leftRows.map Grid.ofRows
private theorem box12134_7_gram139_left_eq : splitChild? row12134Orientation.signs box12134_7_gram139_run0 0 0 3 9 (160344178163677) false = box12134_7_gram139_left := by decide +kernel

private def box12134_7_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram139_run0 0 0 3 9 (160344178163677) true).map Grid.toRows)
private def box12134_7_gram139_right : Option (Grid 12) := box12134_7_gram139_rightRows.map Grid.ofRows
private theorem box12134_7_gram139_right_eq : splitChild? row12134Orientation.signs box12134_7_gram139_run0 0 0 3 9 (160344178163677) true = box12134_7_gram139_right := by decide +kernel

private theorem box12134_7_gram140_run : box12134_7_gram139_left.bind (run row12134Orientation.signs 0 0x0) = box12134_7_gram139_left :=
  run_from_zero row12134Orientation.signs 0 box12134_7_gram139_left

private def box12134_7_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram139_left 0 0 3 10 (-67545793703079) false).map Grid.toRows)
private def box12134_7_gram140_left : Option (Grid 12) := box12134_7_gram140_leftRows.map Grid.ofRows
private theorem box12134_7_gram140_left_eq : splitChild? row12134Orientation.signs box12134_7_gram139_left 0 0 3 10 (-67545793703079) false = box12134_7_gram140_left := by decide +kernel

private def box12134_7_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram139_left 0 0 3 10 (-67545793703079) true).map Grid.toRows)
private def box12134_7_gram140_right : Option (Grid 12) := box12134_7_gram140_rightRows.map Grid.ofRows
private theorem box12134_7_gram140_right_eq : splitChild? row12134Orientation.signs box12134_7_gram139_left 0 0 3 10 (-67545793703079) true = box12134_7_gram140_right := by decide +kernel

private theorem box12134_7_gram141_run : box12134_7_gram140_left.bind (run row12134Orientation.signs 0 0x0) = box12134_7_gram140_left :=
  run_from_zero row12134Orientation.signs 0 box12134_7_gram140_left

private def box12134_7_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram140_left 0 0 9 10 (67545793703079) false).map Grid.toRows)
private def box12134_7_gram141_left : Option (Grid 12) := box12134_7_gram141_leftRows.map Grid.ofRows
private theorem box12134_7_gram141_left_eq : splitChild? row12134Orientation.signs box12134_7_gram140_left 0 0 9 10 (67545793703079) false = box12134_7_gram141_left := by decide +kernel

private def box12134_7_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram140_left 0 0 9 10 (67545793703079) true).map Grid.toRows)
private def box12134_7_gram141_right : Option (Grid 12) := box12134_7_gram141_rightRows.map Grid.ofRows
private theorem box12134_7_gram141_right_eq : splitChild? row12134Orientation.signs box12134_7_gram140_left 0 0 9 10 (67545793703079) true = box12134_7_gram141_right := by decide +kernel

private def box12134_7_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram141_left.bind (run row12134Orientation.signs 32 0xb4a984934031431043a9a9b440314310b4a943a9a9b440314310b4a943a9a9b440314310b4a943a9a9b440314310b4a943a9a9b44031b4a943a9a9b4b4a9a9b4b4a9a9b4b4a997a4))).map Grid.toRows)
private def box12134_7_gram142_run0 : Option (Grid 12) := box12134_7_gram142_run0Rows.map Grid.ofRows
private theorem box12134_7_gram142_run0_eq : (box12134_7_gram141_left.bind (run row12134Orientation.signs 32 0xb4a984934031431043a9a9b440314310b4a943a9a9b440314310b4a943a9a9b440314310b4a943a9a9b440314310b4a943a9a9b44031b4a943a9a9b4b4a9a9b4b4a9a9b4b4a997a4)) = box12134_7_gram142_run0 := by decide +kernel

private def box12134_7_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram142_run0.bind (run row12134Orientation.signs 4 0xb4a9849340314310))).map Grid.toRows)
private def box12134_7_gram142_run32 : Option (Grid 12) := box12134_7_gram142_run32Rows.map Grid.ofRows
private theorem box12134_7_gram142_run32_eq : (box12134_7_gram142_run0.bind (run row12134Orientation.signs 4 0xb4a9849340314310)) = box12134_7_gram142_run32 := by decide +kernel

private theorem box12134_7_gram142_run : box12134_7_gram141_left.bind (run row12134Orientation.signs 36 0xb4a984934031431043a9a9b440314310b4a943a9a9b440314310b4a943a9a9b440314310b4a943a9a9b440314310b4a943a9a9b44031b4a943a9a9b4b4a9a9b4b4a9a9b4b4a997a4) = box12134_7_gram142_run32 :=
  run_from_eq row12134Orientation.signs 32 4 0xb4a984934031431043a9a9b440314310b4a943a9a9b440314310b4a943a9a9b440314310b4a943a9a9b440314310b4a943a9a9b44031b4a943a9a9b4b4a9a9b4b4a9a9b4b4a997a4 box12134_7_gram142_run0_eq (box12134_7_gram142_run32_eq)

private def box12134_7_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram142_run32 0 0 3 9 (137144582048527) false).map Grid.toRows)
private def box12134_7_gram142_left : Option (Grid 12) := box12134_7_gram142_leftRows.map Grid.ofRows
private theorem box12134_7_gram142_left_eq : splitChild? row12134Orientation.signs box12134_7_gram142_run32 0 0 3 9 (137144582048527) false = box12134_7_gram142_left := by decide +kernel

private def box12134_7_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram142_run32 0 0 3 9 (137144582048527) true).map Grid.toRows)
private def box12134_7_gram142_right : Option (Grid 12) := box12134_7_gram142_rightRows.map Grid.ofRows
private theorem box12134_7_gram142_right_eq : splitChild? row12134Orientation.signs box12134_7_gram142_run32 0 0 3 9 (137144582048527) true = box12134_7_gram142_right := by decide +kernel

private def box12134_7_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram142_left.bind (run row12134Orientation.signs 11 0x304143baa3b9b3a9b3a7a397a9b4b794b39497838740))).map Grid.toRows)
private def box12134_7_gram143_run0 : Option (Grid 12) := box12134_7_gram143_run0Rows.map Grid.ofRows
private theorem box12134_7_gram143_run0_eq : (box12134_7_gram142_left.bind (run row12134Orientation.signs 11 0x304143baa3b9b3a9b3a7a397a9b4b794b39497838740)) = box12134_7_gram143_run0 := by decide +kernel

private theorem box12134_7_gram143_run : box12134_7_gram142_left.bind (run row12134Orientation.signs 11 0x304143baa3b9b3a9b3a7a397a9b4b794b39497838740) = box12134_7_gram143_run0 :=
  box12134_7_gram143_run0_eq

def box12134_7_gram143 : Tree 12 := .close 11 0x304143baa3b9b3a9b3a7a397a9b4b794b39497838740
private theorem box12134_7_gram143_checked : box12134_7_gram143.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram142_left = true :=
  Tree.checkToFrom_close_eq box12134_7_gram143_run (by decide +kernel)

private def box12134_7_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram142_right.bind (run row12134Orientation.signs 28 0x30a7a397a09497a390a370a3a0937093a073934190414031431043a9a3977094917497a390a39783a073903140318740431043a970848493))).map Grid.toRows)
private def box12134_7_gram144_run0 : Option (Grid 12) := box12134_7_gram144_run0Rows.map Grid.ofRows
private theorem box12134_7_gram144_run0_eq : (box12134_7_gram142_right.bind (run row12134Orientation.signs 28 0x30a7a397a09497a390a370a3a0937093a073934190414031431043a9a3977094917497a390a39783a073903140318740431043a970848493)) = box12134_7_gram144_run0 := by decide +kernel

private theorem box12134_7_gram144_run : box12134_7_gram142_right.bind (run row12134Orientation.signs 28 0x30a7a397a09497a390a370a3a0937093a073934190414031431043a9a3977094917497a390a39783a073903140318740431043a970848493) = box12134_7_gram144_run0 :=
  box12134_7_gram144_run0_eq

def box12134_7_gram144 : Tree 12 := .close 28 0x30a7a397a09497a390a370a3a0937093a073934190414031431043a9a3977094917497a390a39783a073903140318740431043a970848493
private theorem box12134_7_gram144_checked : box12134_7_gram144.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram142_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram144_run (by decide +kernel)

def box12134_7_gram142 : Tree 12 := .split 36 0xb4a984934031431043a9a9b440314310b4a943a9a9b440314310b4a943a9a9b440314310b4a943a9a9b440314310b4a943a9a9b44031b4a943a9a9b4b4a9a9b4b4a9a9b4b4a997a4 3 9 (137144582048527) box12134_7_gram143 box12134_7_gram144
private theorem box12134_7_gram142_checked : box12134_7_gram142.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram141_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram142_run box12134_7_gram142_left_eq box12134_7_gram142_right_eq box12134_7_gram143_checked box12134_7_gram144_checked

private def box12134_7_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram141_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_7_gram145_run0 : Option (Grid 12) := box12134_7_gram145_run0Rows.map Grid.ofRows
private theorem box12134_7_gram145_run0_eq : (box12134_7_gram141_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_7_gram145_run0 := by decide +kernel

private theorem box12134_7_gram145_run : box12134_7_gram141_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_7_gram145_run0 :=
  box12134_7_gram145_run0_eq

private def box12134_7_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram145_run0 0 0 3 9 (137144582048527) false).map Grid.toRows)
private def box12134_7_gram145_left : Option (Grid 12) := box12134_7_gram145_leftRows.map Grid.ofRows
private theorem box12134_7_gram145_left_eq : splitChild? row12134Orientation.signs box12134_7_gram145_run0 0 0 3 9 (137144582048527) false = box12134_7_gram145_left := by decide +kernel

private def box12134_7_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram145_run0 0 0 3 9 (137144582048527) true).map Grid.toRows)
private def box12134_7_gram145_right : Option (Grid 12) := box12134_7_gram145_rightRows.map Grid.ofRows
private theorem box12134_7_gram145_right_eq : splitChild? row12134Orientation.signs box12134_7_gram145_run0 0 0 3 9 (137144582048527) true = box12134_7_gram145_right := by decide +kernel

private theorem box12134_7_gram146_run : box12134_7_gram145_left.bind (run row12134Orientation.signs 0 0x0) = box12134_7_gram145_left :=
  run_from_zero row12134Orientation.signs 0 box12134_7_gram145_left

private def box12134_7_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram145_left 0 0 3 10 (-90745389818229) false).map Grid.toRows)
private def box12134_7_gram146_left : Option (Grid 12) := box12134_7_gram146_leftRows.map Grid.ofRows
private theorem box12134_7_gram146_left_eq : splitChild? row12134Orientation.signs box12134_7_gram145_left 0 0 3 10 (-90745389818229) false = box12134_7_gram146_left := by decide +kernel

private def box12134_7_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram145_left 0 0 3 10 (-90745389818229) true).map Grid.toRows)
private def box12134_7_gram146_right : Option (Grid 12) := box12134_7_gram146_rightRows.map Grid.ofRows
private theorem box12134_7_gram146_right_eq : splitChild? row12134Orientation.signs box12134_7_gram145_left 0 0 3 10 (-90745389818229) true = box12134_7_gram146_right := by decide +kernel

private theorem box12134_7_gram147_run : box12134_7_gram146_left.bind (run row12134Orientation.signs 0 0x0) = box12134_7_gram146_left :=
  run_from_zero row12134Orientation.signs 0 box12134_7_gram146_left

private def box12134_7_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram146_left 0 0 9 10 (90745389818228) false).map Grid.toRows)
private def box12134_7_gram147_left : Option (Grid 12) := box12134_7_gram147_leftRows.map Grid.ofRows
private theorem box12134_7_gram147_left_eq : splitChild? row12134Orientation.signs box12134_7_gram146_left 0 0 9 10 (90745389818228) false = box12134_7_gram147_left := by decide +kernel

private def box12134_7_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram146_left 0 0 9 10 (90745389818228) true).map Grid.toRows)
private def box12134_7_gram147_right : Option (Grid 12) := box12134_7_gram147_rightRows.map Grid.ofRows
private theorem box12134_7_gram147_right_eq : splitChild? row12134Orientation.signs box12134_7_gram146_left 0 0 9 10 (90745389818228) true = box12134_7_gram147_right := by decide +kernel

private def box12134_7_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram147_left.bind (run row12134Orientation.signs 10 0xa3b9b3a9b3a7b794b3949783b4a943a987a3a893))).map Grid.toRows)
private def box12134_7_gram148_run0 : Option (Grid 12) := box12134_7_gram148_run0Rows.map Grid.ofRows
private theorem box12134_7_gram148_run0_eq : (box12134_7_gram147_left.bind (run row12134Orientation.signs 10 0xa3b9b3a9b3a7b794b3949783b4a943a987a3a893)) = box12134_7_gram148_run0 := by decide +kernel

private theorem box12134_7_gram148_run : box12134_7_gram147_left.bind (run row12134Orientation.signs 10 0xa3b9b3a9b3a7b794b3949783b4a943a987a3a893) = box12134_7_gram148_run0 :=
  box12134_7_gram148_run0_eq

def box12134_7_gram148 : Tree 12 := .close 10 0xa3b9b3a9b3a7b794b3949783b4a943a987a3a893
private theorem box12134_7_gram148_checked : box12134_7_gram148.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram147_left = true :=
  Tree.checkToFrom_close_eq box12134_7_gram148_run (by decide +kernel)

private def box12134_7_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram147_right.bind (run row12134Orientation.signs 14 0x97a397839741874097bab7948493978391838173403143a987a3a893))).map Grid.toRows)
private def box12134_7_gram149_run0 : Option (Grid 12) := box12134_7_gram149_run0Rows.map Grid.ofRows
private theorem box12134_7_gram149_run0_eq : (box12134_7_gram147_right.bind (run row12134Orientation.signs 14 0x97a397839741874097bab7948493978391838173403143a987a3a893)) = box12134_7_gram149_run0 := by decide +kernel

private theorem box12134_7_gram149_run : box12134_7_gram147_right.bind (run row12134Orientation.signs 14 0x97a397839741874097bab7948493978391838173403143a987a3a893) = box12134_7_gram149_run0 :=
  box12134_7_gram149_run0_eq

def box12134_7_gram149 : Tree 12 := .close 14 0x97a397839741874097bab7948493978391838173403143a987a3a893
private theorem box12134_7_gram149_checked : box12134_7_gram149.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram147_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram149_run (by decide +kernel)

def box12134_7_gram147 : Tree 12 := .split 0 0x0 9 10 (90745389818228) box12134_7_gram148 box12134_7_gram149
private theorem box12134_7_gram147_checked : box12134_7_gram147.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram146_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram147_run box12134_7_gram147_left_eq box12134_7_gram147_right_eq box12134_7_gram148_checked box12134_7_gram149_checked

private def box12134_7_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram146_right.bind (run row12134Orientation.signs 9 0x40314310b3a7b7949783403143a987a3a893))).map Grid.toRows)
private def box12134_7_gram150_run0 : Option (Grid 12) := box12134_7_gram150_run0Rows.map Grid.ofRows
private theorem box12134_7_gram150_run0_eq : (box12134_7_gram146_right.bind (run row12134Orientation.signs 9 0x40314310b3a7b7949783403143a987a3a893)) = box12134_7_gram150_run0 := by decide +kernel

private theorem box12134_7_gram150_run : box12134_7_gram146_right.bind (run row12134Orientation.signs 9 0x40314310b3a7b7949783403143a987a3a893) = box12134_7_gram150_run0 :=
  box12134_7_gram150_run0_eq

private def box12134_7_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram150_run0 0 0 9 10 (90745389818228) false).map Grid.toRows)
private def box12134_7_gram150_left : Option (Grid 12) := box12134_7_gram150_leftRows.map Grid.ofRows
private theorem box12134_7_gram150_left_eq : splitChild? row12134Orientation.signs box12134_7_gram150_run0 0 0 9 10 (90745389818228) false = box12134_7_gram150_left := by decide +kernel

private def box12134_7_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram150_run0 0 0 9 10 (90745389818228) true).map Grid.toRows)
private def box12134_7_gram150_right : Option (Grid 12) := box12134_7_gram150_rightRows.map Grid.ofRows
private theorem box12134_7_gram150_right_eq : splitChild? row12134Orientation.signs box12134_7_gram150_run0 0 0 9 10 (90745389818228) true = box12134_7_gram150_right := by decide +kernel

private def box12134_7_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram150_left.bind (run row12134Orientation.signs 5 0x304143b9b3a7b79497a3))).map Grid.toRows)
private def box12134_7_gram151_run0 : Option (Grid 12) := box12134_7_gram151_run0Rows.map Grid.ofRows
private theorem box12134_7_gram151_run0_eq : (box12134_7_gram150_left.bind (run row12134Orientation.signs 5 0x304143b9b3a7b79497a3)) = box12134_7_gram151_run0 := by decide +kernel

private theorem box12134_7_gram151_run : box12134_7_gram150_left.bind (run row12134Orientation.signs 5 0x304143b9b3a7b79497a3) = box12134_7_gram151_run0 :=
  box12134_7_gram151_run0_eq

def box12134_7_gram151 : Tree 12 := .close 5 0x304143b9b3a7b79497a3
private theorem box12134_7_gram151_checked : box12134_7_gram151.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram150_left = true :=
  Tree.checkToFrom_close_eq box12134_7_gram151_run (by decide +kernel)

private def box12134_7_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram150_right.bind (run row12134Orientation.signs 6 0x304143baa3b9b3a9b3944310))).map Grid.toRows)
private def box12134_7_gram152_run0 : Option (Grid 12) := box12134_7_gram152_run0Rows.map Grid.ofRows
private theorem box12134_7_gram152_run0_eq : (box12134_7_gram150_right.bind (run row12134Orientation.signs 6 0x304143baa3b9b3a9b3944310)) = box12134_7_gram152_run0 := by decide +kernel

private theorem box12134_7_gram152_run : box12134_7_gram150_right.bind (run row12134Orientation.signs 6 0x304143baa3b9b3a9b3944310) = box12134_7_gram152_run0 :=
  box12134_7_gram152_run0_eq

def box12134_7_gram152 : Tree 12 := .close 6 0x304143baa3b9b3a9b3944310
private theorem box12134_7_gram152_checked : box12134_7_gram152.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram150_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram152_run (by decide +kernel)

def box12134_7_gram150 : Tree 12 := .split 9 0x40314310b3a7b7949783403143a987a3a893 9 10 (90745389818228) box12134_7_gram151 box12134_7_gram152
private theorem box12134_7_gram150_checked : box12134_7_gram150.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram146_right = true :=
  Tree.checkToFrom_split_eq box12134_7_gram150_run box12134_7_gram150_left_eq box12134_7_gram150_right_eq box12134_7_gram151_checked box12134_7_gram152_checked

def box12134_7_gram146 : Tree 12 := .split 0 0x0 3 10 (-90745389818229) box12134_7_gram147 box12134_7_gram150
private theorem box12134_7_gram146_checked : box12134_7_gram146.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram145_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram146_run box12134_7_gram146_left_eq box12134_7_gram146_right_eq box12134_7_gram147_checked box12134_7_gram150_checked

private def box12134_7_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram145_right.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_7_gram153_run0 : Option (Grid 12) := box12134_7_gram153_run0Rows.map Grid.ofRows
private theorem box12134_7_gram153_run0_eq : (box12134_7_gram145_right.bind (run row12134Orientation.signs 1 0x8193)) = box12134_7_gram153_run0 := by decide +kernel

private theorem box12134_7_gram153_run : box12134_7_gram145_right.bind (run row12134Orientation.signs 1 0x8193) = box12134_7_gram153_run0 :=
  box12134_7_gram153_run0_eq

private def box12134_7_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram153_run0 0 0 3 10 (-90745389818229) false).map Grid.toRows)
private def box12134_7_gram153_left : Option (Grid 12) := box12134_7_gram153_leftRows.map Grid.ofRows
private theorem box12134_7_gram153_left_eq : splitChild? row12134Orientation.signs box12134_7_gram153_run0 0 0 3 10 (-90745389818229) false = box12134_7_gram153_left := by decide +kernel

private def box12134_7_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram153_run0 0 0 3 10 (-90745389818229) true).map Grid.toRows)
private def box12134_7_gram153_right : Option (Grid 12) := box12134_7_gram153_rightRows.map Grid.ofRows
private theorem box12134_7_gram153_right_eq : splitChild? row12134Orientation.signs box12134_7_gram153_run0 0 0 3 10 (-90745389818229) true = box12134_7_gram153_right := by decide +kernel

private def box12134_7_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram153_left.bind (run row12134Orientation.signs 4 0x9183817387a3a893))).map Grid.toRows)
private def box12134_7_gram154_run0 : Option (Grid 12) := box12134_7_gram154_run0Rows.map Grid.ofRows
private theorem box12134_7_gram154_run0_eq : (box12134_7_gram153_left.bind (run row12134Orientation.signs 4 0x9183817387a3a893)) = box12134_7_gram154_run0 := by decide +kernel

private theorem box12134_7_gram154_run : box12134_7_gram153_left.bind (run row12134Orientation.signs 4 0x9183817387a3a893) = box12134_7_gram154_run0 :=
  box12134_7_gram154_run0_eq

private def box12134_7_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram154_run0 0 0 9 10 (90745389818228) false).map Grid.toRows)
private def box12134_7_gram154_left : Option (Grid 12) := box12134_7_gram154_leftRows.map Grid.ofRows
private theorem box12134_7_gram154_left_eq : splitChild? row12134Orientation.signs box12134_7_gram154_run0 0 0 9 10 (90745389818228) false = box12134_7_gram154_left := by decide +kernel

private def box12134_7_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram154_run0 0 0 9 10 (90745389818228) true).map Grid.toRows)
private def box12134_7_gram154_right : Option (Grid 12) := box12134_7_gram154_rightRows.map Grid.ofRows
private theorem box12134_7_gram154_right_eq : splitChild? row12134Orientation.signs box12134_7_gram154_run0 0 0 9 10 (90745389818228) true = box12134_7_gram154_right := by decide +kernel

private def box12134_7_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram154_left.bind (run row12134Orientation.signs 12 0x31bab3a7a197b794b194917497a39783974197a487a3a893))).map Grid.toRows)
private def box12134_7_gram155_run0 : Option (Grid 12) := box12134_7_gram155_run0Rows.map Grid.ofRows
private theorem box12134_7_gram155_run0_eq : (box12134_7_gram154_left.bind (run row12134Orientation.signs 12 0x31bab3a7a197b794b194917497a39783974197a487a3a893)) = box12134_7_gram155_run0 := by decide +kernel

private theorem box12134_7_gram155_run : box12134_7_gram154_left.bind (run row12134Orientation.signs 12 0x31bab3a7a197b794b194917497a39783974197a487a3a893) = box12134_7_gram155_run0 :=
  box12134_7_gram155_run0_eq

def box12134_7_gram155 : Tree 12 := .close 12 0x31bab3a7a197b794b194917497a39783974197a487a3a893
private theorem box12134_7_gram155_checked : box12134_7_gram155.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram154_left = true :=
  Tree.checkToFrom_close_eq box12134_7_gram155_run (by decide +kernel)

private def box12134_7_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram154_right.bind (run row12134Orientation.signs 12 0x431040a9439890a490a3a07370818471403143a987a3a893))).map Grid.toRows)
private def box12134_7_gram156_run0 : Option (Grid 12) := box12134_7_gram156_run0Rows.map Grid.ofRows
private theorem box12134_7_gram156_run0_eq : (box12134_7_gram154_right.bind (run row12134Orientation.signs 12 0x431040a9439890a490a3a07370818471403143a987a3a893)) = box12134_7_gram156_run0 := by decide +kernel

private theorem box12134_7_gram156_run : box12134_7_gram154_right.bind (run row12134Orientation.signs 12 0x431040a9439890a490a3a07370818471403143a987a3a893) = box12134_7_gram156_run0 :=
  box12134_7_gram156_run0_eq

def box12134_7_gram156 : Tree 12 := .close 12 0x431040a9439890a490a3a07370818471403143a987a3a893
private theorem box12134_7_gram156_checked : box12134_7_gram156.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram154_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram156_run (by decide +kernel)

def box12134_7_gram154 : Tree 12 := .split 4 0x9183817387a3a893 9 10 (90745389818228) box12134_7_gram155 box12134_7_gram156
private theorem box12134_7_gram154_checked : box12134_7_gram154.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram153_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram154_run box12134_7_gram154_left_eq box12134_7_gram154_right_eq box12134_7_gram155_checked box12134_7_gram156_checked

private def box12134_7_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram153_right.bind (run row12134Orientation.signs 1 0xa073))).map Grid.toRows)
private def box12134_7_gram157_run0 : Option (Grid 12) := box12134_7_gram157_run0Rows.map Grid.ofRows
private theorem box12134_7_gram157_run0_eq : (box12134_7_gram153_right.bind (run row12134Orientation.signs 1 0xa073)) = box12134_7_gram157_run0 := by decide +kernel

private theorem box12134_7_gram157_run : box12134_7_gram153_right.bind (run row12134Orientation.signs 1 0xa073) = box12134_7_gram157_run0 :=
  box12134_7_gram157_run0_eq

private def box12134_7_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram157_run0 0 0 9 10 (90745389818228) false).map Grid.toRows)
private def box12134_7_gram157_left : Option (Grid 12) := box12134_7_gram157_leftRows.map Grid.ofRows
private theorem box12134_7_gram157_left_eq : splitChild? row12134Orientation.signs box12134_7_gram157_run0 0 0 9 10 (90745389818228) false = box12134_7_gram157_left := by decide +kernel

private def box12134_7_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram157_run0 0 0 9 10 (90745389818228) true).map Grid.toRows)
private def box12134_7_gram157_right : Option (Grid 12) := box12134_7_gram157_rightRows.map Grid.ofRows
private theorem box12134_7_gram157_right_eq : splitChild? row12134Orientation.signs box12134_7_gram157_run0 0 0 9 10 (90745389818228) true = box12134_7_gram157_right := by decide +kernel

private def box12134_7_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram157_left.bind (run row12134Orientation.signs 21 0xa093a073709190414031431043bab3a9b3a7b794b394917497a397834031b4a943a997a487a390a3a893))).map Grid.toRows)
private def box12134_7_gram158_run0 : Option (Grid 12) := box12134_7_gram158_run0Rows.map Grid.ofRows
private theorem box12134_7_gram158_run0_eq : (box12134_7_gram157_left.bind (run row12134Orientation.signs 21 0xa093a073709190414031431043bab3a9b3a7b794b394917497a397834031b4a943a997a487a390a3a893)) = box12134_7_gram158_run0 := by decide +kernel

private theorem box12134_7_gram158_run : box12134_7_gram157_left.bind (run row12134Orientation.signs 21 0xa093a073709190414031431043bab3a9b3a7b794b394917497a397834031b4a943a997a487a390a3a893) = box12134_7_gram158_run0 :=
  box12134_7_gram158_run0_eq

def box12134_7_gram158 : Tree 12 := .close 21 0xa093a073709190414031431043bab3a9b3a7b794b394917497a397834031b4a943a997a487a390a3a893
private theorem box12134_7_gram158_checked : box12134_7_gram158.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram157_left = true :=
  Tree.checkToFrom_close_eq box12134_7_gram158_run (by decide +kernel)

private def box12134_7_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram157_right.bind (run row12134Orientation.signs 21 0x30a7a094709497a390a39783a07340318740431097ba90a4b794708484939783a043403143a987a3a893))).map Grid.toRows)
private def box12134_7_gram159_run0 : Option (Grid 12) := box12134_7_gram159_run0Rows.map Grid.ofRows
private theorem box12134_7_gram159_run0_eq : (box12134_7_gram157_right.bind (run row12134Orientation.signs 21 0x30a7a094709497a390a39783a07340318740431097ba90a4b794708484939783a043403143a987a3a893)) = box12134_7_gram159_run0 := by decide +kernel

private theorem box12134_7_gram159_run : box12134_7_gram157_right.bind (run row12134Orientation.signs 21 0x30a7a094709497a390a39783a07340318740431097ba90a4b794708484939783a043403143a987a3a893) = box12134_7_gram159_run0 :=
  box12134_7_gram159_run0_eq

def box12134_7_gram159 : Tree 12 := .close 21 0x30a7a094709497a390a39783a07340318740431097ba90a4b794708484939783a043403143a987a3a893
private theorem box12134_7_gram159_checked : box12134_7_gram159.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram157_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram159_run (by decide +kernel)

def box12134_7_gram157 : Tree 12 := .split 1 0xa073 9 10 (90745389818228) box12134_7_gram158 box12134_7_gram159
private theorem box12134_7_gram157_checked : box12134_7_gram157.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram153_right = true :=
  Tree.checkToFrom_split_eq box12134_7_gram157_run box12134_7_gram157_left_eq box12134_7_gram157_right_eq box12134_7_gram158_checked box12134_7_gram159_checked

def box12134_7_gram153 : Tree 12 := .split 1 0x8193 3 10 (-90745389818229) box12134_7_gram154 box12134_7_gram157
private theorem box12134_7_gram153_checked : box12134_7_gram153.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram145_right = true :=
  Tree.checkToFrom_split_eq box12134_7_gram153_run box12134_7_gram153_left_eq box12134_7_gram153_right_eq box12134_7_gram154_checked box12134_7_gram157_checked

def box12134_7_gram145 : Tree 12 := .split 1 0xb4a9 3 9 (137144582048527) box12134_7_gram146 box12134_7_gram153
private theorem box12134_7_gram145_checked : box12134_7_gram145.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram141_right = true :=
  Tree.checkToFrom_split_eq box12134_7_gram145_run box12134_7_gram145_left_eq box12134_7_gram145_right_eq box12134_7_gram146_checked box12134_7_gram153_checked

def box12134_7_gram141 : Tree 12 := .split 0 0x0 9 10 (67545793703079) box12134_7_gram142 box12134_7_gram145
private theorem box12134_7_gram141_checked : box12134_7_gram141.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram140_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram141_run box12134_7_gram141_left_eq box12134_7_gram141_right_eq box12134_7_gram142_checked box12134_7_gram145_checked

private theorem box12134_7_gram160_run : box12134_7_gram140_right.bind (run row12134Orientation.signs 0 0x0) = box12134_7_gram140_right :=
  run_from_zero row12134Orientation.signs 0 box12134_7_gram140_right

private def box12134_7_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram140_right 0 0 9 10 (67545793703079) false).map Grid.toRows)
private def box12134_7_gram160_left : Option (Grid 12) := box12134_7_gram160_leftRows.map Grid.ofRows
private theorem box12134_7_gram160_left_eq : splitChild? row12134Orientation.signs box12134_7_gram140_right 0 0 9 10 (67545793703079) false = box12134_7_gram160_left := by decide +kernel

private def box12134_7_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram140_right 0 0 9 10 (67545793703079) true).map Grid.toRows)
private def box12134_7_gram160_right : Option (Grid 12) := box12134_7_gram160_rightRows.map Grid.ofRows
private theorem box12134_7_gram160_right_eq : splitChild? row12134Orientation.signs box12134_7_gram140_right 0 0 9 10 (67545793703079) true = box12134_7_gram160_right := by decide +kernel

private def box12134_7_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram160_left.bind (run row12134Orientation.signs 32 0x304143a993a44310a9b440314310b4a943a9a9b44031431043bab4a9b3a9a9b4b3944081403184b9b8a9b4a943a9a9b48193b4a9a9b491749783b4a997a487a3a893))).map Grid.toRows)
private def box12134_7_gram161_run0 : Option (Grid 12) := box12134_7_gram161_run0Rows.map Grid.ofRows
private theorem box12134_7_gram161_run0_eq : (box12134_7_gram160_left.bind (run row12134Orientation.signs 32 0x304143a993a44310a9b440314310b4a943a9a9b44031431043bab4a9b3a9a9b4b3944081403184b9b8a9b4a943a9a9b48193b4a9a9b491749783b4a997a487a3a893)) = box12134_7_gram161_run0 := by decide +kernel

private def box12134_7_gram161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram161_run0.bind (run row12134Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12134_7_gram161_run32 : Option (Grid 12) := box12134_7_gram161_run32Rows.map Grid.ofRows
private theorem box12134_7_gram161_run32_eq : (box12134_7_gram161_run0.bind (run row12134Orientation.signs 1 0x3041)) = box12134_7_gram161_run32 := by decide +kernel

private theorem box12134_7_gram161_run : box12134_7_gram160_left.bind (run row12134Orientation.signs 33 0x304143a993a44310a9b440314310b4a943a9a9b44031431043bab4a9b3a9a9b4b3944081403184b9b8a9b4a943a9a9b48193b4a9a9b491749783b4a997a487a3a893) = box12134_7_gram161_run32 :=
  run_from_eq row12134Orientation.signs 32 1 0x304143a993a44310a9b440314310b4a943a9a9b44031431043bab4a9b3a9a9b4b3944081403184b9b8a9b4a943a9a9b48193b4a9a9b491749783b4a997a487a3a893 box12134_7_gram161_run0_eq (box12134_7_gram161_run32_eq)

def box12134_7_gram161 : Tree 12 := .close 33 0x304143a993a44310a9b440314310b4a943a9a9b44031431043bab4a9b3a9a9b4b3944081403184b9b8a9b4a943a9a9b48193b4a9a9b491749783b4a997a487a3a893
private theorem box12134_7_gram161_checked : box12134_7_gram161.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram160_left = true :=
  Tree.checkToFrom_close_eq box12134_7_gram161_run (by decide +kernel)

private def box12134_7_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram160_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_7_gram162_run0 : Option (Grid 12) := box12134_7_gram162_run0Rows.map Grid.ofRows
private theorem box12134_7_gram162_run0_eq : (box12134_7_gram160_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_7_gram162_run0 := by decide +kernel

private theorem box12134_7_gram162_run : box12134_7_gram160_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_7_gram162_run0 :=
  box12134_7_gram162_run0_eq

private def box12134_7_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram162_run0 0 0 3 9 (137144582048527) false).map Grid.toRows)
private def box12134_7_gram162_left : Option (Grid 12) := box12134_7_gram162_leftRows.map Grid.ofRows
private theorem box12134_7_gram162_left_eq : splitChild? row12134Orientation.signs box12134_7_gram162_run0 0 0 3 9 (137144582048527) false = box12134_7_gram162_left := by decide +kernel

private def box12134_7_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram162_run0 0 0 3 9 (137144582048527) true).map Grid.toRows)
private def box12134_7_gram162_right : Option (Grid 12) := box12134_7_gram162_rightRows.map Grid.ofRows
private theorem box12134_7_gram162_right_eq : splitChild? row12134Orientation.signs box12134_7_gram162_run0 0 0 3 9 (137144582048527) true = box12134_7_gram162_right := by decide +kernel

private theorem box12134_7_gram163_run : box12134_7_gram162_left.bind (run row12134Orientation.signs 0 0x0) = box12134_7_gram162_left :=
  run_from_zero row12134Orientation.signs 0 box12134_7_gram162_left

private def box12134_7_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram162_left 0 0 3 10 (-44346197587930) false).map Grid.toRows)
private def box12134_7_gram163_left : Option (Grid 12) := box12134_7_gram163_leftRows.map Grid.ofRows
private theorem box12134_7_gram163_left_eq : splitChild? row12134Orientation.signs box12134_7_gram162_left 0 0 3 10 (-44346197587930) false = box12134_7_gram163_left := by decide +kernel

private def box12134_7_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram162_left 0 0 3 10 (-44346197587930) true).map Grid.toRows)
private def box12134_7_gram163_right : Option (Grid 12) := box12134_7_gram163_rightRows.map Grid.ofRows
private theorem box12134_7_gram163_right_eq : splitChild? row12134Orientation.signs box12134_7_gram162_left 0 0 3 10 (-44346197587930) true = box12134_7_gram163_right := by decide +kernel

private def box12134_7_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram163_left.bind (run row12134Orientation.signs 23 0xa073a04370434031431043bab394708484934031431043bab3a9b39440314310b3a7b7949783403143a987a3a893))).map Grid.toRows)
private def box12134_7_gram164_run0 : Option (Grid 12) := box12134_7_gram164_run0Rows.map Grid.ofRows
private theorem box12134_7_gram164_run0_eq : (box12134_7_gram163_left.bind (run row12134Orientation.signs 23 0xa073a04370434031431043bab394708484934031431043bab3a9b39440314310b3a7b7949783403143a987a3a893)) = box12134_7_gram164_run0 := by decide +kernel

private theorem box12134_7_gram164_run : box12134_7_gram163_left.bind (run row12134Orientation.signs 23 0xa073a04370434031431043bab394708484934031431043bab3a9b39440314310b3a7b7949783403143a987a3a893) = box12134_7_gram164_run0 :=
  box12134_7_gram164_run0_eq

def box12134_7_gram164 : Tree 12 := .close 23 0xa073a04370434031431043bab394708484934031431043bab3a9b39440314310b3a7b7949783403143a987a3a893
private theorem box12134_7_gram164_checked : box12134_7_gram164.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram163_left = true :=
  Tree.checkToFrom_close_eq box12134_7_gram164_run (by decide +kernel)

private def box12134_7_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram163_right.bind (run row12134Orientation.signs 6 0xa394431040314310403143a9))).map Grid.toRows)
private def box12134_7_gram165_run0 : Option (Grid 12) := box12134_7_gram165_run0Rows.map Grid.ofRows
private theorem box12134_7_gram165_run0_eq : (box12134_7_gram163_right.bind (run row12134Orientation.signs 6 0xa394431040314310403143a9)) = box12134_7_gram165_run0 := by decide +kernel

private theorem box12134_7_gram165_run : box12134_7_gram163_right.bind (run row12134Orientation.signs 6 0xa394431040314310403143a9) = box12134_7_gram165_run0 :=
  box12134_7_gram165_run0_eq

def box12134_7_gram165 : Tree 12 := .close 6 0xa394431040314310403143a9
private theorem box12134_7_gram165_checked : box12134_7_gram165.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram163_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram165_run (by decide +kernel)

def box12134_7_gram163 : Tree 12 := .split 0 0x0 3 10 (-44346197587930) box12134_7_gram164 box12134_7_gram165
private theorem box12134_7_gram163_checked : box12134_7_gram163.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram162_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram163_run box12134_7_gram163_left_eq box12134_7_gram163_right_eq box12134_7_gram164_checked box12134_7_gram165_checked

private theorem box12134_7_gram166_run : box12134_7_gram162_right.bind (run row12134Orientation.signs 0 0x0) = box12134_7_gram162_right :=
  run_from_zero row12134Orientation.signs 0 box12134_7_gram162_right

private def box12134_7_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram162_right 0 0 3 10 (-44346197587930) false).map Grid.toRows)
private def box12134_7_gram166_left : Option (Grid 12) := box12134_7_gram166_leftRows.map Grid.ofRows
private theorem box12134_7_gram166_left_eq : splitChild? row12134Orientation.signs box12134_7_gram162_right 0 0 3 10 (-44346197587930) false = box12134_7_gram166_left := by decide +kernel

private def box12134_7_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram162_right 0 0 3 10 (-44346197587930) true).map Grid.toRows)
private def box12134_7_gram166_right : Option (Grid 12) := box12134_7_gram166_rightRows.map Grid.ofRows
private theorem box12134_7_gram166_right_eq : splitChild? row12134Orientation.signs box12134_7_gram162_right 0 0 3 10 (-44346197587930) true = box12134_7_gram166_right := by decide +kernel

private theorem box12134_7_gram167_run : box12134_7_gram166_left.bind (run row12134Orientation.signs 0 0x0) = box12134_7_gram166_left :=
  run_from_zero row12134Orientation.signs 0 box12134_7_gram166_left

private def box12134_7_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram166_left 0 0 9 10 (90745389818228) false).map Grid.toRows)
private def box12134_7_gram167_left : Option (Grid 12) := box12134_7_gram167_leftRows.map Grid.ofRows
private theorem box12134_7_gram167_left_eq : splitChild? row12134Orientation.signs box12134_7_gram166_left 0 0 9 10 (90745389818228) false = box12134_7_gram167_left := by decide +kernel

private def box12134_7_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram166_left 0 0 9 10 (90745389818228) true).map Grid.toRows)
private def box12134_7_gram167_right : Option (Grid 12) := box12134_7_gram167_rightRows.map Grid.ofRows
private theorem box12134_7_gram167_right_eq : splitChild? row12134Orientation.signs box12134_7_gram166_left 0 0 9 10 (90745389818228) true = box12134_7_gram167_right := by decide +kernel

private def box12134_7_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram167_left.bind (run row12134Orientation.signs 12 0x304143bab3a9b3a7b794b39497a39783b4a943a987a3a893))).map Grid.toRows)
private def box12134_7_gram168_run0 : Option (Grid 12) := box12134_7_gram168_run0Rows.map Grid.ofRows
private theorem box12134_7_gram168_run0_eq : (box12134_7_gram167_left.bind (run row12134Orientation.signs 12 0x304143bab3a9b3a7b794b39497a39783b4a943a987a3a893)) = box12134_7_gram168_run0 := by decide +kernel

private theorem box12134_7_gram168_run : box12134_7_gram167_left.bind (run row12134Orientation.signs 12 0x304143bab3a9b3a7b794b39497a39783b4a943a987a3a893) = box12134_7_gram168_run0 :=
  box12134_7_gram168_run0_eq

def box12134_7_gram168 : Tree 12 := .close 12 0x304143bab3a9b3a7b794b39497a39783b4a943a987a3a893
private theorem box12134_7_gram168_checked : box12134_7_gram168.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram167_left = true :=
  Tree.checkToFrom_close_eq box12134_7_gram168_run (by decide +kernel)

private def box12134_7_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram167_right.bind (run row12134Orientation.signs 7 0x304143bab3a9b3a7b394b4a943a9))).map Grid.toRows)
private def box12134_7_gram169_run0 : Option (Grid 12) := box12134_7_gram169_run0Rows.map Grid.ofRows
private theorem box12134_7_gram169_run0_eq : (box12134_7_gram167_right.bind (run row12134Orientation.signs 7 0x304143bab3a9b3a7b394b4a943a9)) = box12134_7_gram169_run0 := by decide +kernel

private theorem box12134_7_gram169_run : box12134_7_gram167_right.bind (run row12134Orientation.signs 7 0x304143bab3a9b3a7b394b4a943a9) = box12134_7_gram169_run0 :=
  box12134_7_gram169_run0_eq

def box12134_7_gram169 : Tree 12 := .close 7 0x304143bab3a9b3a7b394b4a943a9
private theorem box12134_7_gram169_checked : box12134_7_gram169.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram167_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram169_run (by decide +kernel)

def box12134_7_gram167 : Tree 12 := .split 0 0x0 9 10 (90745389818228) box12134_7_gram168 box12134_7_gram169
private theorem box12134_7_gram167_checked : box12134_7_gram167.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram166_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram167_run box12134_7_gram167_left_eq box12134_7_gram167_right_eq box12134_7_gram168_checked box12134_7_gram169_checked

private def box12134_7_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram166_right.bind (run row12134Orientation.signs 12 0x304143a993a4a9434310403143a943919174978397a387a3))).map Grid.toRows)
private def box12134_7_gram170_run0 : Option (Grid 12) := box12134_7_gram170_run0Rows.map Grid.ofRows
private theorem box12134_7_gram170_run0_eq : (box12134_7_gram166_right.bind (run row12134Orientation.signs 12 0x304143a993a4a9434310403143a943919174978397a387a3)) = box12134_7_gram170_run0 := by decide +kernel

private theorem box12134_7_gram170_run : box12134_7_gram166_right.bind (run row12134Orientation.signs 12 0x304143a993a4a9434310403143a943919174978397a387a3) = box12134_7_gram170_run0 :=
  box12134_7_gram170_run0_eq

def box12134_7_gram170 : Tree 12 := .close 12 0x304143a993a4a9434310403143a943919174978397a387a3
private theorem box12134_7_gram170_checked : box12134_7_gram170.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram166_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram170_run (by decide +kernel)

def box12134_7_gram166 : Tree 12 := .split 0 0x0 3 10 (-44346197587930) box12134_7_gram167 box12134_7_gram170
private theorem box12134_7_gram166_checked : box12134_7_gram166.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram162_right = true :=
  Tree.checkToFrom_split_eq box12134_7_gram166_run box12134_7_gram166_left_eq box12134_7_gram166_right_eq box12134_7_gram167_checked box12134_7_gram170_checked

def box12134_7_gram162 : Tree 12 := .split 1 0xb4a9 3 9 (137144582048527) box12134_7_gram163 box12134_7_gram166
private theorem box12134_7_gram162_checked : box12134_7_gram162.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram160_right = true :=
  Tree.checkToFrom_split_eq box12134_7_gram162_run box12134_7_gram162_left_eq box12134_7_gram162_right_eq box12134_7_gram163_checked box12134_7_gram166_checked

def box12134_7_gram160 : Tree 12 := .split 0 0x0 9 10 (67545793703079) box12134_7_gram161 box12134_7_gram162
private theorem box12134_7_gram160_checked : box12134_7_gram160.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram140_right = true :=
  Tree.checkToFrom_split_eq box12134_7_gram160_run box12134_7_gram160_left_eq box12134_7_gram160_right_eq box12134_7_gram161_checked box12134_7_gram162_checked

def box12134_7_gram140 : Tree 12 := .split 0 0x0 3 10 (-67545793703079) box12134_7_gram141 box12134_7_gram160
private theorem box12134_7_gram140_checked : box12134_7_gram140.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram139_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram140_run box12134_7_gram140_left_eq box12134_7_gram140_right_eq box12134_7_gram141_checked box12134_7_gram160_checked

private theorem box12134_7_gram171_run : box12134_7_gram139_right.bind (run row12134Orientation.signs 0 0x0) = box12134_7_gram139_right :=
  run_from_zero row12134Orientation.signs 0 box12134_7_gram139_right

private def box12134_7_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram139_right 0 0 3 10 (-67545793703079) false).map Grid.toRows)
private def box12134_7_gram171_left : Option (Grid 12) := box12134_7_gram171_leftRows.map Grid.ofRows
private theorem box12134_7_gram171_left_eq : splitChild? row12134Orientation.signs box12134_7_gram139_right 0 0 3 10 (-67545793703079) false = box12134_7_gram171_left := by decide +kernel

private def box12134_7_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram139_right 0 0 3 10 (-67545793703079) true).map Grid.toRows)
private def box12134_7_gram171_right : Option (Grid 12) := box12134_7_gram171_rightRows.map Grid.ofRows
private theorem box12134_7_gram171_right_eq : splitChild? row12134Orientation.signs box12134_7_gram139_right 0 0 3 10 (-67545793703079) true = box12134_7_gram171_right := by decide +kernel

private theorem box12134_7_gram172_run : box12134_7_gram171_left.bind (run row12134Orientation.signs 0 0x0) = box12134_7_gram171_left :=
  run_from_zero row12134Orientation.signs 0 box12134_7_gram171_left

private def box12134_7_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram171_left 0 0 9 10 (67545793703079) false).map Grid.toRows)
private def box12134_7_gram172_left : Option (Grid 12) := box12134_7_gram172_leftRows.map Grid.ofRows
private theorem box12134_7_gram172_left_eq : splitChild? row12134Orientation.signs box12134_7_gram171_left 0 0 9 10 (67545793703079) false = box12134_7_gram172_left := by decide +kernel

private def box12134_7_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram171_left 0 0 9 10 (67545793703079) true).map Grid.toRows)
private def box12134_7_gram172_right : Option (Grid 12) := box12134_7_gram172_rightRows.map Grid.ofRows
private theorem box12134_7_gram172_right_eq : splitChild? row12134Orientation.signs box12134_7_gram171_left 0 0 9 10 (67545793703079) true = box12134_7_gram172_right := by decide +kernel

private def box12134_7_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram172_left.bind (run row12134Orientation.signs 9 0x84b9b8a9b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_7_gram173_run0 : Option (Grid 12) := box12134_7_gram173_run0Rows.map Grid.ofRows
private theorem box12134_7_gram173_run0_eq : (box12134_7_gram172_left.bind (run row12134Orientation.signs 9 0x84b9b8a9b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_7_gram173_run0 := by decide +kernel

private theorem box12134_7_gram173_run : box12134_7_gram172_left.bind (run row12134Orientation.signs 9 0x84b9b8a9b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_7_gram173_run0 :=
  box12134_7_gram173_run0_eq

private def box12134_7_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram173_run0 0 0 3 9 (183543774278826) false).map Grid.toRows)
private def box12134_7_gram173_left : Option (Grid 12) := box12134_7_gram173_leftRows.map Grid.ofRows
private theorem box12134_7_gram173_left_eq : splitChild? row12134Orientation.signs box12134_7_gram173_run0 0 0 3 9 (183543774278826) false = box12134_7_gram173_left := by decide +kernel

private def box12134_7_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram173_run0 0 0 3 9 (183543774278826) true).map Grid.toRows)
private def box12134_7_gram173_right : Option (Grid 12) := box12134_7_gram173_rightRows.map Grid.ofRows
private theorem box12134_7_gram173_right_eq : splitChild? row12134Orientation.signs box12134_7_gram173_run0 0 0 3 9 (183543774278826) true = box12134_7_gram173_right := by decide +kernel

private def box12134_7_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram173_left.bind (run row12134Orientation.signs 8 0xa9b4b4a9a9b49031b4a9a9b481939183))).map Grid.toRows)
private def box12134_7_gram174_run0 : Option (Grid 12) := box12134_7_gram174_run0Rows.map Grid.ofRows
private theorem box12134_7_gram174_run0_eq : (box12134_7_gram173_left.bind (run row12134Orientation.signs 8 0xa9b4b4a9a9b49031b4a9a9b481939183)) = box12134_7_gram174_run0 := by decide +kernel

private theorem box12134_7_gram174_run : box12134_7_gram173_left.bind (run row12134Orientation.signs 8 0xa9b4b4a9a9b49031b4a9a9b481939183) = box12134_7_gram174_run0 :=
  box12134_7_gram174_run0_eq

private def box12134_7_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram174_run0 0 0 3 10 (-90745389818229) false).map Grid.toRows)
private def box12134_7_gram174_left : Option (Grid 12) := box12134_7_gram174_leftRows.map Grid.ofRows
private theorem box12134_7_gram174_left_eq : splitChild? row12134Orientation.signs box12134_7_gram174_run0 0 0 3 10 (-90745389818229) false = box12134_7_gram174_left := by decide +kernel

private def box12134_7_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram174_run0 0 0 3 10 (-90745389818229) true).map Grid.toRows)
private def box12134_7_gram174_right : Option (Grid 12) := box12134_7_gram174_rightRows.map Grid.ofRows
private theorem box12134_7_gram174_right_eq : splitChild? row12134Orientation.signs box12134_7_gram174_run0 0 0 3 10 (-90745389818229) true = box12134_7_gram174_right := by decide +kernel

private def box12134_7_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram174_left.bind (run row12134Orientation.signs 10 0xa09490a3a073a04390437081403143a987a3a893))).map Grid.toRows)
private def box12134_7_gram175_run0 : Option (Grid 12) := box12134_7_gram175_run0Rows.map Grid.ofRows
private theorem box12134_7_gram175_run0_eq : (box12134_7_gram174_left.bind (run row12134Orientation.signs 10 0xa09490a3a073a04390437081403143a987a3a893)) = box12134_7_gram175_run0 := by decide +kernel

private theorem box12134_7_gram175_run : box12134_7_gram174_left.bind (run row12134Orientation.signs 10 0xa09490a3a073a04390437081403143a987a3a893) = box12134_7_gram175_run0 :=
  box12134_7_gram175_run0_eq

def box12134_7_gram175 : Tree 12 := .close 10 0xa09490a3a073a04390437081403143a987a3a893
private theorem box12134_7_gram175_checked : box12134_7_gram175.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram174_left = true :=
  Tree.checkToFrom_close_eq box12134_7_gram175_run (by decide +kernel)

private def box12134_7_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram174_right.bind (run row12134Orientation.signs 15 0x30a7a09790a4a094709497a390a39783a073a0437081403143a987a3a893))).map Grid.toRows)
private def box12134_7_gram176_run0 : Option (Grid 12) := box12134_7_gram176_run0Rows.map Grid.ofRows
private theorem box12134_7_gram176_run0_eq : (box12134_7_gram174_right.bind (run row12134Orientation.signs 15 0x30a7a09790a4a094709497a390a39783a073a0437081403143a987a3a893)) = box12134_7_gram176_run0 := by decide +kernel

private theorem box12134_7_gram176_run : box12134_7_gram174_right.bind (run row12134Orientation.signs 15 0x30a7a09790a4a094709497a390a39783a073a0437081403143a987a3a893) = box12134_7_gram176_run0 :=
  box12134_7_gram176_run0_eq

def box12134_7_gram176 : Tree 12 := .close 15 0x30a7a09790a4a094709497a390a39783a073a0437081403143a987a3a893
private theorem box12134_7_gram176_checked : box12134_7_gram176.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram174_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram176_run (by decide +kernel)

def box12134_7_gram174 : Tree 12 := .split 8 0xa9b4b4a9a9b49031b4a9a9b481939183 3 10 (-90745389818229) box12134_7_gram175 box12134_7_gram176
private theorem box12134_7_gram174_checked : box12134_7_gram174.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram173_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram174_run box12134_7_gram174_left_eq box12134_7_gram174_right_eq box12134_7_gram175_checked box12134_7_gram176_checked

private def box12134_7_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram173_right.bind (run row12134Orientation.signs 26 0x91a7a197a1949174978387418490a9b490a44081849090a490a3a093a0737081974190314031b4a943a94398a9b4819397839183))).map Grid.toRows)
private def box12134_7_gram177_run0 : Option (Grid 12) := box12134_7_gram177_run0Rows.map Grid.ofRows
private theorem box12134_7_gram177_run0_eq : (box12134_7_gram173_right.bind (run row12134Orientation.signs 26 0x91a7a197a1949174978387418490a9b490a44081849090a490a3a093a0737081974190314031b4a943a94398a9b4819397839183)) = box12134_7_gram177_run0 := by decide +kernel

private theorem box12134_7_gram177_run : box12134_7_gram173_right.bind (run row12134Orientation.signs 26 0x91a7a197a1949174978387418490a9b490a44081849090a490a3a093a0737081974190314031b4a943a94398a9b4819397839183) = box12134_7_gram177_run0 :=
  box12134_7_gram177_run0_eq

def box12134_7_gram177 : Tree 12 := .close 26 0x91a7a197a1949174978387418490a9b490a44081849090a490a3a093a0737081974190314031b4a943a94398a9b4819397839183
private theorem box12134_7_gram177_checked : box12134_7_gram177.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram173_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram177_run (by decide +kernel)

def box12134_7_gram173 : Tree 12 := .split 9 0x84b9b8a9b4a9a9b4b4a9a9b4b4a9a9b4b4a9 3 9 (183543774278826) box12134_7_gram174 box12134_7_gram177
private theorem box12134_7_gram173_checked : box12134_7_gram173.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram172_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram173_run box12134_7_gram173_left_eq box12134_7_gram173_right_eq box12134_7_gram174_checked box12134_7_gram177_checked

private def box12134_7_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram172_right.bind (run row12134Orientation.signs 2 0x84b9b4a9))).map Grid.toRows)
private def box12134_7_gram178_run0 : Option (Grid 12) := box12134_7_gram178_run0Rows.map Grid.ofRows
private theorem box12134_7_gram178_run0_eq : (box12134_7_gram172_right.bind (run row12134Orientation.signs 2 0x84b9b4a9)) = box12134_7_gram178_run0 := by decide +kernel

private theorem box12134_7_gram178_run : box12134_7_gram172_right.bind (run row12134Orientation.signs 2 0x84b9b4a9) = box12134_7_gram178_run0 :=
  box12134_7_gram178_run0_eq

private def box12134_7_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram178_run0 0 0 3 9 (183543774278826) false).map Grid.toRows)
private def box12134_7_gram178_left : Option (Grid 12) := box12134_7_gram178_leftRows.map Grid.ofRows
private theorem box12134_7_gram178_left_eq : splitChild? row12134Orientation.signs box12134_7_gram178_run0 0 0 3 9 (183543774278826) false = box12134_7_gram178_left := by decide +kernel

private def box12134_7_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram178_run0 0 0 3 9 (183543774278826) true).map Grid.toRows)
private def box12134_7_gram178_right : Option (Grid 12) := box12134_7_gram178_rightRows.map Grid.ofRows
private theorem box12134_7_gram178_right_eq : splitChild? row12134Orientation.signs box12134_7_gram178_run0 0 0 3 9 (183543774278826) true = box12134_7_gram178_right := by decide +kernel

private def box12134_7_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram178_left.bind (run row12134Orientation.signs 2 0x81939183))).map Grid.toRows)
private def box12134_7_gram179_run0 : Option (Grid 12) := box12134_7_gram179_run0Rows.map Grid.ofRows
private theorem box12134_7_gram179_run0_eq : (box12134_7_gram178_left.bind (run row12134Orientation.signs 2 0x81939183)) = box12134_7_gram179_run0 := by decide +kernel

private theorem box12134_7_gram179_run : box12134_7_gram178_left.bind (run row12134Orientation.signs 2 0x81939183) = box12134_7_gram179_run0 :=
  box12134_7_gram179_run0_eq

private def box12134_7_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram179_run0 0 0 3 10 (-90745389818229) false).map Grid.toRows)
private def box12134_7_gram179_left : Option (Grid 12) := box12134_7_gram179_leftRows.map Grid.ofRows
private theorem box12134_7_gram179_left_eq : splitChild? row12134Orientation.signs box12134_7_gram179_run0 0 0 3 10 (-90745389818229) false = box12134_7_gram179_left := by decide +kernel

private def box12134_7_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram179_run0 0 0 3 10 (-90745389818229) true).map Grid.toRows)
private def box12134_7_gram179_right : Option (Grid 12) := box12134_7_gram179_rightRows.map Grid.ofRows
private theorem box12134_7_gram179_right_eq : splitChild? row12134Orientation.signs box12134_7_gram179_run0 0 0 3 10 (-90745389818229) true = box12134_7_gram179_right := by decide +kernel

private def box12134_7_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram179_left.bind (run row12134Orientation.signs 11 0x90a490a3a073a043403143987081847143a787a3a893))).map Grid.toRows)
private def box12134_7_gram180_run0 : Option (Grid 12) := box12134_7_gram180_run0Rows.map Grid.ofRows
private theorem box12134_7_gram180_run0_eq : (box12134_7_gram179_left.bind (run row12134Orientation.signs 11 0x90a490a3a073a043403143987081847143a787a3a893)) = box12134_7_gram180_run0 := by decide +kernel

private theorem box12134_7_gram180_run : box12134_7_gram179_left.bind (run row12134Orientation.signs 11 0x90a490a3a073a043403143987081847143a787a3a893) = box12134_7_gram180_run0 :=
  box12134_7_gram180_run0_eq

def box12134_7_gram180 : Tree 12 := .close 11 0x90a490a3a073a043403143987081847143a787a3a893
private theorem box12134_7_gram180_checked : box12134_7_gram180.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram179_left = true :=
  Tree.checkToFrom_close_eq box12134_7_gram180_run (by decide +kernel)

private theorem box12134_7_gram181_run : box12134_7_gram179_right.bind (run row12134Orientation.signs 0 0x0) = box12134_7_gram179_right :=
  run_from_zero row12134Orientation.signs 0 box12134_7_gram179_right

private def box12134_7_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram179_right 0 0 9 10 (90745389818228) false).map Grid.toRows)
private def box12134_7_gram181_left : Option (Grid 12) := box12134_7_gram181_leftRows.map Grid.ofRows
private theorem box12134_7_gram181_left_eq : splitChild? row12134Orientation.signs box12134_7_gram179_right 0 0 9 10 (90745389818228) false = box12134_7_gram181_left := by decide +kernel

private def box12134_7_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram179_right 0 0 9 10 (90745389818228) true).map Grid.toRows)
private def box12134_7_gram181_right : Option (Grid 12) := box12134_7_gram181_rightRows.map Grid.ofRows
private theorem box12134_7_gram181_right_eq : splitChild? row12134Orientation.signs box12134_7_gram179_right 0 0 9 10 (90745389818228) true = box12134_7_gram181_right := by decide +kernel

private def box12134_7_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram181_left.bind (run row12134Orientation.signs 3 0x978387a3a893))).map Grid.toRows)
private def box12134_7_gram182_run0 : Option (Grid 12) := box12134_7_gram182_run0Rows.map Grid.ofRows
private theorem box12134_7_gram182_run0_eq : (box12134_7_gram181_left.bind (run row12134Orientation.signs 3 0x978387a3a893)) = box12134_7_gram182_run0 := by decide +kernel

private theorem box12134_7_gram182_run : box12134_7_gram181_left.bind (run row12134Orientation.signs 3 0x978387a3a893) = box12134_7_gram182_run0 :=
  box12134_7_gram182_run0_eq

private def box12134_7_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram182_run0 0 0 3 10 (-79145591760654) false).map Grid.toRows)
private def box12134_7_gram182_left : Option (Grid 12) := box12134_7_gram182_leftRows.map Grid.ofRows
private theorem box12134_7_gram182_left_eq : splitChild? row12134Orientation.signs box12134_7_gram182_run0 0 0 3 10 (-79145591760654) false = box12134_7_gram182_left := by decide +kernel

private def box12134_7_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram182_run0 0 0 3 10 (-79145591760654) true).map Grid.toRows)
private def box12134_7_gram182_right : Option (Grid 12) := box12134_7_gram182_rightRows.map Grid.ofRows
private theorem box12134_7_gram182_right_eq : splitChild? row12134Orientation.signs box12134_7_gram182_run0 0 0 3 10 (-79145591760654) true = box12134_7_gram182_right := by decide +kernel

private def box12134_7_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram182_left.bind (run row12134Orientation.signs 4 0x91a3a197917497a3))).map Grid.toRows)
private def box12134_7_gram183_run0 : Option (Grid 12) := box12134_7_gram183_run0Rows.map Grid.ofRows
private theorem box12134_7_gram183_run0_eq : (box12134_7_gram182_left.bind (run row12134Orientation.signs 4 0x91a3a197917497a3)) = box12134_7_gram183_run0 := by decide +kernel

private theorem box12134_7_gram183_run : box12134_7_gram182_left.bind (run row12134Orientation.signs 4 0x91a3a197917497a3) = box12134_7_gram183_run0 :=
  box12134_7_gram183_run0_eq

def box12134_7_gram183 : Tree 12 := .close 4 0x91a3a197917497a3
private theorem box12134_7_gram183_checked : box12134_7_gram183.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram182_left = true :=
  Tree.checkToFrom_close_eq box12134_7_gram183_run (by decide +kernel)

private def box12134_7_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram182_right.bind (run row12134Orientation.signs 5 0x91a7a1949173917497a3))).map Grid.toRows)
private def box12134_7_gram184_run0 : Option (Grid 12) := box12134_7_gram184_run0Rows.map Grid.ofRows
private theorem box12134_7_gram184_run0_eq : (box12134_7_gram182_right.bind (run row12134Orientation.signs 5 0x91a7a1949173917497a3)) = box12134_7_gram184_run0 := by decide +kernel

private theorem box12134_7_gram184_run : box12134_7_gram182_right.bind (run row12134Orientation.signs 5 0x91a7a1949173917497a3) = box12134_7_gram184_run0 :=
  box12134_7_gram184_run0_eq

def box12134_7_gram184 : Tree 12 := .close 5 0x91a7a1949173917497a3
private theorem box12134_7_gram184_checked : box12134_7_gram184.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram182_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram184_run (by decide +kernel)

def box12134_7_gram182 : Tree 12 := .split 3 0x978387a3a893 3 10 (-79145591760654) box12134_7_gram183 box12134_7_gram184
private theorem box12134_7_gram182_checked : box12134_7_gram182.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram181_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram182_run box12134_7_gram182_left_eq box12134_7_gram182_right_eq box12134_7_gram183_checked box12134_7_gram184_checked

private def box12134_7_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram181_right.bind (run row12134Orientation.signs 18 0xa094a0414031439890a490a3a073708140818471403184b9b8a9b4a943a9a19487a3a893))).map Grid.toRows)
private def box12134_7_gram185_run0 : Option (Grid 12) := box12134_7_gram185_run0Rows.map Grid.ofRows
private theorem box12134_7_gram185_run0_eq : (box12134_7_gram181_right.bind (run row12134Orientation.signs 18 0xa094a0414031439890a490a3a073708140818471403184b9b8a9b4a943a9a19487a3a893)) = box12134_7_gram185_run0 := by decide +kernel

private theorem box12134_7_gram185_run : box12134_7_gram181_right.bind (run row12134Orientation.signs 18 0xa094a0414031439890a490a3a073708140818471403184b9b8a9b4a943a9a19487a3a893) = box12134_7_gram185_run0 :=
  box12134_7_gram185_run0_eq

def box12134_7_gram185 : Tree 12 := .close 18 0xa094a0414031439890a490a3a073708140818471403184b9b8a9b4a943a9a19487a3a893
private theorem box12134_7_gram185_checked : box12134_7_gram185.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram181_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram185_run (by decide +kernel)

def box12134_7_gram181 : Tree 12 := .split 0 0x0 9 10 (90745389818228) box12134_7_gram182 box12134_7_gram185
private theorem box12134_7_gram181_checked : box12134_7_gram181.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram179_right = true :=
  Tree.checkToFrom_split_eq box12134_7_gram181_run box12134_7_gram181_left_eq box12134_7_gram181_right_eq box12134_7_gram182_checked box12134_7_gram185_checked

def box12134_7_gram179 : Tree 12 := .split 2 0x81939183 3 10 (-90745389818229) box12134_7_gram180 box12134_7_gram181
private theorem box12134_7_gram179_checked : box12134_7_gram179.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram178_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram179_run box12134_7_gram179_left_eq box12134_7_gram179_right_eq box12134_7_gram180_checked box12134_7_gram181_checked

private def box12134_7_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram178_right.bind (run row12134Orientation.signs 32 0x90a48493a09340314310439890a484934031431043988493403143104398849340314310439884934031439884934310439884934031431040314310403143104031431090a3a073708187314031439881939183))).map Grid.toRows)
private def box12134_7_gram186_run0 : Option (Grid 12) := box12134_7_gram186_run0Rows.map Grid.ofRows
private theorem box12134_7_gram186_run0_eq : (box12134_7_gram178_right.bind (run row12134Orientation.signs 32 0x90a48493a09340314310439890a484934031431043988493403143104398849340314310439884934031439884934310439884934031431040314310403143104031431090a3a073708187314031439881939183)) = box12134_7_gram186_run0 := by decide +kernel

private def box12134_7_gram186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram186_run0.bind (run row12134Orientation.signs 10 0x90a48493a09340314310439890a4849340314310))).map Grid.toRows)
private def box12134_7_gram186_run32 : Option (Grid 12) := box12134_7_gram186_run32Rows.map Grid.ofRows
private theorem box12134_7_gram186_run32_eq : (box12134_7_gram186_run0.bind (run row12134Orientation.signs 10 0x90a48493a09340314310439890a4849340314310)) = box12134_7_gram186_run32 := by decide +kernel

private theorem box12134_7_gram186_run : box12134_7_gram178_right.bind (run row12134Orientation.signs 42 0x90a48493a09340314310439890a484934031431043988493403143104398849340314310439884934031439884934310439884934031431040314310403143104031431090a3a073708187314031439881939183) = box12134_7_gram186_run32 :=
  run_from_eq row12134Orientation.signs 32 10 0x90a48493a09340314310439890a484934031431043988493403143104398849340314310439884934031439884934310439884934031431040314310403143104031431090a3a073708187314031439881939183 box12134_7_gram186_run0_eq (box12134_7_gram186_run32_eq)

private def box12134_7_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram186_run32 0 0 3 10 (-90745389818229) false).map Grid.toRows)
private def box12134_7_gram186_left : Option (Grid 12) := box12134_7_gram186_leftRows.map Grid.ofRows
private theorem box12134_7_gram186_left_eq : splitChild? row12134Orientation.signs box12134_7_gram186_run32 0 0 3 10 (-90745389818229) false = box12134_7_gram186_left := by decide +kernel

private def box12134_7_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram186_run32 0 0 3 10 (-90745389818229) true).map Grid.toRows)
private def box12134_7_gram186_right : Option (Grid 12) := box12134_7_gram186_rightRows.map Grid.ofRows
private theorem box12134_7_gram186_right_eq : splitChild? row12134Orientation.signs box12134_7_gram186_run32 0 0 3 10 (-90745389818229) true = box12134_7_gram186_right := by decide +kernel

private def box12134_7_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram186_left.bind (run row12134Orientation.signs 11 0xa983a8738741849090a487a390a3a893a07340818490))).map Grid.toRows)
private def box12134_7_gram187_run0 : Option (Grid 12) := box12134_7_gram187_run0Rows.map Grid.ofRows
private theorem box12134_7_gram187_run0_eq : (box12134_7_gram186_left.bind (run row12134Orientation.signs 11 0xa983a8738741849090a487a390a3a893a07340818490)) = box12134_7_gram187_run0 := by decide +kernel

private theorem box12134_7_gram187_run : box12134_7_gram186_left.bind (run row12134Orientation.signs 11 0xa983a8738741849090a487a390a3a893a07340818490) = box12134_7_gram187_run0 :=
  box12134_7_gram187_run0_eq

def box12134_7_gram187 : Tree 12 := .close 11 0xa983a8738741849090a487a390a3a893a07340818490
private theorem box12134_7_gram187_checked : box12134_7_gram187.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram186_left = true :=
  Tree.checkToFrom_close_eq box12134_7_gram187_run (by decide +kernel)

private def box12134_7_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram186_right.bind (run row12134Orientation.signs 13 0xa91090a4a194a0949174a093978340818741849090a490a3a073))).map Grid.toRows)
private def box12134_7_gram188_run0 : Option (Grid 12) := box12134_7_gram188_run0Rows.map Grid.ofRows
private theorem box12134_7_gram188_run0_eq : (box12134_7_gram186_right.bind (run row12134Orientation.signs 13 0xa91090a4a194a0949174a093978340818741849090a490a3a073)) = box12134_7_gram188_run0 := by decide +kernel

private theorem box12134_7_gram188_run : box12134_7_gram186_right.bind (run row12134Orientation.signs 13 0xa91090a4a194a0949174a093978340818741849090a490a3a073) = box12134_7_gram188_run0 :=
  box12134_7_gram188_run0_eq

def box12134_7_gram188 : Tree 12 := .close 13 0xa91090a4a194a0949174a093978340818741849090a490a3a073
private theorem box12134_7_gram188_checked : box12134_7_gram188.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram186_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram188_run (by decide +kernel)

def box12134_7_gram186 : Tree 12 := .split 42 0x90a48493a09340314310439890a484934031431043988493403143104398849340314310439884934031439884934310439884934031431040314310403143104031431090a3a073708187314031439881939183 3 10 (-90745389818229) box12134_7_gram187 box12134_7_gram188
private theorem box12134_7_gram186_checked : box12134_7_gram186.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram178_right = true :=
  Tree.checkToFrom_split_eq box12134_7_gram186_run box12134_7_gram186_left_eq box12134_7_gram186_right_eq box12134_7_gram187_checked box12134_7_gram188_checked

def box12134_7_gram178 : Tree 12 := .split 2 0x84b9b4a9 3 9 (183543774278826) box12134_7_gram179 box12134_7_gram186
private theorem box12134_7_gram178_checked : box12134_7_gram178.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram172_right = true :=
  Tree.checkToFrom_split_eq box12134_7_gram178_run box12134_7_gram178_left_eq box12134_7_gram178_right_eq box12134_7_gram179_checked box12134_7_gram186_checked

def box12134_7_gram172 : Tree 12 := .split 0 0x0 9 10 (67545793703079) box12134_7_gram173 box12134_7_gram178
private theorem box12134_7_gram172_checked : box12134_7_gram172.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram171_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram172_run box12134_7_gram172_left_eq box12134_7_gram172_right_eq box12134_7_gram173_checked box12134_7_gram178_checked

private theorem box12134_7_gram189_run : box12134_7_gram171_right.bind (run row12134Orientation.signs 0 0x0) = box12134_7_gram171_right :=
  run_from_zero row12134Orientation.signs 0 box12134_7_gram171_right

private def box12134_7_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram171_right 0 0 9 10 (67545793703079) false).map Grid.toRows)
private def box12134_7_gram189_left : Option (Grid 12) := box12134_7_gram189_leftRows.map Grid.ofRows
private theorem box12134_7_gram189_left_eq : splitChild? row12134Orientation.signs box12134_7_gram171_right 0 0 9 10 (67545793703079) false = box12134_7_gram189_left := by decide +kernel

private def box12134_7_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram171_right 0 0 9 10 (67545793703079) true).map Grid.toRows)
private def box12134_7_gram189_right : Option (Grid 12) := box12134_7_gram189_rightRows.map Grid.ofRows
private theorem box12134_7_gram189_right_eq : splitChild? row12134Orientation.signs box12134_7_gram171_right 0 0 9 10 (67545793703079) true = box12134_7_gram189_right := by decide +kernel

private def box12134_7_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram189_left.bind (run row12134Orientation.signs 12 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a997a487a3a893))).map Grid.toRows)
private def box12134_7_gram190_run0 : Option (Grid 12) := box12134_7_gram190_run0Rows.map Grid.ofRows
private theorem box12134_7_gram190_run0_eq : (box12134_7_gram189_left.bind (run row12134Orientation.signs 12 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a997a487a3a893)) = box12134_7_gram190_run0 := by decide +kernel

private theorem box12134_7_gram190_run : box12134_7_gram189_left.bind (run row12134Orientation.signs 12 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a997a487a3a893) = box12134_7_gram190_run0 :=
  box12134_7_gram190_run0_eq

private def box12134_7_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram190_run0 0 0 3 9 (183543774278826) false).map Grid.toRows)
private def box12134_7_gram190_left : Option (Grid 12) := box12134_7_gram190_leftRows.map Grid.ofRows
private theorem box12134_7_gram190_left_eq : splitChild? row12134Orientation.signs box12134_7_gram190_run0 0 0 3 9 (183543774278826) false = box12134_7_gram190_left := by decide +kernel

private def box12134_7_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram190_run0 0 0 3 9 (183543774278826) true).map Grid.toRows)
private def box12134_7_gram190_right : Option (Grid 12) := box12134_7_gram190_rightRows.map Grid.ofRows
private theorem box12134_7_gram190_right_eq : splitChild? row12134Orientation.signs box12134_7_gram190_run0 0 0 3 9 (183543774278826) true = box12134_7_gram190_right := by decide +kernel

private def box12134_7_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram190_left.bind (run row12134Orientation.signs 6 0x304143a94391917497839183))).map Grid.toRows)
private def box12134_7_gram191_run0 : Option (Grid 12) := box12134_7_gram191_run0Rows.map Grid.ofRows
private theorem box12134_7_gram191_run0_eq : (box12134_7_gram190_left.bind (run row12134Orientation.signs 6 0x304143a94391917497839183)) = box12134_7_gram191_run0 := by decide +kernel

private theorem box12134_7_gram191_run : box12134_7_gram190_left.bind (run row12134Orientation.signs 6 0x304143a94391917497839183) = box12134_7_gram191_run0 :=
  box12134_7_gram191_run0_eq

def box12134_7_gram191 : Tree 12 := .close 6 0x304143a94391917497839183
private theorem box12134_7_gram191_checked : box12134_7_gram191.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram190_left = true :=
  Tree.checkToFrom_close_eq box12134_7_gram191_run (by decide +kernel)

private def box12134_7_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram190_right.bind (run row12134Orientation.signs 16 0x978397a18791a1b971a991a7a197b194a194917497839741a9b487a3a8939183))).map Grid.toRows)
private def box12134_7_gram192_run0 : Option (Grid 12) := box12134_7_gram192_run0Rows.map Grid.ofRows
private theorem box12134_7_gram192_run0_eq : (box12134_7_gram190_right.bind (run row12134Orientation.signs 16 0x978397a18791a1b971a991a7a197b194a194917497839741a9b487a3a8939183)) = box12134_7_gram192_run0 := by decide +kernel

private theorem box12134_7_gram192_run : box12134_7_gram190_right.bind (run row12134Orientation.signs 16 0x978397a18791a1b971a991a7a197b194a194917497839741a9b487a3a8939183) = box12134_7_gram192_run0 :=
  box12134_7_gram192_run0_eq

def box12134_7_gram192 : Tree 12 := .close 16 0x978397a18791a1b971a991a7a197b194a194917497839741a9b487a3a8939183
private theorem box12134_7_gram192_checked : box12134_7_gram192.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram190_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram192_run (by decide +kernel)

def box12134_7_gram190 : Tree 12 := .split 12 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a997a487a3a893 3 9 (183543774278826) box12134_7_gram191 box12134_7_gram192
private theorem box12134_7_gram190_checked : box12134_7_gram190.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram189_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram190_run box12134_7_gram190_left_eq box12134_7_gram190_right_eq box12134_7_gram191_checked box12134_7_gram192_checked

private def box12134_7_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram189_right.bind (run row12134Orientation.signs 2 0x84b9b4a9))).map Grid.toRows)
private def box12134_7_gram193_run0 : Option (Grid 12) := box12134_7_gram193_run0Rows.map Grid.ofRows
private theorem box12134_7_gram193_run0_eq : (box12134_7_gram189_right.bind (run row12134Orientation.signs 2 0x84b9b4a9)) = box12134_7_gram193_run0 := by decide +kernel

private theorem box12134_7_gram193_run : box12134_7_gram189_right.bind (run row12134Orientation.signs 2 0x84b9b4a9) = box12134_7_gram193_run0 :=
  box12134_7_gram193_run0_eq

private def box12134_7_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram193_run0 0 0 3 9 (183543774278826) false).map Grid.toRows)
private def box12134_7_gram193_left : Option (Grid 12) := box12134_7_gram193_leftRows.map Grid.ofRows
private theorem box12134_7_gram193_left_eq : splitChild? row12134Orientation.signs box12134_7_gram193_run0 0 0 3 9 (183543774278826) false = box12134_7_gram193_left := by decide +kernel

private def box12134_7_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram193_run0 0 0 3 9 (183543774278826) true).map Grid.toRows)
private def box12134_7_gram193_right : Option (Grid 12) := box12134_7_gram193_rightRows.map Grid.ofRows
private theorem box12134_7_gram193_right_eq : splitChild? row12134Orientation.signs box12134_7_gram193_run0 0 0 3 9 (183543774278826) true = box12134_7_gram193_right := by decide +kernel

private def box12134_7_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram193_left.bind (run row12134Orientation.signs 2 0x81939183))).map Grid.toRows)
private def box12134_7_gram194_run0 : Option (Grid 12) := box12134_7_gram194_run0Rows.map Grid.ofRows
private theorem box12134_7_gram194_run0_eq : (box12134_7_gram193_left.bind (run row12134Orientation.signs 2 0x81939183)) = box12134_7_gram194_run0 := by decide +kernel

private theorem box12134_7_gram194_run : box12134_7_gram193_left.bind (run row12134Orientation.signs 2 0x81939183) = box12134_7_gram194_run0 :=
  box12134_7_gram194_run0_eq

private def box12134_7_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram194_run0 0 0 3 10 (-44346197587930) false).map Grid.toRows)
private def box12134_7_gram194_left : Option (Grid 12) := box12134_7_gram194_leftRows.map Grid.ofRows
private theorem box12134_7_gram194_left_eq : splitChild? row12134Orientation.signs box12134_7_gram194_run0 0 0 3 10 (-44346197587930) false = box12134_7_gram194_left := by decide +kernel

private def box12134_7_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram194_run0 0 0 3 10 (-44346197587930) true).map Grid.toRows)
private def box12134_7_gram194_right : Option (Grid 12) := box12134_7_gram194_rightRows.map Grid.ofRows
private theorem box12134_7_gram194_right_eq : splitChild? row12134Orientation.signs box12134_7_gram194_run0 0 0 3 10 (-44346197587930) true = box12134_7_gram194_right := by decide +kernel

private theorem box12134_7_gram195_run : box12134_7_gram194_left.bind (run row12134Orientation.signs 0 0x0) = box12134_7_gram194_left :=
  run_from_zero row12134Orientation.signs 0 box12134_7_gram194_left

private def box12134_7_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram194_left 0 0 9 10 (90745389818228) false).map Grid.toRows)
private def box12134_7_gram195_left : Option (Grid 12) := box12134_7_gram195_leftRows.map Grid.ofRows
private theorem box12134_7_gram195_left_eq : splitChild? row12134Orientation.signs box12134_7_gram194_left 0 0 9 10 (90745389818228) false = box12134_7_gram195_left := by decide +kernel

private def box12134_7_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram194_left 0 0 9 10 (90745389818228) true).map Grid.toRows)
private def box12134_7_gram195_right : Option (Grid 12) := box12134_7_gram195_rightRows.map Grid.ofRows
private theorem box12134_7_gram195_right_eq : splitChild? row12134Orientation.signs box12134_7_gram194_left 0 0 9 10 (90745389818228) true = box12134_7_gram195_right := by decide +kernel

private def box12134_7_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram195_left.bind (run row12134Orientation.signs 22 0xa09490a3904140314310a07370814031819343914310917497a397834081403184b9b8a9b4a943a987a3a893))).map Grid.toRows)
private def box12134_7_gram196_run0 : Option (Grid 12) := box12134_7_gram196_run0Rows.map Grid.ofRows
private theorem box12134_7_gram196_run0_eq : (box12134_7_gram195_left.bind (run row12134Orientation.signs 22 0xa09490a3904140314310a07370814031819343914310917497a397834081403184b9b8a9b4a943a987a3a893)) = box12134_7_gram196_run0 := by decide +kernel

private theorem box12134_7_gram196_run : box12134_7_gram195_left.bind (run row12134Orientation.signs 22 0xa09490a3904140314310a07370814031819343914310917497a397834081403184b9b8a9b4a943a987a3a893) = box12134_7_gram196_run0 :=
  box12134_7_gram196_run0_eq

def box12134_7_gram196 : Tree 12 := .close 22 0xa09490a3904140314310a07370814031819343914310917497a397834081403184b9b8a9b4a943a987a3a893
private theorem box12134_7_gram196_checked : box12134_7_gram196.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram195_left = true :=
  Tree.checkToFrom_close_eq box12134_7_gram196_run (by decide +kernel)

private theorem box12134_7_gram197_run : box12134_7_gram195_right.bind (run row12134Orientation.signs 0 0x0) = box12134_7_gram195_right :=
  run_from_zero row12134Orientation.signs 0 box12134_7_gram195_right

private def box12134_7_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram195_right 0 0 9 10 (102345187875803) false).map Grid.toRows)
private def box12134_7_gram197_left : Option (Grid 12) := box12134_7_gram197_leftRows.map Grid.ofRows
private theorem box12134_7_gram197_left_eq : splitChild? row12134Orientation.signs box12134_7_gram195_right 0 0 9 10 (102345187875803) false = box12134_7_gram197_left := by decide +kernel

private def box12134_7_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram195_right 0 0 9 10 (102345187875803) true).map Grid.toRows)
private def box12134_7_gram197_right : Option (Grid 12) := box12134_7_gram197_rightRows.map Grid.ofRows
private theorem box12134_7_gram197_right_eq : splitChild? row12134Orientation.signs box12134_7_gram195_right 0 0 9 10 (102345187875803) true = box12134_7_gram197_right := by decide +kernel

private def box12134_7_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram197_left.bind (run row12134Orientation.signs 6 0x304143a9439884b9b8a9b4a9))).map Grid.toRows)
private def box12134_7_gram198_run0 : Option (Grid 12) := box12134_7_gram198_run0Rows.map Grid.ofRows
private theorem box12134_7_gram198_run0_eq : (box12134_7_gram197_left.bind (run row12134Orientation.signs 6 0x304143a9439884b9b8a9b4a9)) = box12134_7_gram198_run0 := by decide +kernel

private theorem box12134_7_gram198_run : box12134_7_gram197_left.bind (run row12134Orientation.signs 6 0x304143a9439884b9b8a9b4a9) = box12134_7_gram198_run0 :=
  box12134_7_gram198_run0_eq

def box12134_7_gram198 : Tree 12 := .close 6 0x304143a9439884b9b8a9b4a9
private theorem box12134_7_gram198_checked : box12134_7_gram198.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram197_left = true :=
  Tree.checkToFrom_close_eq box12134_7_gram198_run (by decide +kernel)

private def box12134_7_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram197_right.bind (run row12134Orientation.signs 2 0x304143a9))).map Grid.toRows)
private def box12134_7_gram199_run0 : Option (Grid 12) := box12134_7_gram199_run0Rows.map Grid.ofRows
private theorem box12134_7_gram199_run0_eq : (box12134_7_gram197_right.bind (run row12134Orientation.signs 2 0x304143a9)) = box12134_7_gram199_run0 := by decide +kernel

private theorem box12134_7_gram199_run : box12134_7_gram197_right.bind (run row12134Orientation.signs 2 0x304143a9) = box12134_7_gram199_run0 :=
  box12134_7_gram199_run0_eq

def box12134_7_gram199 : Tree 12 := .close 2 0x304143a9
private theorem box12134_7_gram199_checked : box12134_7_gram199.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram197_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram199_run (by decide +kernel)

def box12134_7_gram197 : Tree 12 := .split 0 0x0 9 10 (102345187875803) box12134_7_gram198 box12134_7_gram199
private theorem box12134_7_gram197_checked : box12134_7_gram197.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram195_right = true :=
  Tree.checkToFrom_split_eq box12134_7_gram197_run box12134_7_gram197_left_eq box12134_7_gram197_right_eq box12134_7_gram198_checked box12134_7_gram199_checked

def box12134_7_gram195 : Tree 12 := .split 0 0x0 9 10 (90745389818228) box12134_7_gram196 box12134_7_gram197
private theorem box12134_7_gram195_checked : box12134_7_gram195.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram194_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram195_run box12134_7_gram195_left_eq box12134_7_gram195_right_eq box12134_7_gram196_checked box12134_7_gram197_checked

private def box12134_7_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram194_right.bind (run row12134Orientation.signs 16 0xa04340314310a094904140314310403143a9a093439190319174978387a3a073))).map Grid.toRows)
private def box12134_7_gram200_run0 : Option (Grid 12) := box12134_7_gram200_run0Rows.map Grid.ofRows
private theorem box12134_7_gram200_run0_eq : (box12134_7_gram194_right.bind (run row12134Orientation.signs 16 0xa04340314310a094904140314310403143a9a093439190319174978387a3a073)) = box12134_7_gram200_run0 := by decide +kernel

private theorem box12134_7_gram200_run : box12134_7_gram194_right.bind (run row12134Orientation.signs 16 0xa04340314310a094904140314310403143a9a093439190319174978387a3a073) = box12134_7_gram200_run0 :=
  box12134_7_gram200_run0_eq

def box12134_7_gram200 : Tree 12 := .close 16 0xa04340314310a094904140314310403143a9a093439190319174978387a3a073
private theorem box12134_7_gram200_checked : box12134_7_gram200.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram194_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram200_run (by decide +kernel)

def box12134_7_gram194 : Tree 12 := .split 2 0x81939183 3 10 (-44346197587930) box12134_7_gram195 box12134_7_gram200
private theorem box12134_7_gram194_checked : box12134_7_gram194.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram193_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram194_run box12134_7_gram194_left_eq box12134_7_gram194_right_eq box12134_7_gram195_checked box12134_7_gram200_checked

private def box12134_7_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram193_right.bind (run row12134Orientation.signs 10 0x4031431040314310708140314398a19481939183))).map Grid.toRows)
private def box12134_7_gram201_run0 : Option (Grid 12) := box12134_7_gram201_run0Rows.map Grid.ofRows
private theorem box12134_7_gram201_run0_eq : (box12134_7_gram193_right.bind (run row12134Orientation.signs 10 0x4031431040314310708140314398a19481939183)) = box12134_7_gram201_run0 := by decide +kernel

private theorem box12134_7_gram201_run : box12134_7_gram193_right.bind (run row12134Orientation.signs 10 0x4031431040314310708140314398a19481939183) = box12134_7_gram201_run0 :=
  box12134_7_gram201_run0_eq

private def box12134_7_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram201_run0 0 0 3 10 (-44346197587930) false).map Grid.toRows)
private def box12134_7_gram201_left : Option (Grid 12) := box12134_7_gram201_leftRows.map Grid.ofRows
private theorem box12134_7_gram201_left_eq : splitChild? row12134Orientation.signs box12134_7_gram201_run0 0 0 3 10 (-44346197587930) false = box12134_7_gram201_left := by decide +kernel

private def box12134_7_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram201_run0 0 0 3 10 (-44346197587930) true).map Grid.toRows)
private def box12134_7_gram201_right : Option (Grid 12) := box12134_7_gram201_rightRows.map Grid.ofRows
private theorem box12134_7_gram201_right_eq : splitChild? row12134Orientation.signs box12134_7_gram201_run0 0 0 3 10 (-44346197587930) true = box12134_7_gram201_right := by decide +kernel

private def box12134_7_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram201_left.bind (run row12134Orientation.signs 18 0x30a1a130a094a0934081849090a4a073708140818741849090a490a3a073a04140314310))).map Grid.toRows)
private def box12134_7_gram202_run0 : Option (Grid 12) := box12134_7_gram202_run0Rows.map Grid.ofRows
private theorem box12134_7_gram202_run0_eq : (box12134_7_gram201_left.bind (run row12134Orientation.signs 18 0x30a1a130a094a0934081849090a4a073708140818741849090a490a3a073a04140314310)) = box12134_7_gram202_run0 := by decide +kernel

private theorem box12134_7_gram202_run : box12134_7_gram201_left.bind (run row12134Orientation.signs 18 0x30a1a130a094a0934081849090a4a073708140818741849090a490a3a073a04140314310) = box12134_7_gram202_run0 :=
  box12134_7_gram202_run0_eq

def box12134_7_gram202 : Tree 12 := .close 18 0x30a1a130a094a0934081849090a4a073708140818741849090a490a3a073a04140314310
private theorem box12134_7_gram202_checked : box12134_7_gram202.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram201_left = true :=
  Tree.checkToFrom_close_eq box12134_7_gram202_run (by decide +kernel)

private def box12134_7_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram201_right.bind (run row12134Orientation.signs 23 0xa073a04370814031a3204310a210a0948193a041903140314310439140314310917497834031431087a3a893a073))).map Grid.toRows)
private def box12134_7_gram203_run0 : Option (Grid 12) := box12134_7_gram203_run0Rows.map Grid.ofRows
private theorem box12134_7_gram203_run0_eq : (box12134_7_gram201_right.bind (run row12134Orientation.signs 23 0xa073a04370814031a3204310a210a0948193a041903140314310439140314310917497834031431087a3a893a073)) = box12134_7_gram203_run0 := by decide +kernel

private theorem box12134_7_gram203_run : box12134_7_gram201_right.bind (run row12134Orientation.signs 23 0xa073a04370814031a3204310a210a0948193a041903140314310439140314310917497834031431087a3a893a073) = box12134_7_gram203_run0 :=
  box12134_7_gram203_run0_eq

def box12134_7_gram203 : Tree 12 := .close 23 0xa073a04370814031a3204310a210a0948193a041903140314310439140314310917497834031431087a3a893a073
private theorem box12134_7_gram203_checked : box12134_7_gram203.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram201_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram203_run (by decide +kernel)

def box12134_7_gram201 : Tree 12 := .split 10 0x4031431040314310708140314398a19481939183 3 10 (-44346197587930) box12134_7_gram202 box12134_7_gram203
private theorem box12134_7_gram201_checked : box12134_7_gram201.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram193_right = true :=
  Tree.checkToFrom_split_eq box12134_7_gram201_run box12134_7_gram201_left_eq box12134_7_gram201_right_eq box12134_7_gram202_checked box12134_7_gram203_checked

def box12134_7_gram193 : Tree 12 := .split 2 0x84b9b4a9 3 9 (183543774278826) box12134_7_gram194 box12134_7_gram201
private theorem box12134_7_gram193_checked : box12134_7_gram193.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram189_right = true :=
  Tree.checkToFrom_split_eq box12134_7_gram193_run box12134_7_gram193_left_eq box12134_7_gram193_right_eq box12134_7_gram194_checked box12134_7_gram201_checked

def box12134_7_gram189 : Tree 12 := .split 0 0x0 9 10 (67545793703079) box12134_7_gram190 box12134_7_gram193
private theorem box12134_7_gram189_checked : box12134_7_gram189.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram171_right = true :=
  Tree.checkToFrom_split_eq box12134_7_gram189_run box12134_7_gram189_left_eq box12134_7_gram189_right_eq box12134_7_gram190_checked box12134_7_gram193_checked

def box12134_7_gram171 : Tree 12 := .split 0 0x0 3 10 (-67545793703079) box12134_7_gram172 box12134_7_gram189
private theorem box12134_7_gram171_checked : box12134_7_gram171.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram139_right = true :=
  Tree.checkToFrom_split_eq box12134_7_gram171_run box12134_7_gram171_left_eq box12134_7_gram171_right_eq box12134_7_gram172_checked box12134_7_gram189_checked

def box12134_7_gram139 : Tree 12 := .split 1 0x97a4 3 9 (160344178163677) box12134_7_gram140 box12134_7_gram171
theorem box12134_7_gram139_checked : box12134_7_gram139.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram138_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram139_run box12134_7_gram139_left_eq box12134_7_gram139_right_eq box12134_7_gram140_checked box12134_7_gram171_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
