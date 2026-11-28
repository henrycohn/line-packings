module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box11.Bounds

/-! # Gram checks for row 30129 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_11_gram136_run : box30129_11_gram0_right.bind (run row30129Orientation.signs 0 0x0) = box30129_11_gram0_right :=
  run_from_zero row30129Orientation.signs 0 box30129_11_gram0_right

private def box30129_11_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram0_right 0 0 4 5 (117116582792476) false).map Grid.toRows)
private def box30129_11_gram136_left : Option (Grid 12) := box30129_11_gram136_leftRows.map Grid.ofRows
private theorem box30129_11_gram136_left_eq : splitChild? row30129Orientation.signs box30129_11_gram0_right 0 0 4 5 (117116582792476) false = box30129_11_gram136_left := by decide +kernel

private def box30129_11_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram0_right 0 0 4 5 (117116582792476) true).map Grid.toRows)
private def box30129_11_gram136_right : Option (Grid 12) := box30129_11_gram136_rightRows.map Grid.ofRows
private theorem box30129_11_gram136_right_eq : splitChild? row30129Orientation.signs box30129_11_gram0_right 0 0 4 5 (117116582792476) true = box30129_11_gram136_right := by decide +kernel

private def box30129_11_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram136_left.bind (run row30129Orientation.signs 2 0xb4954295))).map Grid.toRows)
private def box30129_11_gram137_run0 : Option (Grid 12) := box30129_11_gram137_run0Rows.map Grid.ofRows
private theorem box30129_11_gram137_run0_eq : (box30129_11_gram136_left.bind (run row30129Orientation.signs 2 0xb4954295)) = box30129_11_gram137_run0 := by decide +kernel

private theorem box30129_11_gram137_run : box30129_11_gram136_left.bind (run row30129Orientation.signs 2 0xb4954295) = box30129_11_gram137_run0 :=
  box30129_11_gram137_run0_eq

private def box30129_11_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram137_run0 0 0 2 8 (3626995685167) false).map Grid.toRows)
private def box30129_11_gram137_left : Option (Grid 12) := box30129_11_gram137_leftRows.map Grid.ofRows
private theorem box30129_11_gram137_left_eq : splitChild? row30129Orientation.signs box30129_11_gram137_run0 0 0 2 8 (3626995685167) false = box30129_11_gram137_left := by decide +kernel

private def box30129_11_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram137_run0 0 0 2 8 (3626995685167) true).map Grid.toRows)
private def box30129_11_gram137_right : Option (Grid 12) := box30129_11_gram137_rightRows.map Grid.ofRows
private theorem box30129_11_gram137_right_eq : splitChild? row30129Orientation.signs box30129_11_gram137_run0 0 0 2 8 (3626995685167) true = box30129_11_gram137_right := by decide +kernel

private def box30129_11_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram137_left.bind (run row30129Orientation.signs 1 0x9852))).map Grid.toRows)
private def box30129_11_gram138_run0 : Option (Grid 12) := box30129_11_gram138_run0Rows.map Grid.ofRows
private theorem box30129_11_gram138_run0_eq : (box30129_11_gram137_left.bind (run row30129Orientation.signs 1 0x9852)) = box30129_11_gram138_run0 := by decide +kernel

private theorem box30129_11_gram138_run : box30129_11_gram137_left.bind (run row30129Orientation.signs 1 0x9852) = box30129_11_gram138_run0 :=
  box30129_11_gram138_run0_eq

private def box30129_11_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram138_run0 0 0 5 8 (-85394599893381) false).map Grid.toRows)
private def box30129_11_gram138_left : Option (Grid 12) := box30129_11_gram138_leftRows.map Grid.ofRows
private theorem box30129_11_gram138_left_eq : splitChild? row30129Orientation.signs box30129_11_gram138_run0 0 0 5 8 (-85394599893381) false = box30129_11_gram138_left := by decide +kernel

private def box30129_11_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram138_run0 0 0 5 8 (-85394599893381) true).map Grid.toRows)
private def box30129_11_gram138_right : Option (Grid 12) := box30129_11_gram138_rightRows.map Grid.ofRows
private theorem box30129_11_gram138_right_eq : splitChild? row30129Orientation.signs box30129_11_gram138_run0 0 0 5 8 (-85394599893381) true = box30129_11_gram138_right := by decide +kernel

private def box30129_11_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram138_left.bind (run row30129Orientation.signs 21 0x82b5b2844251542142b882b52194b2845492425142b8b28521949154549285ba42b8b498ba85b2859852))).map Grid.toRows)
private def box30129_11_gram139_run0 : Option (Grid 12) := box30129_11_gram139_run0Rows.map Grid.ofRows
private theorem box30129_11_gram139_run0_eq : (box30129_11_gram138_left.bind (run row30129Orientation.signs 21 0x82b5b2844251542142b882b52194b2845492425142b8b28521949154549285ba42b8b498ba85b2859852)) = box30129_11_gram139_run0 := by decide +kernel

private theorem box30129_11_gram139_run : box30129_11_gram138_left.bind (run row30129Orientation.signs 21 0x82b5b2844251542142b882b52194b2845492425142b8b28521949154549285ba42b8b498ba85b2859852) = box30129_11_gram139_run0 :=
  box30129_11_gram139_run0_eq

def box30129_11_gram139 : Tree 12 := .close 21 0x82b5b2844251542142b882b52194b2845492425142b8b28521949154549285ba42b8b498ba85b2859852
private theorem box30129_11_gram139_checked : box30129_11_gram139.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram138_left = true :=
  Tree.checkToFrom_close_eq box30129_11_gram139_run (by decide +kernel)

private def box30129_11_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram138_right.bind (run row30129Orientation.signs 2 0x42b8b285))).map Grid.toRows)
private def box30129_11_gram140_run0 : Option (Grid 12) := box30129_11_gram140_run0Rows.map Grid.ofRows
private theorem box30129_11_gram140_run0_eq : (box30129_11_gram138_right.bind (run row30129Orientation.signs 2 0x42b8b285)) = box30129_11_gram140_run0 := by decide +kernel

private theorem box30129_11_gram140_run : box30129_11_gram138_right.bind (run row30129Orientation.signs 2 0x42b8b285) = box30129_11_gram140_run0 :=
  box30129_11_gram140_run0_eq

private def box30129_11_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram140_run0 0 0 4 5 (73370335857619) false).map Grid.toRows)
private def box30129_11_gram140_left : Option (Grid 12) := box30129_11_gram140_leftRows.map Grid.ofRows
private theorem box30129_11_gram140_left_eq : splitChild? row30129Orientation.signs box30129_11_gram140_run0 0 0 4 5 (73370335857619) false = box30129_11_gram140_left := by decide +kernel

private def box30129_11_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram140_run0 0 0 4 5 (73370335857619) true).map Grid.toRows)
private def box30129_11_gram140_right : Option (Grid 12) := box30129_11_gram140_rightRows.map Grid.ofRows
private theorem box30129_11_gram140_right_eq : splitChild? row30129Orientation.signs box30129_11_gram140_run0 0 0 4 5 (73370335857619) true = box30129_11_gram140_right := by decide +kernel

private def box30129_11_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram140_left.bind (run row30129Orientation.signs 4 0xb98498424295b485))).map Grid.toRows)
private def box30129_11_gram141_run0 : Option (Grid 12) := box30129_11_gram141_run0Rows.map Grid.ofRows
private theorem box30129_11_gram141_run0_eq : (box30129_11_gram140_left.bind (run row30129Orientation.signs 4 0xb98498424295b485)) = box30129_11_gram141_run0 := by decide +kernel

private theorem box30129_11_gram141_run : box30129_11_gram140_left.bind (run row30129Orientation.signs 4 0xb98498424295b485) = box30129_11_gram141_run0 :=
  box30129_11_gram141_run0_eq

def box30129_11_gram141 : Tree 12 := .close 4 0xb98498424295b485
private theorem box30129_11_gram141_checked : box30129_11_gram141.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram140_left = true :=
  Tree.checkToFrom_close_eq box30129_11_gram141_run (by decide +kernel)

private def box30129_11_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram140_right.bind (run row30129Orientation.signs 10 0x4251219442b8b4989842425142b8b48521949154))).map Grid.toRows)
private def box30129_11_gram142_run0 : Option (Grid 12) := box30129_11_gram142_run0Rows.map Grid.ofRows
private theorem box30129_11_gram142_run0_eq : (box30129_11_gram140_right.bind (run row30129Orientation.signs 10 0x4251219442b8b4989842425142b8b48521949154)) = box30129_11_gram142_run0 := by decide +kernel

private theorem box30129_11_gram142_run : box30129_11_gram140_right.bind (run row30129Orientation.signs 10 0x4251219442b8b4989842425142b8b48521949154) = box30129_11_gram142_run0 :=
  box30129_11_gram142_run0_eq

private def box30129_11_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram142_run0 0 0 2 8 (-31681022599312) false).map Grid.toRows)
private def box30129_11_gram142_left : Option (Grid 12) := box30129_11_gram142_leftRows.map Grid.ofRows
private theorem box30129_11_gram142_left_eq : splitChild? row30129Orientation.signs box30129_11_gram142_run0 0 0 2 8 (-31681022599312) false = box30129_11_gram142_left := by decide +kernel

private def box30129_11_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram142_run0 0 0 2 8 (-31681022599312) true).map Grid.toRows)
private def box30129_11_gram142_right : Option (Grid 12) := box30129_11_gram142_rightRows.map Grid.ofRows
private theorem box30129_11_gram142_right_eq : splitChild? row30129Orientation.signs box30129_11_gram142_run0 0 0 2 8 (-31681022599312) true = box30129_11_gram142_right := by decide +kernel

private def box30129_11_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram142_left.bind (run row30129Orientation.signs 7 0xb84242b8b498b298984242b8b284))).map Grid.toRows)
private def box30129_11_gram143_run0 : Option (Grid 12) := box30129_11_gram143_run0Rows.map Grid.ofRows
private theorem box30129_11_gram143_run0_eq : (box30129_11_gram142_left.bind (run row30129Orientation.signs 7 0xb84242b8b498b298984242b8b284)) = box30129_11_gram143_run0 := by decide +kernel

private theorem box30129_11_gram143_run : box30129_11_gram142_left.bind (run row30129Orientation.signs 7 0xb84242b8b498b298984242b8b284) = box30129_11_gram143_run0 :=
  box30129_11_gram143_run0_eq

def box30129_11_gram143 : Tree 12 := .close 7 0xb84242b8b498b298984242b8b284
private theorem box30129_11_gram143_checked : box30129_11_gram143.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram142_left = true :=
  Tree.checkToFrom_close_eq box30129_11_gram143_run (by decide +kernel)

private def box30129_11_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram142_right.bind (run row30129Orientation.signs 3 0x42b8b2989842))).map Grid.toRows)
private def box30129_11_gram144_run0 : Option (Grid 12) := box30129_11_gram144_run0Rows.map Grid.ofRows
private theorem box30129_11_gram144_run0_eq : (box30129_11_gram142_right.bind (run row30129Orientation.signs 3 0x42b8b2989842)) = box30129_11_gram144_run0 := by decide +kernel

private theorem box30129_11_gram144_run : box30129_11_gram142_right.bind (run row30129Orientation.signs 3 0x42b8b2989842) = box30129_11_gram144_run0 :=
  box30129_11_gram144_run0_eq

def box30129_11_gram144 : Tree 12 := .close 3 0x42b8b2989842
private theorem box30129_11_gram144_checked : box30129_11_gram144.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram142_right = true :=
  Tree.checkToFrom_close_eq box30129_11_gram144_run (by decide +kernel)

def box30129_11_gram142 : Tree 12 := .split 10 0x4251219442b8b4989842425142b8b48521949154 2 8 (-31681022599312) box30129_11_gram143 box30129_11_gram144
private theorem box30129_11_gram142_checked : box30129_11_gram142.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram140_right = true :=
  Tree.checkToFrom_split_eq box30129_11_gram142_run box30129_11_gram142_left_eq box30129_11_gram142_right_eq box30129_11_gram143_checked box30129_11_gram144_checked

def box30129_11_gram140 : Tree 12 := .split 2 0x42b8b285 4 5 (73370335857619) box30129_11_gram141 box30129_11_gram142
private theorem box30129_11_gram140_checked : box30129_11_gram140.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram138_right = true :=
  Tree.checkToFrom_split_eq box30129_11_gram140_run box30129_11_gram140_left_eq box30129_11_gram140_right_eq box30129_11_gram141_checked box30129_11_gram142_checked

def box30129_11_gram138 : Tree 12 := .split 1 0x9852 5 8 (-85394599893381) box30129_11_gram139 box30129_11_gram140
private theorem box30129_11_gram138_checked : box30129_11_gram138.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram137_left = true :=
  Tree.checkToFrom_split_eq box30129_11_gram138_run box30129_11_gram138_left_eq box30129_11_gram138_right_eq box30129_11_gram139_checked box30129_11_gram140_checked

private def box30129_11_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram137_right.bind (run row30129Orientation.signs 25 0x84b2b4824251542142b882b521b5b294b19421945492425142b9b498b2852194915485b25492984242b8b498b28585929852))).map Grid.toRows)
private def box30129_11_gram145_run0 : Option (Grid 12) := box30129_11_gram145_run0Rows.map Grid.ofRows
private theorem box30129_11_gram145_run0_eq : (box30129_11_gram137_right.bind (run row30129Orientation.signs 25 0x84b2b4824251542142b882b521b5b294b19421945492425142b9b498b2852194915485b25492984242b8b498b28585929852)) = box30129_11_gram145_run0 := by decide +kernel

private theorem box30129_11_gram145_run : box30129_11_gram137_right.bind (run row30129Orientation.signs 25 0x84b2b4824251542142b882b521b5b294b19421945492425142b9b498b2852194915485b25492984242b8b498b28585929852) = box30129_11_gram145_run0 :=
  box30129_11_gram145_run0_eq

def box30129_11_gram145 : Tree 12 := .close 25 0x84b2b4824251542142b882b521b5b294b19421945492425142b9b498b2852194915485b25492984242b8b498b28585929852
private theorem box30129_11_gram145_checked : box30129_11_gram145.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram137_right = true :=
  Tree.checkToFrom_close_eq box30129_11_gram145_run (by decide +kernel)

def box30129_11_gram137 : Tree 12 := .split 2 0xb4954295 2 8 (3626995685167) box30129_11_gram138 box30129_11_gram145
private theorem box30129_11_gram137_checked : box30129_11_gram137.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram136_left = true :=
  Tree.checkToFrom_split_eq box30129_11_gram137_run box30129_11_gram137_left_eq box30129_11_gram137_right_eq box30129_11_gram138_checked box30129_11_gram145_checked

private def box30129_11_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram136_right.bind (run row30129Orientation.signs 3 0xb48581a4a451))).map Grid.toRows)
private def box30129_11_gram146_run0 : Option (Grid 12) := box30129_11_gram146_run0Rows.map Grid.ofRows
private theorem box30129_11_gram146_run0_eq : (box30129_11_gram136_right.bind (run row30129Orientation.signs 3 0xb48581a4a451)) = box30129_11_gram146_run0 := by decide +kernel

private theorem box30129_11_gram146_run : box30129_11_gram136_right.bind (run row30129Orientation.signs 3 0xb48581a4a451) = box30129_11_gram146_run0 :=
  box30129_11_gram146_run0_eq

private def box30129_11_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram146_run0 0 0 2 8 (3626995685167) false).map Grid.toRows)
private def box30129_11_gram146_left : Option (Grid 12) := box30129_11_gram146_leftRows.map Grid.ofRows
private theorem box30129_11_gram146_left_eq : splitChild? row30129Orientation.signs box30129_11_gram146_run0 0 0 2 8 (3626995685167) false = box30129_11_gram146_left := by decide +kernel

private def box30129_11_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram146_run0 0 0 2 8 (3626995685167) true).map Grid.toRows)
private def box30129_11_gram146_right : Option (Grid 12) := box30129_11_gram146_rightRows.map Grid.ofRows
private theorem box30129_11_gram146_right_eq : splitChild? row30129Orientation.signs box30129_11_gram146_run0 0 0 2 8 (3626995685167) true = box30129_11_gram146_right := by decide +kernel

private theorem box30129_11_gram147_run : box30129_11_gram146_left.bind (run row30129Orientation.signs 0 0x0) = box30129_11_gram146_left :=
  run_from_zero row30129Orientation.signs 0 box30129_11_gram146_left

private def box30129_11_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram146_left 0 0 5 8 (-85394599893381) false).map Grid.toRows)
private def box30129_11_gram147_left : Option (Grid 12) := box30129_11_gram147_leftRows.map Grid.ofRows
private theorem box30129_11_gram147_left_eq : splitChild? row30129Orientation.signs box30129_11_gram146_left 0 0 5 8 (-85394599893381) false = box30129_11_gram147_left := by decide +kernel

private def box30129_11_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram146_left 0 0 5 8 (-85394599893381) true).map Grid.toRows)
private def box30129_11_gram147_right : Option (Grid 12) := box30129_11_gram147_rightRows.map Grid.ofRows
private theorem box30129_11_gram147_right_eq : splitChild? row30129Orientation.signs box30129_11_gram146_left 0 0 5 8 (-85394599893381) true = box30129_11_gram147_right := by decide +kernel

private def box30129_11_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram147_left.bind (run row30129Orientation.signs 6 0x425154b821a5b485a2854285))).map Grid.toRows)
private def box30129_11_gram148_run0 : Option (Grid 12) := box30129_11_gram148_run0Rows.map Grid.ofRows
private theorem box30129_11_gram148_run0_eq : (box30129_11_gram147_left.bind (run row30129Orientation.signs 6 0x425154b821a5b485a2854285)) = box30129_11_gram148_run0 := by decide +kernel

private theorem box30129_11_gram148_run : box30129_11_gram147_left.bind (run row30129Orientation.signs 6 0x425154b821a5b485a2854285) = box30129_11_gram148_run0 :=
  box30129_11_gram148_run0_eq

def box30129_11_gram148 : Tree 12 := .close 6 0x425154b821a5b485a2854285
private theorem box30129_11_gram148_checked : box30129_11_gram148.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram147_left = true :=
  Tree.checkToFrom_close_eq box30129_11_gram148_run (by decide +kernel)

private def box30129_11_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram147_right.bind (run row30129Orientation.signs 1 0xb285))).map Grid.toRows)
private def box30129_11_gram149_run0 : Option (Grid 12) := box30129_11_gram149_run0Rows.map Grid.ofRows
private theorem box30129_11_gram149_run0_eq : (box30129_11_gram147_right.bind (run row30129Orientation.signs 1 0xb285)) = box30129_11_gram149_run0 := by decide +kernel

private theorem box30129_11_gram149_run : box30129_11_gram147_right.bind (run row30129Orientation.signs 1 0xb285) = box30129_11_gram149_run0 :=
  box30129_11_gram149_run0_eq

private def box30129_11_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram149_run0 0 0 4 5 (160862829727333) false).map Grid.toRows)
private def box30129_11_gram149_left : Option (Grid 12) := box30129_11_gram149_leftRows.map Grid.ofRows
private theorem box30129_11_gram149_left_eq : splitChild? row30129Orientation.signs box30129_11_gram149_run0 0 0 4 5 (160862829727333) false = box30129_11_gram149_left := by decide +kernel

private def box30129_11_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram149_run0 0 0 4 5 (160862829727333) true).map Grid.toRows)
private def box30129_11_gram149_right : Option (Grid 12) := box30129_11_gram149_rightRows.map Grid.ofRows
private theorem box30129_11_gram149_right_eq : splitChild? row30129Orientation.signs box30129_11_gram149_run0 0 0 4 5 (160862829727333) true = box30129_11_gram149_right := by decide +kernel

private def box30129_11_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram149_left.bind (run row30129Orientation.signs 2 0x91544251))).map Grid.toRows)
private def box30129_11_gram150_run0 : Option (Grid 12) := box30129_11_gram150_run0Rows.map Grid.ofRows
private theorem box30129_11_gram150_run0_eq : (box30129_11_gram149_left.bind (run row30129Orientation.signs 2 0x91544251)) = box30129_11_gram150_run0 := by decide +kernel

private theorem box30129_11_gram150_run : box30129_11_gram149_left.bind (run row30129Orientation.signs 2 0x91544251) = box30129_11_gram150_run0 :=
  box30129_11_gram150_run0_eq

private def box30129_11_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram150_run0 0 0 2 8 (-31681022599312) false).map Grid.toRows)
private def box30129_11_gram150_left : Option (Grid 12) := box30129_11_gram150_leftRows.map Grid.ofRows
private theorem box30129_11_gram150_left_eq : splitChild? row30129Orientation.signs box30129_11_gram150_run0 0 0 2 8 (-31681022599312) false = box30129_11_gram150_left := by decide +kernel

private def box30129_11_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram150_run0 0 0 2 8 (-31681022599312) true).map Grid.toRows)
private def box30129_11_gram150_right : Option (Grid 12) := box30129_11_gram150_rightRows.map Grid.ofRows
private theorem box30129_11_gram150_right_eq : splitChild? row30129Orientation.signs box30129_11_gram150_run0 0 0 2 8 (-31681022599312) true = box30129_11_gram150_right := by decide +kernel

private def box30129_11_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram150_left.bind (run row30129Orientation.signs 15 0xb84282b9b498b298b2849842425142b8b498b298219898424251219442b8))).map Grid.toRows)
private def box30129_11_gram151_run0 : Option (Grid 12) := box30129_11_gram151_run0Rows.map Grid.ofRows
private theorem box30129_11_gram151_run0_eq : (box30129_11_gram150_left.bind (run row30129Orientation.signs 15 0xb84282b9b498b298b2849842425142b8b498b298219898424251219442b8)) = box30129_11_gram151_run0 := by decide +kernel

private theorem box30129_11_gram151_run : box30129_11_gram150_left.bind (run row30129Orientation.signs 15 0xb84282b9b498b298b2849842425142b8b498b298219898424251219442b8) = box30129_11_gram151_run0 :=
  box30129_11_gram151_run0_eq

def box30129_11_gram151 : Tree 12 := .close 15 0xb84282b9b498b298b2849842425142b8b498b298219898424251219442b8
private theorem box30129_11_gram151_checked : box30129_11_gram151.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram150_left = true :=
  Tree.checkToFrom_close_eq box30129_11_gram151_run (by decide +kernel)

private def box30129_11_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram150_right.bind (run row30129Orientation.signs 7 0xb9849842425142b82198b2859852))).map Grid.toRows)
private def box30129_11_gram152_run0 : Option (Grid 12) := box30129_11_gram152_run0Rows.map Grid.ofRows
private theorem box30129_11_gram152_run0_eq : (box30129_11_gram150_right.bind (run row30129Orientation.signs 7 0xb9849842425142b82198b2859852)) = box30129_11_gram152_run0 := by decide +kernel

private theorem box30129_11_gram152_run : box30129_11_gram150_right.bind (run row30129Orientation.signs 7 0xb9849842425142b82198b2859852) = box30129_11_gram152_run0 :=
  box30129_11_gram152_run0_eq

def box30129_11_gram152 : Tree 12 := .close 7 0xb9849842425142b82198b2859852
private theorem box30129_11_gram152_checked : box30129_11_gram152.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram150_right = true :=
  Tree.checkToFrom_close_eq box30129_11_gram152_run (by decide +kernel)

def box30129_11_gram150 : Tree 12 := .split 2 0x91544251 2 8 (-31681022599312) box30129_11_gram151 box30129_11_gram152
private theorem box30129_11_gram150_checked : box30129_11_gram150.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram149_left = true :=
  Tree.checkToFrom_split_eq box30129_11_gram150_run box30129_11_gram150_left_eq box30129_11_gram150_right_eq box30129_11_gram151_checked box30129_11_gram152_checked

private def box30129_11_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram149_right.bind (run row30129Orientation.signs 6 0x75a481a471a498549154a451))).map Grid.toRows)
private def box30129_11_gram153_run0 : Option (Grid 12) := box30129_11_gram153_run0Rows.map Grid.ofRows
private theorem box30129_11_gram153_run0_eq : (box30129_11_gram149_right.bind (run row30129Orientation.signs 6 0x75a481a471a498549154a451)) = box30129_11_gram153_run0 := by decide +kernel

private theorem box30129_11_gram153_run : box30129_11_gram149_right.bind (run row30129Orientation.signs 6 0x75a481a471a498549154a451) = box30129_11_gram153_run0 :=
  box30129_11_gram153_run0_eq

private def box30129_11_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram153_run0 0 0 2 8 (-31681022599312) false).map Grid.toRows)
private def box30129_11_gram153_left : Option (Grid 12) := box30129_11_gram153_leftRows.map Grid.ofRows
private theorem box30129_11_gram153_left_eq : splitChild? row30129Orientation.signs box30129_11_gram153_run0 0 0 2 8 (-31681022599312) false = box30129_11_gram153_left := by decide +kernel

private def box30129_11_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram153_run0 0 0 2 8 (-31681022599312) true).map Grid.toRows)
private def box30129_11_gram153_right : Option (Grid 12) := box30129_11_gram153_rightRows.map Grid.ofRows
private theorem box30129_11_gram153_right_eq : splitChild? row30129Orientation.signs box30129_11_gram153_run0 0 0 2 8 (-31681022599312) true = box30129_11_gram153_right := by decide +kernel

private theorem box30129_11_gram154_run : box30129_11_gram153_left.bind (run row30129Orientation.signs 0 0x0) = box30129_11_gram153_left :=
  run_from_zero row30129Orientation.signs 0 box30129_11_gram153_left

private def box30129_11_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram153_left 0 0 5 8 (-55445285149240) false).map Grid.toRows)
private def box30129_11_gram154_left : Option (Grid 12) := box30129_11_gram154_leftRows.map Grid.ofRows
private theorem box30129_11_gram154_left_eq : splitChild? row30129Orientation.signs box30129_11_gram153_left 0 0 5 8 (-55445285149240) false = box30129_11_gram154_left := by decide +kernel

private def box30129_11_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram153_left 0 0 5 8 (-55445285149240) true).map Grid.toRows)
private def box30129_11_gram154_right : Option (Grid 12) := box30129_11_gram154_rightRows.map Grid.ofRows
private theorem box30129_11_gram154_right_eq : splitChild? row30129Orientation.signs box30129_11_gram153_left 0 0 5 8 (-55445285149240) true = box30129_11_gram154_right := by decide +kernel

private def box30129_11_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram154_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_11_gram155_run0 : Option (Grid 12) := box30129_11_gram155_run0Rows.map Grid.ofRows
private theorem box30129_11_gram155_run0_eq : (box30129_11_gram154_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_11_gram155_run0 := by decide +kernel

private theorem box30129_11_gram155_run : box30129_11_gram154_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_11_gram155_run0 :=
  box30129_11_gram155_run0_eq

def box30129_11_gram155 : Tree 12 := .close 1 0x8054
private theorem box30129_11_gram155_checked : box30129_11_gram155.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram154_left = true :=
  Tree.checkToFrom_close_eq box30129_11_gram155_run (by decide +kernel)

private def box30129_11_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram154_right.bind (run row30129Orientation.signs 32 0xb0212150b120b210b265b1846582b0628152b052605250b1b581b2518541502186b5b185218581a4b1846582b0628152b052603250b1b581a451b25185413210b285b185218581a4b184a18486b2b0628152b0526032a451b251854131203210b498b185b184a1848152502131203210218521844251312021848152984242512174425121744251219872a5b285a28572854285))).map Grid.toRows)
private def box30129_11_gram156_run0 : Option (Grid 12) := box30129_11_gram156_run0Rows.map Grid.ofRows
private theorem box30129_11_gram156_run0_eq : (box30129_11_gram154_right.bind (run row30129Orientation.signs 32 0xb0212150b120b210b265b1846582b0628152b052605250b1b581b2518541502186b5b185218581a4b1846582b0628152b052603250b1b581a451b25185413210b285b185218581a4b184a18486b2b0628152b0526032a451b251854131203210b498b185b184a1848152502131203210218521844251312021848152984242512174425121744251219872a5b285a28572854285)) = box30129_11_gram156_run0 := by decide +kernel

private def box30129_11_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram156_run0.bind (run row30129Orientation.signs 32 0xb0212150b120b210b265b1846582b0628152b052605250b1b581b2518541502186b5b185218581a4b1846582b0628152b052603250b1b581a451b25185413210b285b185218581a4b184a18486b2b0628152b052))).map Grid.toRows)
private def box30129_11_gram156_run32 : Option (Grid 12) := box30129_11_gram156_run32Rows.map Grid.ofRows
private theorem box30129_11_gram156_run32_eq : (box30129_11_gram156_run0.bind (run row30129Orientation.signs 32 0xb0212150b120b210b265b1846582b0628152b052605250b1b581b2518541502186b5b185218581a4b1846582b0628152b052603250b1b581a451b25185413210b285b185218581a4b184a18486b2b0628152b052)) = box30129_11_gram156_run32 := by decide +kernel

private def box30129_11_gram156_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram156_run32.bind (run row30129Orientation.signs 10 0xb0212150b120b210b265b1846582b0628152b052))).map Grid.toRows)
private def box30129_11_gram156_run64 : Option (Grid 12) := box30129_11_gram156_run64Rows.map Grid.ofRows
private theorem box30129_11_gram156_run64_eq : (box30129_11_gram156_run32.bind (run row30129Orientation.signs 10 0xb0212150b120b210b265b1846582b0628152b052)) = box30129_11_gram156_run64 := by decide +kernel

private theorem box30129_11_gram156_run : box30129_11_gram154_right.bind (run row30129Orientation.signs 74 0xb0212150b120b210b265b1846582b0628152b052605250b1b581b2518541502186b5b185218581a4b1846582b0628152b052603250b1b581a451b25185413210b285b185218581a4b184a18486b2b0628152b0526032a451b251854131203210b498b185b184a1848152502131203210218521844251312021848152984242512174425121744251219872a5b285a28572854285) = box30129_11_gram156_run64 :=
  run_from_eq row30129Orientation.signs 32 42 0xb0212150b120b210b265b1846582b0628152b052605250b1b581b2518541502186b5b185218581a4b1846582b0628152b052603250b1b581a451b25185413210b285b185218581a4b184a18486b2b0628152b0526032a451b251854131203210b498b185b184a1848152502131203210218521844251312021848152984242512174425121744251219872a5b285a28572854285 box30129_11_gram156_run0_eq (run_from_eq row30129Orientation.signs 32 10 0xb0212150b120b210b265b1846582b0628152b052605250b1b581b2518541502186b5b185218581a4b1846582b0628152b052603250b1b581a451b25185413210b285b185218581a4b184a18486b2b0628152b052 box30129_11_gram156_run32_eq (box30129_11_gram156_run64_eq))

def box30129_11_gram156 : Tree 12 := .close 74 0xb0212150b120b210b265b1846582b0628152b052605250b1b581b2518541502186b5b185218581a4b1846582b0628152b052603250b1b581a451b25185413210b285b185218581a4b184a18486b2b0628152b0526032a451b251854131203210b498b185b184a1848152502131203210218521844251312021848152984242512174425121744251219872a5b285a28572854285
private theorem box30129_11_gram156_checked : box30129_11_gram156.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram154_right = true :=
  Tree.checkToFrom_close_eq box30129_11_gram156_run (by decide +kernel)

def box30129_11_gram154 : Tree 12 := .split 0 0x0 5 8 (-55445285149240) box30129_11_gram155 box30129_11_gram156
private theorem box30129_11_gram154_checked : box30129_11_gram154.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram153_left = true :=
  Tree.checkToFrom_split_eq box30129_11_gram154_run box30129_11_gram154_left_eq box30129_11_gram154_right_eq box30129_11_gram155_checked box30129_11_gram156_checked

private def box30129_11_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram153_right.bind (run row30129Orientation.signs 11 0x92414285219491828152984285424251219842859852))).map Grid.toRows)
private def box30129_11_gram157_run0 : Option (Grid 12) := box30129_11_gram157_run0Rows.map Grid.ofRows
private theorem box30129_11_gram157_run0_eq : (box30129_11_gram153_right.bind (run row30129Orientation.signs 11 0x92414285219491828152984285424251219842859852)) = box30129_11_gram157_run0 := by decide +kernel

private theorem box30129_11_gram157_run : box30129_11_gram153_right.bind (run row30129Orientation.signs 11 0x92414285219491828152984285424251219842859852) = box30129_11_gram157_run0 :=
  box30129_11_gram157_run0_eq

def box30129_11_gram157 : Tree 12 := .close 11 0x92414285219491828152984285424251219842859852
private theorem box30129_11_gram157_checked : box30129_11_gram157.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram153_right = true :=
  Tree.checkToFrom_close_eq box30129_11_gram157_run (by decide +kernel)

def box30129_11_gram153 : Tree 12 := .split 6 0x75a481a471a498549154a451 2 8 (-31681022599312) box30129_11_gram154 box30129_11_gram157
private theorem box30129_11_gram153_checked : box30129_11_gram153.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram149_right = true :=
  Tree.checkToFrom_split_eq box30129_11_gram153_run box30129_11_gram153_left_eq box30129_11_gram153_right_eq box30129_11_gram154_checked box30129_11_gram157_checked

def box30129_11_gram149 : Tree 12 := .split 1 0xb285 4 5 (160862829727333) box30129_11_gram150 box30129_11_gram153
private theorem box30129_11_gram149_checked : box30129_11_gram149.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram147_right = true :=
  Tree.checkToFrom_split_eq box30129_11_gram149_run box30129_11_gram149_left_eq box30129_11_gram149_right_eq box30129_11_gram150_checked box30129_11_gram153_checked

def box30129_11_gram147 : Tree 12 := .split 0 0x0 5 8 (-85394599893381) box30129_11_gram148 box30129_11_gram149
private theorem box30129_11_gram147_checked : box30129_11_gram147.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram146_left = true :=
  Tree.checkToFrom_split_eq box30129_11_gram147_run box30129_11_gram147_left_eq box30129_11_gram147_right_eq box30129_11_gram148_checked box30129_11_gram149_checked

private def box30129_11_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram146_right.bind (run row30129Orientation.signs 27 0x42b8b29882b5b294b4929842425142b9b49821b5b285b194219485b254829182b1529842425142b8b4982198b28598b2859291829852))).map Grid.toRows)
private def box30129_11_gram158_run0 : Option (Grid 12) := box30129_11_gram158_run0Rows.map Grid.ofRows
private theorem box30129_11_gram158_run0_eq : (box30129_11_gram146_right.bind (run row30129Orientation.signs 27 0x42b8b29882b5b294b4929842425142b9b49821b5b285b194219485b254829182b1529842425142b8b4982198b28598b2859291829852)) = box30129_11_gram158_run0 := by decide +kernel

private theorem box30129_11_gram158_run : box30129_11_gram146_right.bind (run row30129Orientation.signs 27 0x42b8b29882b5b294b4929842425142b9b49821b5b285b194219485b254829182b1529842425142b8b4982198b28598b2859291829852) = box30129_11_gram158_run0 :=
  box30129_11_gram158_run0_eq

def box30129_11_gram158 : Tree 12 := .close 27 0x42b8b29882b5b294b4929842425142b9b49821b5b285b194219485b254829182b1529842425142b8b4982198b28598b2859291829852
private theorem box30129_11_gram158_checked : box30129_11_gram158.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram146_right = true :=
  Tree.checkToFrom_close_eq box30129_11_gram158_run (by decide +kernel)

def box30129_11_gram146 : Tree 12 := .split 3 0xb48581a4a451 2 8 (3626995685167) box30129_11_gram147 box30129_11_gram158
private theorem box30129_11_gram146_checked : box30129_11_gram146.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram136_right = true :=
  Tree.checkToFrom_split_eq box30129_11_gram146_run box30129_11_gram146_left_eq box30129_11_gram146_right_eq box30129_11_gram147_checked box30129_11_gram158_checked

def box30129_11_gram136 : Tree 12 := .split 0 0x0 4 5 (117116582792476) box30129_11_gram137 box30129_11_gram146
theorem box30129_11_gram136_checked : box30129_11_gram136.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box30129_11_gram136_run box30129_11_gram136_left_eq box30129_11_gram136_right_eq box30129_11_gram137_checked box30129_11_gram146_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
