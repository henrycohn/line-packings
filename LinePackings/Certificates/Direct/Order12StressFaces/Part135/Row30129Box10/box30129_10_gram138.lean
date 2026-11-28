module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box10.Bounds

/-! # Gram checks for row 30129 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_10_gram138_run : box30129_10_gram0_right.bind (run row30129Orientation.signs 0 0x0) = box30129_10_gram0_right :=
  run_from_zero row30129Orientation.signs 0 box30129_10_gram0_right

private def box30129_10_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram0_right 0 0 4 5 (117061413710058) false).map Grid.toRows)
private def box30129_10_gram138_left : Option (Grid 12) := box30129_10_gram138_leftRows.map Grid.ofRows
private theorem box30129_10_gram138_left_eq : splitChild? row30129Orientation.signs box30129_10_gram0_right 0 0 4 5 (117061413710058) false = box30129_10_gram138_left := by decide +kernel

private def box30129_10_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram0_right 0 0 4 5 (117061413710058) true).map Grid.toRows)
private def box30129_10_gram138_right : Option (Grid 12) := box30129_10_gram138_rightRows.map Grid.ofRows
private theorem box30129_10_gram138_right_eq : splitChild? row30129Orientation.signs box30129_10_gram0_right 0 0 4 5 (117061413710058) true = box30129_10_gram138_right := by decide +kernel

private def box30129_10_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram138_left.bind (run row30129Orientation.signs 2 0xb4954295))).map Grid.toRows)
private def box30129_10_gram139_run0 : Option (Grid 12) := box30129_10_gram139_run0Rows.map Grid.ofRows
private theorem box30129_10_gram139_run0_eq : (box30129_10_gram138_left.bind (run row30129Orientation.signs 2 0xb4954295)) = box30129_10_gram139_run0 := by decide +kernel

private theorem box30129_10_gram139_run : box30129_10_gram138_left.bind (run row30129Orientation.signs 2 0xb4954295) = box30129_10_gram139_run0 :=
  box30129_10_gram139_run0_eq

private def box30129_10_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram139_run0 0 0 2 8 (6415420491205) false).map Grid.toRows)
private def box30129_10_gram139_left : Option (Grid 12) := box30129_10_gram139_leftRows.map Grid.ofRows
private theorem box30129_10_gram139_left_eq : splitChild? row30129Orientation.signs box30129_10_gram139_run0 0 0 2 8 (6415420491205) false = box30129_10_gram139_left := by decide +kernel

private def box30129_10_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram139_run0 0 0 2 8 (6415420491205) true).map Grid.toRows)
private def box30129_10_gram139_right : Option (Grid 12) := box30129_10_gram139_rightRows.map Grid.ofRows
private theorem box30129_10_gram139_right_eq : splitChild? row30129Orientation.signs box30129_10_gram139_run0 0 0 2 8 (6415420491205) true = box30129_10_gram139_right := by decide +kernel

private def box30129_10_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram139_left.bind (run row30129Orientation.signs 1 0x9852))).map Grid.toRows)
private def box30129_10_gram140_run0 : Option (Grid 12) := box30129_10_gram140_run0Rows.map Grid.ofRows
private theorem box30129_10_gram140_run0_eq : (box30129_10_gram139_left.bind (run row30129Orientation.signs 1 0x9852)) = box30129_10_gram140_run0 := by decide +kernel

private theorem box30129_10_gram140_run : box30129_10_gram139_left.bind (run row30129Orientation.signs 1 0x9852) = box30129_10_gram140_run0 :=
  box30129_10_gram140_run0_eq

private def box30129_10_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram140_run0 0 0 5 8 (-84802342849890) false).map Grid.toRows)
private def box30129_10_gram140_left : Option (Grid 12) := box30129_10_gram140_leftRows.map Grid.ofRows
private theorem box30129_10_gram140_left_eq : splitChild? row30129Orientation.signs box30129_10_gram140_run0 0 0 5 8 (-84802342849890) false = box30129_10_gram140_left := by decide +kernel

private def box30129_10_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram140_run0 0 0 5 8 (-84802342849890) true).map Grid.toRows)
private def box30129_10_gram140_right : Option (Grid 12) := box30129_10_gram140_rightRows.map Grid.ofRows
private theorem box30129_10_gram140_right_eq : splitChild? row30129Orientation.signs box30129_10_gram140_run0 0 0 5 8 (-84802342849890) true = box30129_10_gram140_right := by decide +kernel

private def box30129_10_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram140_left.bind (run row30129Orientation.signs 21 0x82b5b2844251542142b882b52194b2845492425142b8b28521949154549285ba42b8b498ba85b2859852))).map Grid.toRows)
private def box30129_10_gram141_run0 : Option (Grid 12) := box30129_10_gram141_run0Rows.map Grid.ofRows
private theorem box30129_10_gram141_run0_eq : (box30129_10_gram140_left.bind (run row30129Orientation.signs 21 0x82b5b2844251542142b882b52194b2845492425142b8b28521949154549285ba42b8b498ba85b2859852)) = box30129_10_gram141_run0 := by decide +kernel

private theorem box30129_10_gram141_run : box30129_10_gram140_left.bind (run row30129Orientation.signs 21 0x82b5b2844251542142b882b52194b2845492425142b8b28521949154549285ba42b8b498ba85b2859852) = box30129_10_gram141_run0 :=
  box30129_10_gram141_run0_eq

def box30129_10_gram141 : Tree 12 := .close 21 0x82b5b2844251542142b882b52194b2845492425142b8b28521949154549285ba42b8b498ba85b2859852
private theorem box30129_10_gram141_checked : box30129_10_gram141.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram140_left = true :=
  Tree.checkToFrom_close_eq box30129_10_gram141_run (by decide +kernel)

private def box30129_10_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram140_right.bind (run row30129Orientation.signs 2 0x42b8b285))).map Grid.toRows)
private def box30129_10_gram142_run0 : Option (Grid 12) := box30129_10_gram142_run0Rows.map Grid.ofRows
private theorem box30129_10_gram142_run0_eq : (box30129_10_gram140_right.bind (run row30129Orientation.signs 2 0x42b8b285)) = box30129_10_gram142_run0 := by decide +kernel

private theorem box30129_10_gram142_run : box30129_10_gram140_right.bind (run row30129Orientation.signs 2 0x42b8b285) = box30129_10_gram142_run0 :=
  box30129_10_gram142_run0_eq

private def box30129_10_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram142_run0 0 0 4 5 (72829797055200) false).map Grid.toRows)
private def box30129_10_gram142_left : Option (Grid 12) := box30129_10_gram142_leftRows.map Grid.ofRows
private theorem box30129_10_gram142_left_eq : splitChild? row30129Orientation.signs box30129_10_gram142_run0 0 0 4 5 (72829797055200) false = box30129_10_gram142_left := by decide +kernel

private def box30129_10_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram142_run0 0 0 4 5 (72829797055200) true).map Grid.toRows)
private def box30129_10_gram142_right : Option (Grid 12) := box30129_10_gram142_rightRows.map Grid.ofRows
private theorem box30129_10_gram142_right_eq : splitChild? row30129Orientation.signs box30129_10_gram142_run0 0 0 4 5 (72829797055200) true = box30129_10_gram142_right := by decide +kernel

private def box30129_10_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram142_left.bind (run row30129Orientation.signs 4 0xb98498424295b485))).map Grid.toRows)
private def box30129_10_gram143_run0 : Option (Grid 12) := box30129_10_gram143_run0Rows.map Grid.ofRows
private theorem box30129_10_gram143_run0_eq : (box30129_10_gram142_left.bind (run row30129Orientation.signs 4 0xb98498424295b485)) = box30129_10_gram143_run0 := by decide +kernel

private theorem box30129_10_gram143_run : box30129_10_gram142_left.bind (run row30129Orientation.signs 4 0xb98498424295b485) = box30129_10_gram143_run0 :=
  box30129_10_gram143_run0_eq

def box30129_10_gram143 : Tree 12 := .close 4 0xb98498424295b485
private theorem box30129_10_gram143_checked : box30129_10_gram143.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram142_left = true :=
  Tree.checkToFrom_close_eq box30129_10_gram143_run (by decide +kernel)

private def box30129_10_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram142_right.bind (run row30129Orientation.signs 10 0x4251219442b8b4989842425142b8b48521949154))).map Grid.toRows)
private def box30129_10_gram144_run0 : Option (Grid 12) := box30129_10_gram144_run0Rows.map Grid.ofRows
private theorem box30129_10_gram144_run0_eq : (box30129_10_gram142_right.bind (run row30129Orientation.signs 10 0x4251219442b8b4989842425142b8b48521949154)) = box30129_10_gram144_run0 := by decide +kernel

private theorem box30129_10_gram144_run : box30129_10_gram142_right.bind (run row30129Orientation.signs 10 0x4251219442b8b4989842425142b8b48521949154) = box30129_10_gram144_run0 :=
  box30129_10_gram144_run0_eq

private def box30129_10_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram144_run0 0 0 2 8 (-29295762609792) false).map Grid.toRows)
private def box30129_10_gram144_left : Option (Grid 12) := box30129_10_gram144_leftRows.map Grid.ofRows
private theorem box30129_10_gram144_left_eq : splitChild? row30129Orientation.signs box30129_10_gram144_run0 0 0 2 8 (-29295762609792) false = box30129_10_gram144_left := by decide +kernel

private def box30129_10_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram144_run0 0 0 2 8 (-29295762609792) true).map Grid.toRows)
private def box30129_10_gram144_right : Option (Grid 12) := box30129_10_gram144_rightRows.map Grid.ofRows
private theorem box30129_10_gram144_right_eq : splitChild? row30129Orientation.signs box30129_10_gram144_run0 0 0 2 8 (-29295762609792) true = box30129_10_gram144_right := by decide +kernel

private def box30129_10_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram144_left.bind (run row30129Orientation.signs 5 0xb984984242b8b4989842))).map Grid.toRows)
private def box30129_10_gram145_run0 : Option (Grid 12) := box30129_10_gram145_run0Rows.map Grid.ofRows
private theorem box30129_10_gram145_run0_eq : (box30129_10_gram144_left.bind (run row30129Orientation.signs 5 0xb984984242b8b4989842)) = box30129_10_gram145_run0 := by decide +kernel

private theorem box30129_10_gram145_run : box30129_10_gram144_left.bind (run row30129Orientation.signs 5 0xb984984242b8b4989842) = box30129_10_gram145_run0 :=
  box30129_10_gram145_run0_eq

def box30129_10_gram145 : Tree 12 := .close 5 0xb984984242b8b4989842
private theorem box30129_10_gram145_checked : box30129_10_gram145.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram144_left = true :=
  Tree.checkToFrom_close_eq box30129_10_gram145_run (by decide +kernel)

private def box30129_10_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram144_right.bind (run row30129Orientation.signs 3 0x42b8b2989842))).map Grid.toRows)
private def box30129_10_gram146_run0 : Option (Grid 12) := box30129_10_gram146_run0Rows.map Grid.ofRows
private theorem box30129_10_gram146_run0_eq : (box30129_10_gram144_right.bind (run row30129Orientation.signs 3 0x42b8b2989842)) = box30129_10_gram146_run0 := by decide +kernel

private theorem box30129_10_gram146_run : box30129_10_gram144_right.bind (run row30129Orientation.signs 3 0x42b8b2989842) = box30129_10_gram146_run0 :=
  box30129_10_gram146_run0_eq

def box30129_10_gram146 : Tree 12 := .close 3 0x42b8b2989842
private theorem box30129_10_gram146_checked : box30129_10_gram146.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram144_right = true :=
  Tree.checkToFrom_close_eq box30129_10_gram146_run (by decide +kernel)

def box30129_10_gram144 : Tree 12 := .split 10 0x4251219442b8b4989842425142b8b48521949154 2 8 (-29295762609792) box30129_10_gram145 box30129_10_gram146
private theorem box30129_10_gram144_checked : box30129_10_gram144.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram142_right = true :=
  Tree.checkToFrom_split_eq box30129_10_gram144_run box30129_10_gram144_left_eq box30129_10_gram144_right_eq box30129_10_gram145_checked box30129_10_gram146_checked

def box30129_10_gram142 : Tree 12 := .split 2 0x42b8b285 4 5 (72829797055200) box30129_10_gram143 box30129_10_gram144
private theorem box30129_10_gram142_checked : box30129_10_gram142.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram140_right = true :=
  Tree.checkToFrom_split_eq box30129_10_gram142_run box30129_10_gram142_left_eq box30129_10_gram142_right_eq box30129_10_gram143_checked box30129_10_gram144_checked

def box30129_10_gram140 : Tree 12 := .split 1 0x9852 5 8 (-84802342849890) box30129_10_gram141 box30129_10_gram142
private theorem box30129_10_gram140_checked : box30129_10_gram140.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram139_left = true :=
  Tree.checkToFrom_split_eq box30129_10_gram140_run box30129_10_gram140_left_eq box30129_10_gram140_right_eq box30129_10_gram141_checked box30129_10_gram142_checked

private def box30129_10_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram139_right.bind (run row30129Orientation.signs 26 0x84b2b482b2514251542142b882b521b5b285b294b19485b25492b15242b9b498b2852194915485b2984242b8b498b28585929852))).map Grid.toRows)
private def box30129_10_gram147_run0 : Option (Grid 12) := box30129_10_gram147_run0Rows.map Grid.ofRows
private theorem box30129_10_gram147_run0_eq : (box30129_10_gram139_right.bind (run row30129Orientation.signs 26 0x84b2b482b2514251542142b882b521b5b285b294b19485b25492b15242b9b498b2852194915485b2984242b8b498b28585929852)) = box30129_10_gram147_run0 := by decide +kernel

private theorem box30129_10_gram147_run : box30129_10_gram139_right.bind (run row30129Orientation.signs 26 0x84b2b482b2514251542142b882b521b5b285b294b19485b25492b15242b9b498b2852194915485b2984242b8b498b28585929852) = box30129_10_gram147_run0 :=
  box30129_10_gram147_run0_eq

def box30129_10_gram147 : Tree 12 := .close 26 0x84b2b482b2514251542142b882b521b5b285b294b19485b25492b15242b9b498b2852194915485b2984242b8b498b28585929852
private theorem box30129_10_gram147_checked : box30129_10_gram147.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram139_right = true :=
  Tree.checkToFrom_close_eq box30129_10_gram147_run (by decide +kernel)

def box30129_10_gram139 : Tree 12 := .split 2 0xb4954295 2 8 (6415420491205) box30129_10_gram140 box30129_10_gram147
private theorem box30129_10_gram139_checked : box30129_10_gram139.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram138_left = true :=
  Tree.checkToFrom_split_eq box30129_10_gram139_run box30129_10_gram139_left_eq box30129_10_gram139_right_eq box30129_10_gram140_checked box30129_10_gram147_checked

private def box30129_10_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram138_right.bind (run row30129Orientation.signs 3 0xb48581a4a451))).map Grid.toRows)
private def box30129_10_gram148_run0 : Option (Grid 12) := box30129_10_gram148_run0Rows.map Grid.ofRows
private theorem box30129_10_gram148_run0_eq : (box30129_10_gram138_right.bind (run row30129Orientation.signs 3 0xb48581a4a451)) = box30129_10_gram148_run0 := by decide +kernel

private theorem box30129_10_gram148_run : box30129_10_gram138_right.bind (run row30129Orientation.signs 3 0xb48581a4a451) = box30129_10_gram148_run0 :=
  box30129_10_gram148_run0_eq

private def box30129_10_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram148_run0 0 0 2 8 (6415420491205) false).map Grid.toRows)
private def box30129_10_gram148_left : Option (Grid 12) := box30129_10_gram148_leftRows.map Grid.ofRows
private theorem box30129_10_gram148_left_eq : splitChild? row30129Orientation.signs box30129_10_gram148_run0 0 0 2 8 (6415420491205) false = box30129_10_gram148_left := by decide +kernel

private def box30129_10_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram148_run0 0 0 2 8 (6415420491205) true).map Grid.toRows)
private def box30129_10_gram148_right : Option (Grid 12) := box30129_10_gram148_rightRows.map Grid.ofRows
private theorem box30129_10_gram148_right_eq : splitChild? row30129Orientation.signs box30129_10_gram148_run0 0 0 2 8 (6415420491205) true = box30129_10_gram148_right := by decide +kernel

private theorem box30129_10_gram149_run : box30129_10_gram148_left.bind (run row30129Orientation.signs 0 0x0) = box30129_10_gram148_left :=
  run_from_zero row30129Orientation.signs 0 box30129_10_gram148_left

private def box30129_10_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram148_left 0 0 5 8 (-84802342849890) false).map Grid.toRows)
private def box30129_10_gram149_left : Option (Grid 12) := box30129_10_gram149_leftRows.map Grid.ofRows
private theorem box30129_10_gram149_left_eq : splitChild? row30129Orientation.signs box30129_10_gram148_left 0 0 5 8 (-84802342849890) false = box30129_10_gram149_left := by decide +kernel

private def box30129_10_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram148_left 0 0 5 8 (-84802342849890) true).map Grid.toRows)
private def box30129_10_gram149_right : Option (Grid 12) := box30129_10_gram149_rightRows.map Grid.ofRows
private theorem box30129_10_gram149_right_eq : splitChild? row30129Orientation.signs box30129_10_gram148_left 0 0 5 8 (-84802342849890) true = box30129_10_gram149_right := by decide +kernel

private def box30129_10_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram149_left.bind (run row30129Orientation.signs 10 0xb285b28482548542425154b821a5b485a2854285))).map Grid.toRows)
private def box30129_10_gram150_run0 : Option (Grid 12) := box30129_10_gram150_run0Rows.map Grid.ofRows
private theorem box30129_10_gram150_run0_eq : (box30129_10_gram149_left.bind (run row30129Orientation.signs 10 0xb285b28482548542425154b821a5b485a2854285)) = box30129_10_gram150_run0 := by decide +kernel

private theorem box30129_10_gram150_run : box30129_10_gram149_left.bind (run row30129Orientation.signs 10 0xb285b28482548542425154b821a5b485a2854285) = box30129_10_gram150_run0 :=
  box30129_10_gram150_run0_eq

def box30129_10_gram150 : Tree 12 := .close 10 0xb285b28482548542425154b821a5b485a2854285
private theorem box30129_10_gram150_checked : box30129_10_gram150.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram149_left = true :=
  Tree.checkToFrom_close_eq box30129_10_gram150_run (by decide +kernel)

private theorem box30129_10_gram151_run : box30129_10_gram149_right.bind (run row30129Orientation.signs 0 0x0) = box30129_10_gram149_right :=
  run_from_zero row30129Orientation.signs 0 box30129_10_gram149_right

private def box30129_10_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram149_right 0 0 4 5 (161293030364916) false).map Grid.toRows)
private def box30129_10_gram151_left : Option (Grid 12) := box30129_10_gram151_leftRows.map Grid.ofRows
private theorem box30129_10_gram151_left_eq : splitChild? row30129Orientation.signs box30129_10_gram149_right 0 0 4 5 (161293030364916) false = box30129_10_gram151_left := by decide +kernel

private def box30129_10_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram149_right 0 0 4 5 (161293030364916) true).map Grid.toRows)
private def box30129_10_gram151_right : Option (Grid 12) := box30129_10_gram151_rightRows.map Grid.ofRows
private theorem box30129_10_gram151_right_eq : splitChild? row30129Orientation.signs box30129_10_gram149_right 0 0 4 5 (161293030364916) true = box30129_10_gram151_right := by decide +kernel

private def box30129_10_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram151_left.bind (run row30129Orientation.signs 2 0xb1949154))).map Grid.toRows)
private def box30129_10_gram152_run0 : Option (Grid 12) := box30129_10_gram152_run0Rows.map Grid.ofRows
private theorem box30129_10_gram152_run0_eq : (box30129_10_gram151_left.bind (run row30129Orientation.signs 2 0xb1949154)) = box30129_10_gram152_run0 := by decide +kernel

private theorem box30129_10_gram152_run : box30129_10_gram151_left.bind (run row30129Orientation.signs 2 0xb1949154) = box30129_10_gram152_run0 :=
  box30129_10_gram152_run0_eq

private def box30129_10_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram152_run0 0 0 2 8 (-29295762609792) false).map Grid.toRows)
private def box30129_10_gram152_left : Option (Grid 12) := box30129_10_gram152_leftRows.map Grid.ofRows
private theorem box30129_10_gram152_left_eq : splitChild? row30129Orientation.signs box30129_10_gram152_run0 0 0 2 8 (-29295762609792) false = box30129_10_gram152_left := by decide +kernel

private def box30129_10_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram152_run0 0 0 2 8 (-29295762609792) true).map Grid.toRows)
private def box30129_10_gram152_right : Option (Grid 12) := box30129_10_gram152_rightRows.map Grid.ofRows
private theorem box30129_10_gram152_right_eq : splitChild? row30129Orientation.signs box30129_10_gram152_run0 0 0 2 8 (-29295762609792) true = box30129_10_gram152_right := by decide +kernel

private def box30129_10_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram152_left.bind (run row30129Orientation.signs 1 0x9852))).map Grid.toRows)
private def box30129_10_gram153_run0 : Option (Grid 12) := box30129_10_gram153_run0Rows.map Grid.ofRows
private theorem box30129_10_gram153_run0_eq : (box30129_10_gram152_left.bind (run row30129Orientation.signs 1 0x9852)) = box30129_10_gram153_run0 := by decide +kernel

private theorem box30129_10_gram153_run : box30129_10_gram152_left.bind (run row30129Orientation.signs 1 0x9852) = box30129_10_gram153_run0 :=
  box30129_10_gram153_run0_eq

private def box30129_10_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram153_run0 0 0 5 8 (-54604030857070) false).map Grid.toRows)
private def box30129_10_gram153_left : Option (Grid 12) := box30129_10_gram153_leftRows.map Grid.ofRows
private theorem box30129_10_gram153_left_eq : splitChild? row30129Orientation.signs box30129_10_gram153_run0 0 0 5 8 (-54604030857070) false = box30129_10_gram153_left := by decide +kernel

private def box30129_10_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram153_run0 0 0 5 8 (-54604030857070) true).map Grid.toRows)
private def box30129_10_gram153_right : Option (Grid 12) := box30129_10_gram153_rightRows.map Grid.ofRows
private theorem box30129_10_gram153_right_eq : splitChild? row30129Orientation.signs box30129_10_gram153_run0 0 0 5 8 (-54604030857070) true = box30129_10_gram153_right := by decide +kernel

private def box30129_10_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram153_left.bind (run row30129Orientation.signs 8 0xb9849842425121ba42b8ba85b285a285))).map Grid.toRows)
private def box30129_10_gram154_run0 : Option (Grid 12) := box30129_10_gram154_run0Rows.map Grid.ofRows
private theorem box30129_10_gram154_run0_eq : (box30129_10_gram153_left.bind (run row30129Orientation.signs 8 0xb9849842425121ba42b8ba85b285a285)) = box30129_10_gram154_run0 := by decide +kernel

private theorem box30129_10_gram154_run : box30129_10_gram153_left.bind (run row30129Orientation.signs 8 0xb9849842425121ba42b8ba85b285a285) = box30129_10_gram154_run0 :=
  box30129_10_gram154_run0_eq

def box30129_10_gram154 : Tree 12 := .close 8 0xb9849842425121ba42b8ba85b285a285
private theorem box30129_10_gram154_checked : box30129_10_gram154.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram153_left = true :=
  Tree.checkToFrom_close_eq box30129_10_gram154_run (by decide +kernel)

private def box30129_10_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram153_right.bind (run row30129Orientation.signs 15 0xb84282b942b8b498b298b2849842425121944251219881a442b8a485b285))).map Grid.toRows)
private def box30129_10_gram155_run0 : Option (Grid 12) := box30129_10_gram155_run0Rows.map Grid.ofRows
private theorem box30129_10_gram155_run0_eq : (box30129_10_gram153_right.bind (run row30129Orientation.signs 15 0xb84282b942b8b498b298b2849842425121944251219881a442b8a485b285)) = box30129_10_gram155_run0 := by decide +kernel

private theorem box30129_10_gram155_run : box30129_10_gram153_right.bind (run row30129Orientation.signs 15 0xb84282b942b8b498b298b2849842425121944251219881a442b8a485b285) = box30129_10_gram155_run0 :=
  box30129_10_gram155_run0_eq

def box30129_10_gram155 : Tree 12 := .close 15 0xb84282b942b8b498b298b2849842425121944251219881a442b8a485b285
private theorem box30129_10_gram155_checked : box30129_10_gram155.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram153_right = true :=
  Tree.checkToFrom_close_eq box30129_10_gram155_run (by decide +kernel)

def box30129_10_gram153 : Tree 12 := .split 1 0x9852 5 8 (-54604030857070) box30129_10_gram154 box30129_10_gram155
private theorem box30129_10_gram153_checked : box30129_10_gram153.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram152_left = true :=
  Tree.checkToFrom_split_eq box30129_10_gram153_run box30129_10_gram153_left_eq box30129_10_gram153_right_eq box30129_10_gram154_checked box30129_10_gram155_checked

private def box30129_10_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram152_right.bind (run row30129Orientation.signs 7 0xb9849842425142b82198b2859852))).map Grid.toRows)
private def box30129_10_gram156_run0 : Option (Grid 12) := box30129_10_gram156_run0Rows.map Grid.ofRows
private theorem box30129_10_gram156_run0_eq : (box30129_10_gram152_right.bind (run row30129Orientation.signs 7 0xb9849842425142b82198b2859852)) = box30129_10_gram156_run0 := by decide +kernel

private theorem box30129_10_gram156_run : box30129_10_gram152_right.bind (run row30129Orientation.signs 7 0xb9849842425142b82198b2859852) = box30129_10_gram156_run0 :=
  box30129_10_gram156_run0_eq

def box30129_10_gram156 : Tree 12 := .close 7 0xb9849842425142b82198b2859852
private theorem box30129_10_gram156_checked : box30129_10_gram156.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram152_right = true :=
  Tree.checkToFrom_close_eq box30129_10_gram156_run (by decide +kernel)

def box30129_10_gram152 : Tree 12 := .split 2 0xb1949154 2 8 (-29295762609792) box30129_10_gram153 box30129_10_gram156
private theorem box30129_10_gram152_checked : box30129_10_gram152.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram151_left = true :=
  Tree.checkToFrom_split_eq box30129_10_gram152_run box30129_10_gram152_left_eq box30129_10_gram152_right_eq box30129_10_gram153_checked box30129_10_gram156_checked

private def box30129_10_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram151_right.bind (run row30129Orientation.signs 9 0x2195b48587a475a481a471a498549154a451))).map Grid.toRows)
private def box30129_10_gram157_run0 : Option (Grid 12) := box30129_10_gram157_run0Rows.map Grid.ofRows
private theorem box30129_10_gram157_run0_eq : (box30129_10_gram151_right.bind (run row30129Orientation.signs 9 0x2195b48587a475a481a471a498549154a451)) = box30129_10_gram157_run0 := by decide +kernel

private theorem box30129_10_gram157_run : box30129_10_gram151_right.bind (run row30129Orientation.signs 9 0x2195b48587a475a481a471a498549154a451) = box30129_10_gram157_run0 :=
  box30129_10_gram157_run0_eq

private def box30129_10_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram157_run0 0 0 2 8 (-29295762609792) false).map Grid.toRows)
private def box30129_10_gram157_left : Option (Grid 12) := box30129_10_gram157_leftRows.map Grid.ofRows
private theorem box30129_10_gram157_left_eq : splitChild? row30129Orientation.signs box30129_10_gram157_run0 0 0 2 8 (-29295762609792) false = box30129_10_gram157_left := by decide +kernel

private def box30129_10_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram157_run0 0 0 2 8 (-29295762609792) true).map Grid.toRows)
private def box30129_10_gram157_right : Option (Grid 12) := box30129_10_gram157_rightRows.map Grid.ofRows
private theorem box30129_10_gram157_right_eq : splitChild? row30129Orientation.signs box30129_10_gram157_run0 0 0 2 8 (-29295762609792) true = box30129_10_gram157_right := by decide +kernel

private theorem box30129_10_gram158_run : box30129_10_gram157_left.bind (run row30129Orientation.signs 0 0x0) = box30129_10_gram157_left :=
  run_from_zero row30129Orientation.signs 0 box30129_10_gram157_left

private def box30129_10_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram157_left 0 0 5 8 (-54604030857070) false).map Grid.toRows)
private def box30129_10_gram158_left : Option (Grid 12) := box30129_10_gram158_leftRows.map Grid.ofRows
private theorem box30129_10_gram158_left_eq : splitChild? row30129Orientation.signs box30129_10_gram157_left 0 0 5 8 (-54604030857070) false = box30129_10_gram158_left := by decide +kernel

private def box30129_10_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_10_gram157_left 0 0 5 8 (-54604030857070) true).map Grid.toRows)
private def box30129_10_gram158_right : Option (Grid 12) := box30129_10_gram158_rightRows.map Grid.ofRows
private theorem box30129_10_gram158_right_eq : splitChild? row30129Orientation.signs box30129_10_gram157_left 0 0 5 8 (-54604030857070) true = box30129_10_gram158_right := by decide +kernel

private def box30129_10_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram158_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_10_gram159_run0 : Option (Grid 12) := box30129_10_gram159_run0Rows.map Grid.ofRows
private theorem box30129_10_gram159_run0_eq : (box30129_10_gram158_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_10_gram159_run0 := by decide +kernel

private theorem box30129_10_gram159_run : box30129_10_gram158_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_10_gram159_run0 :=
  box30129_10_gram159_run0_eq

def box30129_10_gram159 : Tree 12 := .close 1 0x8054
private theorem box30129_10_gram159_checked : box30129_10_gram159.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram158_left = true :=
  Tree.checkToFrom_close_eq box30129_10_gram159_run (by decide +kernel)

private def box30129_10_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram158_right.bind (run row30129Orientation.signs 32 0x21b661b5b265b165b184618465828152b581b25185416420612064b8b49886b560b5b185218581a4b1846582b0628152b0526052984250b1b581a451b2514251405185415021b1852185b184a18486b265b2b0628152b0526032b25185413210b185b1848152502131203210218521844251219891858152984242512174425121744251219872a5b285a2857285428591858152))).map Grid.toRows)
private def box30129_10_gram160_run0 : Option (Grid 12) := box30129_10_gram160_run0Rows.map Grid.ofRows
private theorem box30129_10_gram160_run0_eq : (box30129_10_gram158_right.bind (run row30129Orientation.signs 32 0x21b661b5b265b165b184618465828152b581b25185416420612064b8b49886b560b5b185218581a4b1846582b0628152b0526052984250b1b581a451b2514251405185415021b1852185b184a18486b265b2b0628152b0526032b25185413210b185b1848152502131203210218521844251219891858152984242512174425121744251219872a5b285a2857285428591858152)) = box30129_10_gram160_run0 := by decide +kernel

private def box30129_10_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram160_run0.bind (run row30129Orientation.signs 32 0x21b661b5b265b165b184618465828152b581b25185416420612064b8b49886b560b5b185218581a4b1846582b0628152b0526052984250b1b581a451b2514251405185415021b1852185b184a18486b265b2b062))).map Grid.toRows)
private def box30129_10_gram160_run32 : Option (Grid 12) := box30129_10_gram160_run32Rows.map Grid.ofRows
private theorem box30129_10_gram160_run32_eq : (box30129_10_gram160_run0.bind (run row30129Orientation.signs 32 0x21b661b5b265b165b184618465828152b581b25185416420612064b8b49886b560b5b185218581a4b1846582b0628152b0526052984250b1b581a451b2514251405185415021b1852185b184a18486b265b2b062)) = box30129_10_gram160_run32 := by decide +kernel

private def box30129_10_gram160_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram160_run32.bind (run row30129Orientation.signs 10 0x21b661b5b265b165b184618465828152b581b251))).map Grid.toRows)
private def box30129_10_gram160_run64 : Option (Grid 12) := box30129_10_gram160_run64Rows.map Grid.ofRows
private theorem box30129_10_gram160_run64_eq : (box30129_10_gram160_run32.bind (run row30129Orientation.signs 10 0x21b661b5b265b165b184618465828152b581b251)) = box30129_10_gram160_run64 := by decide +kernel

private theorem box30129_10_gram160_run : box30129_10_gram158_right.bind (run row30129Orientation.signs 74 0x21b661b5b265b165b184618465828152b581b25185416420612064b8b49886b560b5b185218581a4b1846582b0628152b0526052984250b1b581a451b2514251405185415021b1852185b184a18486b265b2b0628152b0526032b25185413210b185b1848152502131203210218521844251219891858152984242512174425121744251219872a5b285a2857285428591858152) = box30129_10_gram160_run64 :=
  run_from_eq row30129Orientation.signs 32 42 0x21b661b5b265b165b184618465828152b581b25185416420612064b8b49886b560b5b185218581a4b1846582b0628152b0526052984250b1b581a451b2514251405185415021b1852185b184a18486b265b2b0628152b0526032b25185413210b185b1848152502131203210218521844251219891858152984242512174425121744251219872a5b285a2857285428591858152 box30129_10_gram160_run0_eq (run_from_eq row30129Orientation.signs 32 10 0x21b661b5b265b165b184618465828152b581b25185416420612064b8b49886b560b5b185218581a4b1846582b0628152b0526052984250b1b581a451b2514251405185415021b1852185b184a18486b265b2b062 box30129_10_gram160_run32_eq (box30129_10_gram160_run64_eq))

def box30129_10_gram160 : Tree 12 := .close 74 0x21b661b5b265b165b184618465828152b581b25185416420612064b8b49886b560b5b185218581a4b1846582b0628152b0526052984250b1b581a451b2514251405185415021b1852185b184a18486b265b2b0628152b0526032b25185413210b185b1848152502131203210218521844251219891858152984242512174425121744251219872a5b285a2857285428591858152
private theorem box30129_10_gram160_checked : box30129_10_gram160.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram158_right = true :=
  Tree.checkToFrom_close_eq box30129_10_gram160_run (by decide +kernel)

def box30129_10_gram158 : Tree 12 := .split 0 0x0 5 8 (-54604030857070) box30129_10_gram159 box30129_10_gram160
private theorem box30129_10_gram158_checked : box30129_10_gram158.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram157_left = true :=
  Tree.checkToFrom_split_eq box30129_10_gram158_run box30129_10_gram158_left_eq box30129_10_gram158_right_eq box30129_10_gram159_checked box30129_10_gram160_checked

private def box30129_10_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram157_right.bind (run row30129Orientation.signs 10 0x9821219491545482918298424251219842859852))).map Grid.toRows)
private def box30129_10_gram161_run0 : Option (Grid 12) := box30129_10_gram161_run0Rows.map Grid.ofRows
private theorem box30129_10_gram161_run0_eq : (box30129_10_gram157_right.bind (run row30129Orientation.signs 10 0x9821219491545482918298424251219842859852)) = box30129_10_gram161_run0 := by decide +kernel

private theorem box30129_10_gram161_run : box30129_10_gram157_right.bind (run row30129Orientation.signs 10 0x9821219491545482918298424251219842859852) = box30129_10_gram161_run0 :=
  box30129_10_gram161_run0_eq

def box30129_10_gram161 : Tree 12 := .close 10 0x9821219491545482918298424251219842859852
private theorem box30129_10_gram161_checked : box30129_10_gram161.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram157_right = true :=
  Tree.checkToFrom_close_eq box30129_10_gram161_run (by decide +kernel)

def box30129_10_gram157 : Tree 12 := .split 9 0x2195b48587a475a481a471a498549154a451 2 8 (-29295762609792) box30129_10_gram158 box30129_10_gram161
private theorem box30129_10_gram157_checked : box30129_10_gram157.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram151_right = true :=
  Tree.checkToFrom_split_eq box30129_10_gram157_run box30129_10_gram157_left_eq box30129_10_gram157_right_eq box30129_10_gram158_checked box30129_10_gram161_checked

def box30129_10_gram151 : Tree 12 := .split 0 0x0 4 5 (161293030364916) box30129_10_gram152 box30129_10_gram157
private theorem box30129_10_gram151_checked : box30129_10_gram151.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram149_right = true :=
  Tree.checkToFrom_split_eq box30129_10_gram151_run box30129_10_gram151_left_eq box30129_10_gram151_right_eq box30129_10_gram152_checked box30129_10_gram157_checked

def box30129_10_gram149 : Tree 12 := .split 0 0x0 5 8 (-84802342849890) box30129_10_gram150 box30129_10_gram151
private theorem box30129_10_gram149_checked : box30129_10_gram149.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram148_left = true :=
  Tree.checkToFrom_split_eq box30129_10_gram149_run box30129_10_gram149_left_eq box30129_10_gram149_right_eq box30129_10_gram150_checked box30129_10_gram151_checked

private def box30129_10_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_10_gram148_right.bind (run row30129Orientation.signs 27 0x42b8b29882b5b294b4929842425142b9b49821b5b285b194219485b254829182b1529842425142a8b4982198b28598b2859291829852))).map Grid.toRows)
private def box30129_10_gram162_run0 : Option (Grid 12) := box30129_10_gram162_run0Rows.map Grid.ofRows
private theorem box30129_10_gram162_run0_eq : (box30129_10_gram148_right.bind (run row30129Orientation.signs 27 0x42b8b29882b5b294b4929842425142b9b49821b5b285b194219485b254829182b1529842425142a8b4982198b28598b2859291829852)) = box30129_10_gram162_run0 := by decide +kernel

private theorem box30129_10_gram162_run : box30129_10_gram148_right.bind (run row30129Orientation.signs 27 0x42b8b29882b5b294b4929842425142b9b49821b5b285b194219485b254829182b1529842425142a8b4982198b28598b2859291829852) = box30129_10_gram162_run0 :=
  box30129_10_gram162_run0_eq

def box30129_10_gram162 : Tree 12 := .close 27 0x42b8b29882b5b294b4929842425142b9b49821b5b285b194219485b254829182b1529842425142a8b4982198b28598b2859291829852
private theorem box30129_10_gram162_checked : box30129_10_gram162.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram148_right = true :=
  Tree.checkToFrom_close_eq box30129_10_gram162_run (by decide +kernel)

def box30129_10_gram148 : Tree 12 := .split 3 0xb48581a4a451 2 8 (6415420491205) box30129_10_gram149 box30129_10_gram162
private theorem box30129_10_gram148_checked : box30129_10_gram148.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram138_right = true :=
  Tree.checkToFrom_split_eq box30129_10_gram148_run box30129_10_gram148_left_eq box30129_10_gram148_right_eq box30129_10_gram149_checked box30129_10_gram162_checked

def box30129_10_gram138 : Tree 12 := .split 0 0x0 4 5 (117061413710058) box30129_10_gram139 box30129_10_gram148
theorem box30129_10_gram138_checked : box30129_10_gram138.checkToFrom row30129Orientation.signs (fun _ => false) box30129_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box30129_10_gram138_run box30129_10_gram138_left_eq box30129_10_gram138_right_eq box30129_10_gram139_checked box30129_10_gram148_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
