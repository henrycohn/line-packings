module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

/-! # Gram checks for row 27686 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_0_gram142_run : box27686_0_gram141_left.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram141_left :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram141_left

private def box27686_0_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram141_left 0 0 3 7 (-39161985503971) false).map Grid.toRows)
private def box27686_0_gram142_left : Option (Grid 12) := box27686_0_gram142_leftRows.map Grid.ofRows
private theorem box27686_0_gram142_left_eq : splitChild? row27686Orientation.signs box27686_0_gram141_left 0 0 3 7 (-39161985503971) false = box27686_0_gram142_left := by decide +kernel

private def box27686_0_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram141_left 0 0 3 7 (-39161985503971) true).map Grid.toRows)
private def box27686_0_gram142_right : Option (Grid 12) := box27686_0_gram142_rightRows.map Grid.ofRows
private theorem box27686_0_gram142_right_eq : splitChild? row27686Orientation.signs box27686_0_gram141_left 0 0 3 7 (-39161985503971) true = box27686_0_gram142_right := by decide +kernel

private def box27686_0_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram142_left.bind (run row27686Orientation.signs 1 0x7032))).map Grid.toRows)
private def box27686_0_gram143_run0 : Option (Grid 12) := box27686_0_gram143_run0Rows.map Grid.ofRows
private theorem box27686_0_gram143_run0_eq : (box27686_0_gram142_left.bind (run row27686Orientation.signs 1 0x7032)) = box27686_0_gram143_run0 := by decide +kernel

private theorem box27686_0_gram143_run : box27686_0_gram142_left.bind (run row27686Orientation.signs 1 0x7032) = box27686_0_gram143_run0 :=
  box27686_0_gram143_run0_eq

private def box27686_0_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram143_run0 0 0 1 7 (-61200558828428) false).map Grid.toRows)
private def box27686_0_gram143_left : Option (Grid 12) := box27686_0_gram143_leftRows.map Grid.ofRows
private theorem box27686_0_gram143_left_eq : splitChild? row27686Orientation.signs box27686_0_gram143_run0 0 0 1 7 (-61200558828428) false = box27686_0_gram143_left := by decide +kernel

private def box27686_0_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram143_run0 0 0 1 7 (-61200558828428) true).map Grid.toRows)
private def box27686_0_gram143_right : Option (Grid 12) := box27686_0_gram143_rightRows.map Grid.ofRows
private theorem box27686_0_gram143_right_eq : splitChild? row27686Orientation.signs box27686_0_gram143_run0 0 0 1 7 (-61200558828428) true = box27686_0_gram143_right := by decide +kernel

private theorem box27686_0_gram144_run : box27686_0_gram143_left.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram143_left :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram143_left

private def box27686_0_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram143_left 0 0 1 10 (61200558828427) false).map Grid.toRows)
private def box27686_0_gram144_left : Option (Grid 12) := box27686_0_gram144_leftRows.map Grid.ofRows
private theorem box27686_0_gram144_left_eq : splitChild? row27686Orientation.signs box27686_0_gram143_left 0 0 1 10 (61200558828427) false = box27686_0_gram144_left := by decide +kernel

private def box27686_0_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram143_left 0 0 1 10 (61200558828427) true).map Grid.toRows)
private def box27686_0_gram144_right : Option (Grid 12) := box27686_0_gram144_rightRows.map Grid.ofRows
private theorem box27686_0_gram144_right_eq : splitChild? row27686Orientation.signs box27686_0_gram143_left 0 0 1 10 (61200558828427) true = box27686_0_gram144_right := by decide +kernel

private theorem box27686_0_gram145_run : box27686_0_gram144_left.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram144_left :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram144_left

private def box27686_0_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram144_left 0 0 1 7 (-84995899205687) false).map Grid.toRows)
private def box27686_0_gram145_left : Option (Grid 12) := box27686_0_gram145_leftRows.map Grid.ofRows
private theorem box27686_0_gram145_left_eq : splitChild? row27686Orientation.signs box27686_0_gram144_left 0 0 1 7 (-84995899205687) false = box27686_0_gram145_left := by decide +kernel

private def box27686_0_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram144_left 0 0 1 7 (-84995899205687) true).map Grid.toRows)
private def box27686_0_gram145_right : Option (Grid 12) := box27686_0_gram145_rightRows.map Grid.ofRows
private theorem box27686_0_gram145_right_eq : splitChild? row27686Orientation.signs box27686_0_gram144_left 0 0 1 7 (-84995899205687) true = box27686_0_gram145_right := by decide +kernel

private def box27686_0_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram145_left.bind (run row27686Orientation.signs 7 0x71434371734143a7a471a3717341))).map Grid.toRows)
private def box27686_0_gram146_run0 : Option (Grid 12) := box27686_0_gram146_run0Rows.map Grid.ofRows
private theorem box27686_0_gram146_run0_eq : (box27686_0_gram145_left.bind (run row27686Orientation.signs 7 0x71434371734143a7a471a3717341)) = box27686_0_gram146_run0 := by decide +kernel

private theorem box27686_0_gram146_run : box27686_0_gram145_left.bind (run row27686Orientation.signs 7 0x71434371734143a7a471a3717341) = box27686_0_gram146_run0 :=
  box27686_0_gram146_run0_eq

def box27686_0_gram146 : Tree 12 := .close 7 0x71434371734143a7a471a3717341
private theorem box27686_0_gram146_checked : box27686_0_gram146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram145_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram146_run (by decide +kernel)

private def box27686_0_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram145_right.bind (run row27686Orientation.signs 21 0x807484938073703287a14391734198313270732084a743a7a38770949174817387a1a471a37173419731))).map Grid.toRows)
private def box27686_0_gram147_run0 : Option (Grid 12) := box27686_0_gram147_run0Rows.map Grid.ofRows
private theorem box27686_0_gram147_run0_eq : (box27686_0_gram145_right.bind (run row27686Orientation.signs 21 0x807484938073703287a14391734198313270732084a743a7a38770949174817387a1a471a37173419731)) = box27686_0_gram147_run0 := by decide +kernel

private theorem box27686_0_gram147_run : box27686_0_gram145_right.bind (run row27686Orientation.signs 21 0x807484938073703287a14391734198313270732084a743a7a38770949174817387a1a471a37173419731) = box27686_0_gram147_run0 :=
  box27686_0_gram147_run0_eq

def box27686_0_gram147 : Tree 12 := .close 21 0x807484938073703287a14391734198313270732084a743a7a38770949174817387a1a471a37173419731
private theorem box27686_0_gram147_checked : box27686_0_gram147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram145_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram147_run (by decide +kernel)

def box27686_0_gram145 : Tree 12 := .split 0 0x0 1 7 (-84995899205687) box27686_0_gram146 box27686_0_gram147
private theorem box27686_0_gram145_checked : box27686_0_gram145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram144_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram145_run box27686_0_gram145_left_eq box27686_0_gram145_right_eq box27686_0_gram146_checked box27686_0_gram147_checked

private theorem box27686_0_gram148_run : box27686_0_gram144_right.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram144_right :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram144_right

private def box27686_0_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram144_right 0 0 1 10 (84995899205686) false).map Grid.toRows)
private def box27686_0_gram148_left : Option (Grid 12) := box27686_0_gram148_leftRows.map Grid.ofRows
private theorem box27686_0_gram148_left_eq : splitChild? row27686Orientation.signs box27686_0_gram144_right 0 0 1 10 (84995899205686) false = box27686_0_gram148_left := by decide +kernel

private def box27686_0_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram144_right 0 0 1 10 (84995899205686) true).map Grid.toRows)
private def box27686_0_gram148_right : Option (Grid 12) := box27686_0_gram148_rightRows.map Grid.ofRows
private theorem box27686_0_gram148_right_eq : splitChild? row27686Orientation.signs box27686_0_gram144_right 0 0 1 10 (84995899205686) true = box27686_0_gram148_right := by decide +kernel

private def box27686_0_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram148_left.bind (run row27686Orientation.signs 7 0x317443717341437575a154a1a471))).map Grid.toRows)
private def box27686_0_gram149_run0 : Option (Grid 12) := box27686_0_gram149_run0Rows.map Grid.ofRows
private theorem box27686_0_gram149_run0_eq : (box27686_0_gram148_left.bind (run row27686Orientation.signs 7 0x317443717341437575a154a1a471)) = box27686_0_gram149_run0 := by decide +kernel

private theorem box27686_0_gram149_run : box27686_0_gram148_left.bind (run row27686Orientation.signs 7 0x317443717341437575a154a1a471) = box27686_0_gram149_run0 :=
  box27686_0_gram149_run0_eq

def box27686_0_gram149 : Tree 12 := .close 7 0x317443717341437575a154a1a471
private theorem box27686_0_gram149_checked : box27686_0_gram149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram148_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram149_run (by decide +kernel)

private def box27686_0_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram148_right.bind (run row27686Orientation.signs 7 0x317443717341437575a154a1a471))).map Grid.toRows)
private def box27686_0_gram150_run0 : Option (Grid 12) := box27686_0_gram150_run0Rows.map Grid.ofRows
private theorem box27686_0_gram150_run0_eq : (box27686_0_gram148_right.bind (run row27686Orientation.signs 7 0x317443717341437575a154a1a471)) = box27686_0_gram150_run0 := by decide +kernel

private theorem box27686_0_gram150_run : box27686_0_gram148_right.bind (run row27686Orientation.signs 7 0x317443717341437575a154a1a471) = box27686_0_gram150_run0 :=
  box27686_0_gram150_run0_eq

def box27686_0_gram150 : Tree 12 := .close 7 0x317443717341437575a154a1a471
private theorem box27686_0_gram150_checked : box27686_0_gram150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram148_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram150_run (by decide +kernel)

def box27686_0_gram148 : Tree 12 := .split 0 0x0 1 10 (84995899205686) box27686_0_gram149 box27686_0_gram150
private theorem box27686_0_gram148_checked : box27686_0_gram148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram144_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram148_run box27686_0_gram148_left_eq box27686_0_gram148_right_eq box27686_0_gram149_checked box27686_0_gram150_checked

def box27686_0_gram144 : Tree 12 := .split 0 0x0 1 10 (61200558828427) box27686_0_gram145 box27686_0_gram148
private theorem box27686_0_gram144_checked : box27686_0_gram144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram143_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram144_run box27686_0_gram144_left_eq box27686_0_gram144_right_eq box27686_0_gram145_checked box27686_0_gram148_checked

private def box27686_0_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram143_right.bind (run row27686Orientation.signs 18 0x217021303210217370327031327021307320703270313270732070327031327073207031))).map Grid.toRows)
private def box27686_0_gram151_run0 : Option (Grid 12) := box27686_0_gram151_run0Rows.map Grid.ofRows
private theorem box27686_0_gram151_run0_eq : (box27686_0_gram143_right.bind (run row27686Orientation.signs 18 0x217021303210217370327031327021307320703270313270732070327031327073207031)) = box27686_0_gram151_run0 := by decide +kernel

private theorem box27686_0_gram151_run : box27686_0_gram143_right.bind (run row27686Orientation.signs 18 0x217021303210217370327031327021307320703270313270732070327031327073207031) = box27686_0_gram151_run0 :=
  box27686_0_gram151_run0_eq

def box27686_0_gram151 : Tree 12 := .close 18 0x217021303210217370327031327021307320703270313270732070327031327073207031
private theorem box27686_0_gram151_checked : box27686_0_gram151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram143_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram151_run (by decide +kernel)

def box27686_0_gram143 : Tree 12 := .split 1 0x7032 1 7 (-61200558828428) box27686_0_gram144 box27686_0_gram151
private theorem box27686_0_gram143_checked : box27686_0_gram143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram142_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram143_run box27686_0_gram143_left_eq box27686_0_gram143_right_eq box27686_0_gram144_checked box27686_0_gram151_checked

private def box27686_0_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram142_right.bind (run row27686Orientation.signs 1 0x7032))).map Grid.toRows)
private def box27686_0_gram152_run0 : Option (Grid 12) := box27686_0_gram152_run0Rows.map Grid.ofRows
private theorem box27686_0_gram152_run0_eq : (box27686_0_gram142_right.bind (run row27686Orientation.signs 1 0x7032)) = box27686_0_gram152_run0 := by decide +kernel

private theorem box27686_0_gram152_run : box27686_0_gram142_right.bind (run row27686Orientation.signs 1 0x7032) = box27686_0_gram152_run0 :=
  box27686_0_gram152_run0_eq

private def box27686_0_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram152_run0 0 0 1 7 (-61200558828428) false).map Grid.toRows)
private def box27686_0_gram152_left : Option (Grid 12) := box27686_0_gram152_leftRows.map Grid.ofRows
private theorem box27686_0_gram152_left_eq : splitChild? row27686Orientation.signs box27686_0_gram152_run0 0 0 1 7 (-61200558828428) false = box27686_0_gram152_left := by decide +kernel

private def box27686_0_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram152_run0 0 0 1 7 (-61200558828428) true).map Grid.toRows)
private def box27686_0_gram152_right : Option (Grid 12) := box27686_0_gram152_rightRows.map Grid.ofRows
private theorem box27686_0_gram152_right_eq : splitChild? row27686Orientation.signs box27686_0_gram152_run0 0 0 1 7 (-61200558828428) true = box27686_0_gram152_right := by decide +kernel

private theorem box27686_0_gram153_run : box27686_0_gram152_left.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram152_left :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram152_left

private def box27686_0_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram152_left 0 0 1 10 (61200558828427) false).map Grid.toRows)
private def box27686_0_gram153_left : Option (Grid 12) := box27686_0_gram153_leftRows.map Grid.ofRows
private theorem box27686_0_gram153_left_eq : splitChild? row27686Orientation.signs box27686_0_gram152_left 0 0 1 10 (61200558828427) false = box27686_0_gram153_left := by decide +kernel

private def box27686_0_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram152_left 0 0 1 10 (61200558828427) true).map Grid.toRows)
private def box27686_0_gram153_right : Option (Grid 12) := box27686_0_gram153_rightRows.map Grid.ofRows
private theorem box27686_0_gram153_right_eq : splitChild? row27686Orientation.signs box27686_0_gram152_left 0 0 1 10 (61200558828427) true = box27686_0_gram153_right := by decide +kernel

private theorem box27686_0_gram154_run : box27686_0_gram153_left.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram153_left :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram153_left

private def box27686_0_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram153_left 0 0 3 7 (-14848526844376) false).map Grid.toRows)
private def box27686_0_gram154_left : Option (Grid 12) := box27686_0_gram154_leftRows.map Grid.ofRows
private theorem box27686_0_gram154_left_eq : splitChild? row27686Orientation.signs box27686_0_gram153_left 0 0 3 7 (-14848526844376) false = box27686_0_gram154_left := by decide +kernel

private def box27686_0_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram153_left 0 0 3 7 (-14848526844376) true).map Grid.toRows)
private def box27686_0_gram154_right : Option (Grid 12) := box27686_0_gram154_rightRows.map Grid.ofRows
private theorem box27686_0_gram154_right_eq : splitChild? row27686Orientation.signs box27686_0_gram153_left 0 0 3 7 (-14848526844376) true = box27686_0_gram154_right := by decide +kernel

private def box27686_0_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram154_left.bind (run row27686Orientation.signs 5 0x32702130703232707031))).map Grid.toRows)
private def box27686_0_gram155_run0 : Option (Grid 12) := box27686_0_gram155_run0Rows.map Grid.ofRows
private theorem box27686_0_gram155_run0_eq : (box27686_0_gram154_left.bind (run row27686Orientation.signs 5 0x32702130703232707031)) = box27686_0_gram155_run0 := by decide +kernel

private theorem box27686_0_gram155_run : box27686_0_gram154_left.bind (run row27686Orientation.signs 5 0x32702130703232707031) = box27686_0_gram155_run0 :=
  box27686_0_gram155_run0_eq

private def box27686_0_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram155_run0 0 0 1 7 (-84995899205687) false).map Grid.toRows)
private def box27686_0_gram155_left : Option (Grid 12) := box27686_0_gram155_leftRows.map Grid.ofRows
private theorem box27686_0_gram155_left_eq : splitChild? row27686Orientation.signs box27686_0_gram155_run0 0 0 1 7 (-84995899205687) false = box27686_0_gram155_left := by decide +kernel

private def box27686_0_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram155_run0 0 0 1 7 (-84995899205687) true).map Grid.toRows)
private def box27686_0_gram155_right : Option (Grid 12) := box27686_0_gram155_rightRows.map Grid.ofRows
private theorem box27686_0_gram155_right_eq : splitChild? row27686Orientation.signs box27686_0_gram155_run0 0 0 1 7 (-84995899205687) true = box27686_0_gram155_right := by decide +kernel

private def box27686_0_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram155_left.bind (run row27686Orientation.signs 20 0x73a8879398a19741a3419831a9839143437198319173439197419173a94197419174a471a3719731))).map Grid.toRows)
private def box27686_0_gram156_run0 : Option (Grid 12) := box27686_0_gram156_run0Rows.map Grid.ofRows
private theorem box27686_0_gram156_run0_eq : (box27686_0_gram155_left.bind (run row27686Orientation.signs 20 0x73a8879398a19741a3419831a9839143437198319173439197419173a94197419174a471a3719731)) = box27686_0_gram156_run0 := by decide +kernel

private theorem box27686_0_gram156_run : box27686_0_gram155_left.bind (run row27686Orientation.signs 20 0x73a8879398a19741a3419831a9839143437198319173439197419173a94197419174a471a3719731) = box27686_0_gram156_run0 :=
  box27686_0_gram156_run0_eq

def box27686_0_gram156 : Tree 12 := .close 20 0x73a8879398a19741a3419831a9839143437198319173439197419173a94197419174a471a3719731
private theorem box27686_0_gram156_checked : box27686_0_gram156.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram155_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram156_run (by decide +kernel)

private def box27686_0_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram155_right.bind (run row27686Orientation.signs 20 0x1094917490749783703287a14081987184719741321084a7917481732173807387a1a47197317031))).map Grid.toRows)
private def box27686_0_gram157_run0 : Option (Grid 12) := box27686_0_gram157_run0Rows.map Grid.ofRows
private theorem box27686_0_gram157_run0_eq : (box27686_0_gram155_right.bind (run row27686Orientation.signs 20 0x1094917490749783703287a14081987184719741321084a7917481732173807387a1a47197317031)) = box27686_0_gram157_run0 := by decide +kernel

private theorem box27686_0_gram157_run : box27686_0_gram155_right.bind (run row27686Orientation.signs 20 0x1094917490749783703287a14081987184719741321084a7917481732173807387a1a47197317031) = box27686_0_gram157_run0 :=
  box27686_0_gram157_run0_eq

def box27686_0_gram157 : Tree 12 := .close 20 0x1094917490749783703287a14081987184719741321084a7917481732173807387a1a47197317031
private theorem box27686_0_gram157_checked : box27686_0_gram157.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram155_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram157_run (by decide +kernel)

def box27686_0_gram155 : Tree 12 := .split 5 0x32702130703232707031 1 7 (-84995899205687) box27686_0_gram156 box27686_0_gram157
private theorem box27686_0_gram155_checked : box27686_0_gram155.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram154_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram155_run box27686_0_gram155_left_eq box27686_0_gram155_right_eq box27686_0_gram156_checked box27686_0_gram157_checked

private theorem box27686_0_gram158_run : box27686_0_gram154_right.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram154_right :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram154_right

private def box27686_0_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram154_right 0 0 1 7 (-84995899205687) false).map Grid.toRows)
private def box27686_0_gram158_left : Option (Grid 12) := box27686_0_gram158_leftRows.map Grid.ofRows
private theorem box27686_0_gram158_left_eq : splitChild? row27686Orientation.signs box27686_0_gram154_right 0 0 1 7 (-84995899205687) false = box27686_0_gram158_left := by decide +kernel

private def box27686_0_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram154_right 0 0 1 7 (-84995899205687) true).map Grid.toRows)
private def box27686_0_gram158_right : Option (Grid 12) := box27686_0_gram158_rightRows.map Grid.ofRows
private theorem box27686_0_gram158_right_eq : splitChild? row27686Orientation.signs box27686_0_gram154_right 0 0 1 7 (-84995899205687) true = box27686_0_gram158_right := by decide +kernel

private def box27686_0_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram158_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_0_gram159_run0 : Option (Grid 12) := box27686_0_gram159_run0Rows.map Grid.ofRows
private theorem box27686_0_gram159_run0_eq : (box27686_0_gram158_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_0_gram159_run0 := by decide +kernel

private theorem box27686_0_gram159_run : box27686_0_gram158_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_0_gram159_run0 :=
  box27686_0_gram159_run0_eq

private def box27686_0_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram159_run0 0 0 1 10 (37405218451168) false).map Grid.toRows)
private def box27686_0_gram159_left : Option (Grid 12) := box27686_0_gram159_leftRows.map Grid.ofRows
private theorem box27686_0_gram159_left_eq : splitChild? row27686Orientation.signs box27686_0_gram159_run0 0 0 1 10 (37405218451168) false = box27686_0_gram159_left := by decide +kernel

private def box27686_0_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram159_run0 0 0 1 10 (37405218451168) true).map Grid.toRows)
private def box27686_0_gram159_right : Option (Grid 12) := box27686_0_gram159_rightRows.map Grid.ofRows
private theorem box27686_0_gram159_right_eq : splitChild? row27686Orientation.signs box27686_0_gram159_run0 0 0 1 10 (37405218451168) true = box27686_0_gram159_right := by decide +kernel

private def box27686_0_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram159_left.bind (run row27686Orientation.signs 7 0x84909840983084a7807387a1a471))).map Grid.toRows)
private def box27686_0_gram160_run0 : Option (Grid 12) := box27686_0_gram160_run0Rows.map Grid.ofRows
private theorem box27686_0_gram160_run0_eq : (box27686_0_gram159_left.bind (run row27686Orientation.signs 7 0x84909840983084a7807387a1a471)) = box27686_0_gram160_run0 := by decide +kernel

private theorem box27686_0_gram160_run : box27686_0_gram159_left.bind (run row27686Orientation.signs 7 0x84909840983084a7807387a1a471) = box27686_0_gram160_run0 :=
  box27686_0_gram160_run0_eq

def box27686_0_gram160 : Tree 12 := .close 7 0x84909840983084a7807387a1a471
private theorem box27686_0_gram160_checked : box27686_0_gram160.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram159_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram160_run (by decide +kernel)

private def box27686_0_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram159_right.bind (run row27686Orientation.signs 13 0x849384a143719840983084a743758173807387a175a154a1a471))).map Grid.toRows)
private def box27686_0_gram161_run0 : Option (Grid 12) := box27686_0_gram161_run0Rows.map Grid.ofRows
private theorem box27686_0_gram161_run0_eq : (box27686_0_gram159_right.bind (run row27686Orientation.signs 13 0x849384a143719840983084a743758173807387a175a154a1a471)) = box27686_0_gram161_run0 := by decide +kernel

private theorem box27686_0_gram161_run : box27686_0_gram159_right.bind (run row27686Orientation.signs 13 0x849384a143719840983084a743758173807387a175a154a1a471) = box27686_0_gram161_run0 :=
  box27686_0_gram161_run0_eq

def box27686_0_gram161 : Tree 12 := .close 13 0x849384a143719840983084a743758173807387a175a154a1a471
private theorem box27686_0_gram161_checked : box27686_0_gram161.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram159_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram161_run (by decide +kernel)

def box27686_0_gram159 : Tree 12 := .split 2 0x84717031 1 10 (37405218451168) box27686_0_gram160 box27686_0_gram161
private theorem box27686_0_gram159_checked : box27686_0_gram159.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram158_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram159_run box27686_0_gram159_left_eq box27686_0_gram159_right_eq box27686_0_gram160_checked box27686_0_gram161_checked

private def box27686_0_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram158_right.bind (run row27686Orientation.signs 13 0x981091749783807387a19840983084a78173807387a1a4718471))).map Grid.toRows)
private def box27686_0_gram162_run0 : Option (Grid 12) := box27686_0_gram162_run0Rows.map Grid.ofRows
private theorem box27686_0_gram162_run0_eq : (box27686_0_gram158_right.bind (run row27686Orientation.signs 13 0x981091749783807387a19840983084a78173807387a1a4718471)) = box27686_0_gram162_run0 := by decide +kernel

private theorem box27686_0_gram162_run : box27686_0_gram158_right.bind (run row27686Orientation.signs 13 0x981091749783807387a19840983084a78173807387a1a4718471) = box27686_0_gram162_run0 :=
  box27686_0_gram162_run0_eq

def box27686_0_gram162 : Tree 12 := .close 13 0x981091749783807387a19840983084a78173807387a1a4718471
private theorem box27686_0_gram162_checked : box27686_0_gram162.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram158_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram162_run (by decide +kernel)

def box27686_0_gram158 : Tree 12 := .split 0 0x0 1 7 (-84995899205687) box27686_0_gram159 box27686_0_gram162
private theorem box27686_0_gram158_checked : box27686_0_gram158.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram154_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram158_run box27686_0_gram158_left_eq box27686_0_gram158_right_eq box27686_0_gram159_checked box27686_0_gram162_checked

def box27686_0_gram154 : Tree 12 := .split 0 0x0 3 7 (-14848526844376) box27686_0_gram155 box27686_0_gram158
private theorem box27686_0_gram154_checked : box27686_0_gram154.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram153_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram154_run box27686_0_gram154_left_eq box27686_0_gram154_right_eq box27686_0_gram155_checked box27686_0_gram158_checked

private theorem box27686_0_gram163_run : box27686_0_gram153_right.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram153_right :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram153_right

private def box27686_0_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram153_right 0 0 3 7 (-14848526844376) false).map Grid.toRows)
private def box27686_0_gram163_left : Option (Grid 12) := box27686_0_gram163_leftRows.map Grid.ofRows
private theorem box27686_0_gram163_left_eq : splitChild? row27686Orientation.signs box27686_0_gram153_right 0 0 3 7 (-14848526844376) false = box27686_0_gram163_left := by decide +kernel

private def box27686_0_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram153_right 0 0 3 7 (-14848526844376) true).map Grid.toRows)
private def box27686_0_gram163_right : Option (Grid 12) := box27686_0_gram163_rightRows.map Grid.ofRows
private theorem box27686_0_gram163_right_eq : splitChild? row27686Orientation.signs box27686_0_gram153_right 0 0 3 7 (-14848526844376) true = box27686_0_gram163_right := by decide +kernel

private def box27686_0_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram163_left.bind (run row27686Orientation.signs 3 0x703232707031))).map Grid.toRows)
private def box27686_0_gram164_run0 : Option (Grid 12) := box27686_0_gram164_run0Rows.map Grid.ofRows
private theorem box27686_0_gram164_run0_eq : (box27686_0_gram163_left.bind (run row27686Orientation.signs 3 0x703232707031)) = box27686_0_gram164_run0 := by decide +kernel

private theorem box27686_0_gram164_run : box27686_0_gram163_left.bind (run row27686Orientation.signs 3 0x703232707031) = box27686_0_gram164_run0 :=
  box27686_0_gram164_run0_eq

private def box27686_0_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram164_run0 0 0 1 10 (84995899205686) false).map Grid.toRows)
private def box27686_0_gram164_left : Option (Grid 12) := box27686_0_gram164_leftRows.map Grid.ofRows
private theorem box27686_0_gram164_left_eq : splitChild? row27686Orientation.signs box27686_0_gram164_run0 0 0 1 10 (84995899205686) false = box27686_0_gram164_left := by decide +kernel

private def box27686_0_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram164_run0 0 0 1 10 (84995899205686) true).map Grid.toRows)
private def box27686_0_gram164_right : Option (Grid 12) := box27686_0_gram164_rightRows.map Grid.ofRows
private theorem box27686_0_gram164_right_eq : splitChild? row27686Orientation.signs box27686_0_gram164_run0 0 0 1 10 (84995899205686) true = box27686_0_gram164_right := by decide +kernel

private def box27686_0_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram164_left.bind (run row27686Orientation.signs 32 0x8074849370838073703287a1809140919871847187413270917481748493978387a184719840981084a7849381738073914387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_0_gram165_run0 : Option (Grid 12) := box27686_0_gram165_run0Rows.map Grid.ofRows
private theorem box27686_0_gram165_run0_eq : (box27686_0_gram164_left.bind (run row27686Orientation.signs 32 0x8074849370838073703287a1809140919871847187413270917481748493978387a184719840981084a7849381738073914387a14371437587a375a154a1a471a371)) = box27686_0_gram165_run0 := by decide +kernel

private def box27686_0_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram165_run0.bind (run row27686Orientation.signs 1 0x8074))).map Grid.toRows)
private def box27686_0_gram165_run32 : Option (Grid 12) := box27686_0_gram165_run32Rows.map Grid.ofRows
private theorem box27686_0_gram165_run32_eq : (box27686_0_gram165_run0.bind (run row27686Orientation.signs 1 0x8074)) = box27686_0_gram165_run32 := by decide +kernel

private theorem box27686_0_gram165_run : box27686_0_gram164_left.bind (run row27686Orientation.signs 33 0x8074849370838073703287a1809140919871847187413270917481748493978387a184719840981084a7849381738073914387a14371437587a375a154a1a471a371) = box27686_0_gram165_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x8074849370838073703287a1809140919871847187413270917481748493978387a184719840981084a7849381738073914387a14371437587a375a154a1a471a371 box27686_0_gram165_run0_eq (box27686_0_gram165_run32_eq)

def box27686_0_gram165 : Tree 12 := .close 33 0x8074849370838073703287a1809140919871847187413270917481748493978387a184719840981084a7849381738073914387a14371437587a375a154a1a471a371
private theorem box27686_0_gram165_checked : box27686_0_gram165.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram164_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram165_run (by decide +kernel)

private def box27686_0_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram164_right.bind (run row27686Orientation.signs 32 0x73207094978387a17320709471848174849397839083987387a180914371974198107184917484939783817387a19871974184a791749783817387a19840914084a78493817380739853954387a185a19541403185738173914387a153714371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_0_gram166_run0 : Option (Grid 12) := box27686_0_gram166_run0Rows.map Grid.ofRows
private theorem box27686_0_gram166_run0_eq : (box27686_0_gram164_right.bind (run row27686Orientation.signs 32 0x73207094978387a17320709471848174849397839083987387a180914371974198107184917484939783817387a19871974184a791749783817387a19840914084a78493817380739853954387a185a19541403185738173914387a153714371437587a375a154a1a471a371)) = box27686_0_gram166_run0 := by decide +kernel

private def box27686_0_gram166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram166_run0.bind (run row27686Orientation.signs 22 0x73207094978387a17320709471848174849397839083987387a1809143719741981071849174849397838173))).map Grid.toRows)
private def box27686_0_gram166_run32 : Option (Grid 12) := box27686_0_gram166_run32Rows.map Grid.ofRows
private theorem box27686_0_gram166_run32_eq : (box27686_0_gram166_run0.bind (run row27686Orientation.signs 22 0x73207094978387a17320709471848174849397839083987387a1809143719741981071849174849397838173)) = box27686_0_gram166_run32 := by decide +kernel

private theorem box27686_0_gram166_run : box27686_0_gram164_right.bind (run row27686Orientation.signs 54 0x73207094978387a17320709471848174849397839083987387a180914371974198107184917484939783817387a19871974184a791749783817387a19840914084a78493817380739853954387a185a19541403185738173914387a153714371437587a375a154a1a471a371) = box27686_0_gram166_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x73207094978387a17320709471848174849397839083987387a180914371974198107184917484939783817387a19871974184a791749783817387a19840914084a78493817380739853954387a185a19541403185738173914387a153714371437587a375a154a1a471a371 box27686_0_gram166_run0_eq (box27686_0_gram166_run32_eq)

def box27686_0_gram166 : Tree 12 := .close 54 0x73207094978387a17320709471848174849397839083987387a180914371974198107184917484939783817387a19871974184a791749783817387a19840914084a78493817380739853954387a185a19541403185738173914387a153714371437587a375a154a1a471a371
private theorem box27686_0_gram166_checked : box27686_0_gram166.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram164_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram166_run (by decide +kernel)

def box27686_0_gram164 : Tree 12 := .split 3 0x703232707031 1 10 (84995899205686) box27686_0_gram165 box27686_0_gram166
private theorem box27686_0_gram164_checked : box27686_0_gram164.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram163_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram164_run box27686_0_gram164_left_eq box27686_0_gram164_right_eq box27686_0_gram165_checked box27686_0_gram166_checked

private theorem box27686_0_gram167_run : box27686_0_gram163_right.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram163_right :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram163_right

private def box27686_0_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram163_right 0 0 1 10 (84995899205686) false).map Grid.toRows)
private def box27686_0_gram167_left : Option (Grid 12) := box27686_0_gram167_leftRows.map Grid.ofRows
private theorem box27686_0_gram167_left_eq : splitChild? row27686Orientation.signs box27686_0_gram163_right 0 0 1 10 (84995899205686) false = box27686_0_gram167_left := by decide +kernel

private def box27686_0_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram163_right 0 0 1 10 (84995899205686) true).map Grid.toRows)
private def box27686_0_gram167_right : Option (Grid 12) := box27686_0_gram167_rightRows.map Grid.ofRows
private theorem box27686_0_gram167_right_eq : splitChild? row27686Orientation.signs box27686_0_gram163_right 0 0 1 10 (84995899205686) true = box27686_0_gram167_right := by decide +kernel

private def box27686_0_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram167_left.bind (run row27686Orientation.signs 27 0xa87187418490819098107184917484939783807387a184719840981084a78173807387a187a3a341849391434371437575a154a1a471))).map Grid.toRows)
private def box27686_0_gram168_run0 : Option (Grid 12) := box27686_0_gram168_run0Rows.map Grid.ofRows
private theorem box27686_0_gram168_run0_eq : (box27686_0_gram167_left.bind (run row27686Orientation.signs 27 0xa87187418490819098107184917484939783807387a184719840981084a78173807387a187a3a341849391434371437575a154a1a471)) = box27686_0_gram168_run0 := by decide +kernel

private theorem box27686_0_gram168_run : box27686_0_gram167_left.bind (run row27686Orientation.signs 27 0xa87187418490819098107184917484939783807387a184719840981084a78173807387a187a3a341849391434371437575a154a1a471) = box27686_0_gram168_run0 :=
  box27686_0_gram168_run0_eq

def box27686_0_gram168 : Tree 12 := .close 27 0xa87187418490819098107184917484939783807387a184719840981084a78173807387a187a3a341849391434371437575a154a1a471
private theorem box27686_0_gram168_checked : box27686_0_gram168.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram167_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram168_run (by decide +kernel)

private def box27686_0_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram167_right.bind (run row27686Orientation.signs 7 0x87a3a3414371437575a154a1a471))).map Grid.toRows)
private def box27686_0_gram169_run0 : Option (Grid 12) := box27686_0_gram169_run0Rows.map Grid.ofRows
private theorem box27686_0_gram169_run0_eq : (box27686_0_gram167_right.bind (run row27686Orientation.signs 7 0x87a3a3414371437575a154a1a471)) = box27686_0_gram169_run0 := by decide +kernel

private theorem box27686_0_gram169_run : box27686_0_gram167_right.bind (run row27686Orientation.signs 7 0x87a3a3414371437575a154a1a471) = box27686_0_gram169_run0 :=
  box27686_0_gram169_run0_eq

private def box27686_0_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram169_run0 0 0 1 7 (-84995899205687) false).map Grid.toRows)
private def box27686_0_gram169_left : Option (Grid 12) := box27686_0_gram169_leftRows.map Grid.ofRows
private theorem box27686_0_gram169_left_eq : splitChild? row27686Orientation.signs box27686_0_gram169_run0 0 0 1 7 (-84995899205687) false = box27686_0_gram169_left := by decide +kernel

private def box27686_0_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram169_run0 0 0 1 7 (-84995899205687) true).map Grid.toRows)
private def box27686_0_gram169_right : Option (Grid 12) := box27686_0_gram169_rightRows.map Grid.ofRows
private theorem box27686_0_gram169_right_eq : splitChild? row27686Orientation.signs box27686_0_gram169_run0 0 0 1 7 (-84995899205687) true = box27686_0_gram169_right := by decide +kernel

private def box27686_0_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram169_left.bind (run row27686Orientation.signs 13 0x8174849387a1984084738173807387a1403187a38493a3714371))).map Grid.toRows)
private def box27686_0_gram170_run0 : Option (Grid 12) := box27686_0_gram170_run0Rows.map Grid.ofRows
private theorem box27686_0_gram170_run0_eq : (box27686_0_gram169_left.bind (run row27686Orientation.signs 13 0x8174849387a1984084738173807387a1403187a38493a3714371)) = box27686_0_gram170_run0 := by decide +kernel

private theorem box27686_0_gram170_run : box27686_0_gram169_left.bind (run row27686Orientation.signs 13 0x8174849387a1984084738173807387a1403187a38493a3714371) = box27686_0_gram170_run0 :=
  box27686_0_gram170_run0_eq

def box27686_0_gram170 : Tree 12 := .close 13 0x8174849387a1984084738173807387a1403187a38493a3714371
private theorem box27686_0_gram170_checked : box27686_0_gram170.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram169_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram170_run (by decide +kernel)

private def box27686_0_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram169_right.bind (run row27686Orientation.signs 19 0x8174849387a143919874917481748493978387a1847197419810847381738073914387a14371))).map Grid.toRows)
private def box27686_0_gram171_run0 : Option (Grid 12) := box27686_0_gram171_run0Rows.map Grid.ofRows
private theorem box27686_0_gram171_run0_eq : (box27686_0_gram169_right.bind (run row27686Orientation.signs 19 0x8174849387a143919874917481748493978387a1847197419810847381738073914387a14371)) = box27686_0_gram171_run0 := by decide +kernel

private theorem box27686_0_gram171_run : box27686_0_gram169_right.bind (run row27686Orientation.signs 19 0x8174849387a143919874917481748493978387a1847197419810847381738073914387a14371) = box27686_0_gram171_run0 :=
  box27686_0_gram171_run0_eq

def box27686_0_gram171 : Tree 12 := .close 19 0x8174849387a143919874917481748493978387a1847197419810847381738073914387a14371
private theorem box27686_0_gram171_checked : box27686_0_gram171.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram169_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram171_run (by decide +kernel)

def box27686_0_gram169 : Tree 12 := .split 7 0x87a3a3414371437575a154a1a471 1 7 (-84995899205687) box27686_0_gram170 box27686_0_gram171
private theorem box27686_0_gram169_checked : box27686_0_gram169.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram167_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram169_run box27686_0_gram169_left_eq box27686_0_gram169_right_eq box27686_0_gram170_checked box27686_0_gram171_checked

def box27686_0_gram167 : Tree 12 := .split 0 0x0 1 10 (84995899205686) box27686_0_gram168 box27686_0_gram169
private theorem box27686_0_gram167_checked : box27686_0_gram167.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram163_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram167_run box27686_0_gram167_left_eq box27686_0_gram167_right_eq box27686_0_gram168_checked box27686_0_gram169_checked

def box27686_0_gram163 : Tree 12 := .split 0 0x0 3 7 (-14848526844376) box27686_0_gram164 box27686_0_gram167
private theorem box27686_0_gram163_checked : box27686_0_gram163.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram153_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram163_run box27686_0_gram163_left_eq box27686_0_gram163_right_eq box27686_0_gram164_checked box27686_0_gram167_checked

def box27686_0_gram153 : Tree 12 := .split 0 0x0 1 10 (61200558828427) box27686_0_gram154 box27686_0_gram163
private theorem box27686_0_gram153_checked : box27686_0_gram153.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram152_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram153_run box27686_0_gram153_left_eq box27686_0_gram153_right_eq box27686_0_gram154_checked box27686_0_gram163_checked

private def box27686_0_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram152_right.bind (run row27686Orientation.signs 32 0x409898b698738073967287a18091847197314031862196b8927491748493978398738273817387a1427197318621732121309810321082738173217380739143713287a187a3a371437142317321213032102173437271322130321042a72173a471a2714231732121303210a2732173713273212130321021732130321021733271732121303210217332707031))).map Grid.toRows)
private def box27686_0_gram172_run0 : Option (Grid 12) := box27686_0_gram172_run0Rows.map Grid.ofRows
private theorem box27686_0_gram172_run0_eq : (box27686_0_gram152_right.bind (run row27686Orientation.signs 32 0x409898b698738073967287a18091847197314031862196b8927491748493978398738273817387a1427197318621732121309810321082738173217380739143713287a187a3a371437142317321213032102173437271322130321042a72173a471a2714231732121303210a2732173713273212130321021732130321021733271732121303210217332707031)) = box27686_0_gram172_run0 := by decide +kernel

private def box27686_0_gram172_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram172_run0.bind (run row27686Orientation.signs 32 0x409898b698738073967287a18091847197314031862196b8927491748493978398738273817387a1427197318621732121309810321082738173217380739143713287a187a3a371437142317321))).map Grid.toRows)
private def box27686_0_gram172_run32 : Option (Grid 12) := box27686_0_gram172_run32Rows.map Grid.ofRows
private theorem box27686_0_gram172_run32_eq : (box27686_0_gram172_run0.bind (run row27686Orientation.signs 32 0x409898b698738073967287a18091847197314031862196b8927491748493978398738273817387a1427197318621732121309810321082738173217380739143713287a187a3a371437142317321)) = box27686_0_gram172_run32 := by decide +kernel

private def box27686_0_gram172_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram172_run32.bind (run row27686Orientation.signs 7 0x409898b698738073967287a18091))).map Grid.toRows)
private def box27686_0_gram172_run64 : Option (Grid 12) := box27686_0_gram172_run64Rows.map Grid.ofRows
private theorem box27686_0_gram172_run64_eq : (box27686_0_gram172_run32.bind (run row27686Orientation.signs 7 0x409898b698738073967287a18091)) = box27686_0_gram172_run64 := by decide +kernel

private theorem box27686_0_gram172_run : box27686_0_gram152_right.bind (run row27686Orientation.signs 71 0x409898b698738073967287a18091847197314031862196b8927491748493978398738273817387a1427197318621732121309810321082738173217380739143713287a187a3a371437142317321213032102173437271322130321042a72173a471a2714231732121303210a2732173713273212130321021732130321021733271732121303210217332707031) = box27686_0_gram172_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x409898b698738073967287a18091847197314031862196b8927491748493978398738273817387a1427197318621732121309810321082738173217380739143713287a187a3a371437142317321213032102173437271322130321042a72173a471a2714231732121303210a2732173713273212130321021732130321021733271732121303210217332707031 box27686_0_gram172_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x409898b698738073967287a18091847197314031862196b8927491748493978398738273817387a1427197318621732121309810321082738173217380739143713287a187a3a371437142317321 box27686_0_gram172_run32_eq (box27686_0_gram172_run64_eq))

def box27686_0_gram172 : Tree 12 := .close 71 0x409898b698738073967287a18091847197314031862196b8927491748493978398738273817387a1427197318621732121309810321082738173217380739143713287a187a3a371437142317321213032102173437271322130321042a72173a471a2714231732121303210a2732173713273212130321021732130321021733271732121303210217332707031
private theorem box27686_0_gram172_checked : box27686_0_gram172.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram152_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram172_run (by decide +kernel)

def box27686_0_gram152 : Tree 12 := .split 1 0x7032 1 7 (-61200558828428) box27686_0_gram153 box27686_0_gram172
private theorem box27686_0_gram152_checked : box27686_0_gram152.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram142_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram152_run box27686_0_gram152_left_eq box27686_0_gram152_right_eq box27686_0_gram153_checked box27686_0_gram172_checked

def box27686_0_gram142 : Tree 12 := .split 0 0x0 3 7 (-39161985503971) box27686_0_gram143 box27686_0_gram152
theorem box27686_0_gram142_checked : box27686_0_gram142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram141_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram142_run box27686_0_gram142_left_eq box27686_0_gram142_right_eq box27686_0_gram143_checked box27686_0_gram152_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
