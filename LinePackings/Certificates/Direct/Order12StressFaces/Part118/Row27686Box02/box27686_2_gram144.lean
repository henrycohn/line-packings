module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

/-! # Gram checks for row 27686 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_2_gram144_run : box27686_2_gram143_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram143_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram143_left

private def box27686_2_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram143_left 0 0 3 7 (-38262903259016) false).map Grid.toRows)
private def box27686_2_gram144_left : Option (Grid 12) := box27686_2_gram144_leftRows.map Grid.ofRows
private theorem box27686_2_gram144_left_eq : splitChild? row27686Orientation.signs box27686_2_gram143_left 0 0 3 7 (-38262903259016) false = box27686_2_gram144_left := by decide +kernel

private def box27686_2_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram143_left 0 0 3 7 (-38262903259016) true).map Grid.toRows)
private def box27686_2_gram144_right : Option (Grid 12) := box27686_2_gram144_rightRows.map Grid.ofRows
private theorem box27686_2_gram144_right_eq : splitChild? row27686Orientation.signs box27686_2_gram143_left 0 0 3 7 (-38262903259016) true = box27686_2_gram144_right := by decide +kernel

private def box27686_2_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram144_left.bind (run row27686Orientation.signs 1 0x7032))).map Grid.toRows)
private def box27686_2_gram145_run0 : Option (Grid 12) := box27686_2_gram145_run0Rows.map Grid.ofRows
private theorem box27686_2_gram145_run0_eq : (box27686_2_gram144_left.bind (run row27686Orientation.signs 1 0x7032)) = box27686_2_gram145_run0 := by decide +kernel

private theorem box27686_2_gram145_run : box27686_2_gram144_left.bind (run row27686Orientation.signs 1 0x7032) = box27686_2_gram145_run0 :=
  box27686_2_gram145_run0_eq

private def box27686_2_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram145_run0 0 0 1 7 (-62096059921958) false).map Grid.toRows)
private def box27686_2_gram145_left : Option (Grid 12) := box27686_2_gram145_leftRows.map Grid.ofRows
private theorem box27686_2_gram145_left_eq : splitChild? row27686Orientation.signs box27686_2_gram145_run0 0 0 1 7 (-62096059921958) false = box27686_2_gram145_left := by decide +kernel

private def box27686_2_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram145_run0 0 0 1 7 (-62096059921958) true).map Grid.toRows)
private def box27686_2_gram145_right : Option (Grid 12) := box27686_2_gram145_rightRows.map Grid.ofRows
private theorem box27686_2_gram145_right_eq : splitChild? row27686Orientation.signs box27686_2_gram145_run0 0 0 1 7 (-62096059921958) true = box27686_2_gram145_right := by decide +kernel

private theorem box27686_2_gram146_run : box27686_2_gram145_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram145_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram145_left

private def box27686_2_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram145_left 0 0 1 10 (62096059921958) false).map Grid.toRows)
private def box27686_2_gram146_left : Option (Grid 12) := box27686_2_gram146_leftRows.map Grid.ofRows
private theorem box27686_2_gram146_left_eq : splitChild? row27686Orientation.signs box27686_2_gram145_left 0 0 1 10 (62096059921958) false = box27686_2_gram146_left := by decide +kernel

private def box27686_2_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram145_left 0 0 1 10 (62096059921958) true).map Grid.toRows)
private def box27686_2_gram146_right : Option (Grid 12) := box27686_2_gram146_rightRows.map Grid.ofRows
private theorem box27686_2_gram146_right_eq : splitChild? row27686Orientation.signs box27686_2_gram145_left 0 0 1 10 (62096059921958) true = box27686_2_gram146_right := by decide +kernel

private theorem box27686_2_gram147_run : box27686_2_gram146_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram146_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram146_left

private def box27686_2_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram146_left 0 0 1 7 (-85803722768117) false).map Grid.toRows)
private def box27686_2_gram147_left : Option (Grid 12) := box27686_2_gram147_leftRows.map Grid.ofRows
private theorem box27686_2_gram147_left_eq : splitChild? row27686Orientation.signs box27686_2_gram146_left 0 0 1 7 (-85803722768117) false = box27686_2_gram147_left := by decide +kernel

private def box27686_2_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram146_left 0 0 1 7 (-85803722768117) true).map Grid.toRows)
private def box27686_2_gram147_right : Option (Grid 12) := box27686_2_gram147_rightRows.map Grid.ofRows
private theorem box27686_2_gram147_right_eq : splitChild? row27686Orientation.signs box27686_2_gram146_left 0 0 1 7 (-85803722768117) true = box27686_2_gram147_right := by decide +kernel

private def box27686_2_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram147_left.bind (run row27686Orientation.signs 7 0x71434371734143a7a471a3717341))).map Grid.toRows)
private def box27686_2_gram148_run0 : Option (Grid 12) := box27686_2_gram148_run0Rows.map Grid.ofRows
private theorem box27686_2_gram148_run0_eq : (box27686_2_gram147_left.bind (run row27686Orientation.signs 7 0x71434371734143a7a471a3717341)) = box27686_2_gram148_run0 := by decide +kernel

private theorem box27686_2_gram148_run : box27686_2_gram147_left.bind (run row27686Orientation.signs 7 0x71434371734143a7a471a3717341) = box27686_2_gram148_run0 :=
  box27686_2_gram148_run0_eq

def box27686_2_gram148 : Tree 12 := .close 7 0x71434371734143a7a471a3717341
private theorem box27686_2_gram148_checked : box27686_2_gram148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram147_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram148_run (by decide +kernel)

private def box27686_2_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram147_right.bind (run row27686Orientation.signs 22 0x807484938073703287a143918091847173419831327084a743a7a38770949174817387a1a471a37173419731))).map Grid.toRows)
private def box27686_2_gram149_run0 : Option (Grid 12) := box27686_2_gram149_run0Rows.map Grid.ofRows
private theorem box27686_2_gram149_run0_eq : (box27686_2_gram147_right.bind (run row27686Orientation.signs 22 0x807484938073703287a143918091847173419831327084a743a7a38770949174817387a1a471a37173419731)) = box27686_2_gram149_run0 := by decide +kernel

private theorem box27686_2_gram149_run : box27686_2_gram147_right.bind (run row27686Orientation.signs 22 0x807484938073703287a143918091847173419831327084a743a7a38770949174817387a1a471a37173419731) = box27686_2_gram149_run0 :=
  box27686_2_gram149_run0_eq

def box27686_2_gram149 : Tree 12 := .close 22 0x807484938073703287a143918091847173419831327084a743a7a38770949174817387a1a471a37173419731
private theorem box27686_2_gram149_checked : box27686_2_gram149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram147_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram149_run (by decide +kernel)

def box27686_2_gram147 : Tree 12 := .split 0 0x0 1 7 (-85803722768117) box27686_2_gram148 box27686_2_gram149
private theorem box27686_2_gram147_checked : box27686_2_gram147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram146_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram147_run box27686_2_gram147_left_eq box27686_2_gram147_right_eq box27686_2_gram148_checked box27686_2_gram149_checked

private def box27686_2_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram146_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_2_gram150_run0 : Option (Grid 12) := box27686_2_gram150_run0Rows.map Grid.ofRows
private theorem box27686_2_gram150_run0_eq : (box27686_2_gram146_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_2_gram150_run0 := by decide +kernel

private theorem box27686_2_gram150_run : box27686_2_gram146_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_2_gram150_run0 :=
  box27686_2_gram150_run0_eq

private def box27686_2_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram150_run0 0 0 1 7 (-85803722768117) false).map Grid.toRows)
private def box27686_2_gram150_left : Option (Grid 12) := box27686_2_gram150_leftRows.map Grid.ofRows
private theorem box27686_2_gram150_left_eq : splitChild? row27686Orientation.signs box27686_2_gram150_run0 0 0 1 7 (-85803722768117) false = box27686_2_gram150_left := by decide +kernel

private def box27686_2_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram150_run0 0 0 1 7 (-85803722768117) true).map Grid.toRows)
private def box27686_2_gram150_right : Option (Grid 12) := box27686_2_gram150_rightRows.map Grid.ofRows
private theorem box27686_2_gram150_right_eq : splitChild? row27686Orientation.signs box27686_2_gram150_run0 0 0 1 7 (-85803722768117) true = box27686_2_gram150_right := by decide +kernel

private def box27686_2_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram150_left.bind (run row27686Orientation.signs 3 0x734143755471))).map Grid.toRows)
private def box27686_2_gram151_run0 : Option (Grid 12) := box27686_2_gram151_run0Rows.map Grid.ofRows
private theorem box27686_2_gram151_run0_eq : (box27686_2_gram150_left.bind (run row27686Orientation.signs 3 0x734143755471)) = box27686_2_gram151_run0 := by decide +kernel

private theorem box27686_2_gram151_run : box27686_2_gram150_left.bind (run row27686Orientation.signs 3 0x734143755471) = box27686_2_gram151_run0 :=
  box27686_2_gram151_run0_eq

def box27686_2_gram151 : Tree 12 := .close 3 0x734143755471
private theorem box27686_2_gram151_checked : box27686_2_gram151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram150_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram151_run (by decide +kernel)

private def box27686_2_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram150_right.bind (run row27686Orientation.signs 8 0x7341437575a375a154a1a47153717341))).map Grid.toRows)
private def box27686_2_gram152_run0 : Option (Grid 12) := box27686_2_gram152_run0Rows.map Grid.ofRows
private theorem box27686_2_gram152_run0_eq : (box27686_2_gram150_right.bind (run row27686Orientation.signs 8 0x7341437575a375a154a1a47153717341)) = box27686_2_gram152_run0 := by decide +kernel

private theorem box27686_2_gram152_run : box27686_2_gram150_right.bind (run row27686Orientation.signs 8 0x7341437575a375a154a1a47153717341) = box27686_2_gram152_run0 :=
  box27686_2_gram152_run0_eq

def box27686_2_gram152 : Tree 12 := .close 8 0x7341437575a375a154a1a47153717341
private theorem box27686_2_gram152_checked : box27686_2_gram152.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram150_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram152_run (by decide +kernel)

def box27686_2_gram150 : Tree 12 := .split 1 0x75a1 1 7 (-85803722768117) box27686_2_gram151 box27686_2_gram152
private theorem box27686_2_gram150_checked : box27686_2_gram150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram146_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram150_run box27686_2_gram150_left_eq box27686_2_gram150_right_eq box27686_2_gram151_checked box27686_2_gram152_checked

def box27686_2_gram146 : Tree 12 := .split 0 0x0 1 10 (62096059921958) box27686_2_gram147 box27686_2_gram150
private theorem box27686_2_gram146_checked : box27686_2_gram146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram145_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram146_run box27686_2_gram146_left_eq box27686_2_gram146_right_eq box27686_2_gram147_checked box27686_2_gram150_checked

private def box27686_2_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram145_right.bind (run row27686Orientation.signs 16 0x7321213032102173327021307320703270313270732070327031327073207031))).map Grid.toRows)
private def box27686_2_gram153_run0 : Option (Grid 12) := box27686_2_gram153_run0Rows.map Grid.ofRows
private theorem box27686_2_gram153_run0_eq : (box27686_2_gram145_right.bind (run row27686Orientation.signs 16 0x7321213032102173327021307320703270313270732070327031327073207031)) = box27686_2_gram153_run0 := by decide +kernel

private theorem box27686_2_gram153_run : box27686_2_gram145_right.bind (run row27686Orientation.signs 16 0x7321213032102173327021307320703270313270732070327031327073207031) = box27686_2_gram153_run0 :=
  box27686_2_gram153_run0_eq

def box27686_2_gram153 : Tree 12 := .close 16 0x7321213032102173327021307320703270313270732070327031327073207031
private theorem box27686_2_gram153_checked : box27686_2_gram153.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram145_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram153_run (by decide +kernel)

def box27686_2_gram145 : Tree 12 := .split 1 0x7032 1 7 (-62096059921958) box27686_2_gram146 box27686_2_gram153
private theorem box27686_2_gram145_checked : box27686_2_gram145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram144_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram145_run box27686_2_gram145_left_eq box27686_2_gram145_right_eq box27686_2_gram146_checked box27686_2_gram153_checked

private def box27686_2_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram144_right.bind (run row27686Orientation.signs 1 0x7032))).map Grid.toRows)
private def box27686_2_gram154_run0 : Option (Grid 12) := box27686_2_gram154_run0Rows.map Grid.ofRows
private theorem box27686_2_gram154_run0_eq : (box27686_2_gram144_right.bind (run row27686Orientation.signs 1 0x7032)) = box27686_2_gram154_run0 := by decide +kernel

private theorem box27686_2_gram154_run : box27686_2_gram144_right.bind (run row27686Orientation.signs 1 0x7032) = box27686_2_gram154_run0 :=
  box27686_2_gram154_run0_eq

private def box27686_2_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram154_run0 0 0 1 7 (-62096059921958) false).map Grid.toRows)
private def box27686_2_gram154_left : Option (Grid 12) := box27686_2_gram154_leftRows.map Grid.ofRows
private theorem box27686_2_gram154_left_eq : splitChild? row27686Orientation.signs box27686_2_gram154_run0 0 0 1 7 (-62096059921958) false = box27686_2_gram154_left := by decide +kernel

private def box27686_2_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram154_run0 0 0 1 7 (-62096059921958) true).map Grid.toRows)
private def box27686_2_gram154_right : Option (Grid 12) := box27686_2_gram154_rightRows.map Grid.ofRows
private theorem box27686_2_gram154_right_eq : splitChild? row27686Orientation.signs box27686_2_gram154_run0 0 0 1 7 (-62096059921958) true = box27686_2_gram154_right := by decide +kernel

private theorem box27686_2_gram155_run : box27686_2_gram154_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram154_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram154_left

private def box27686_2_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram154_left 0 0 1 10 (62096059921958) false).map Grid.toRows)
private def box27686_2_gram155_left : Option (Grid 12) := box27686_2_gram155_leftRows.map Grid.ofRows
private theorem box27686_2_gram155_left_eq : splitChild? row27686Orientation.signs box27686_2_gram154_left 0 0 1 10 (62096059921958) false = box27686_2_gram155_left := by decide +kernel

private def box27686_2_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram154_left 0 0 1 10 (62096059921958) true).map Grid.toRows)
private def box27686_2_gram155_right : Option (Grid 12) := box27686_2_gram155_rightRows.map Grid.ofRows
private theorem box27686_2_gram155_right_eq : splitChild? row27686Orientation.signs box27686_2_gram154_left 0 0 1 10 (62096059921958) true = box27686_2_gram155_right := by decide +kernel

private theorem box27686_2_gram156_run : box27686_2_gram155_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram155_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram155_left

private def box27686_2_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram155_left 0 0 3 7 (-14002409233223) false).map Grid.toRows)
private def box27686_2_gram156_left : Option (Grid 12) := box27686_2_gram156_leftRows.map Grid.ofRows
private theorem box27686_2_gram156_left_eq : splitChild? row27686Orientation.signs box27686_2_gram155_left 0 0 3 7 (-14002409233223) false = box27686_2_gram156_left := by decide +kernel

private def box27686_2_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram155_left 0 0 3 7 (-14002409233223) true).map Grid.toRows)
private def box27686_2_gram156_right : Option (Grid 12) := box27686_2_gram156_rightRows.map Grid.ofRows
private theorem box27686_2_gram156_right_eq : splitChild? row27686Orientation.signs box27686_2_gram155_left 0 0 3 7 (-14002409233223) true = box27686_2_gram156_right := by decide +kernel

private def box27686_2_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram156_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_2_gram157_run0 : Option (Grid 12) := box27686_2_gram157_run0Rows.map Grid.ofRows
private theorem box27686_2_gram157_run0_eq : (box27686_2_gram156_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_2_gram157_run0 := by decide +kernel

private theorem box27686_2_gram157_run : box27686_2_gram156_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_2_gram157_run0 :=
  box27686_2_gram157_run0_eq

private def box27686_2_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram157_run0 0 0 1 7 (-85803722768117) false).map Grid.toRows)
private def box27686_2_gram157_left : Option (Grid 12) := box27686_2_gram157_leftRows.map Grid.ofRows
private theorem box27686_2_gram157_left_eq : splitChild? row27686Orientation.signs box27686_2_gram157_run0 0 0 1 7 (-85803722768117) false = box27686_2_gram157_left := by decide +kernel

private def box27686_2_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram157_run0 0 0 1 7 (-85803722768117) true).map Grid.toRows)
private def box27686_2_gram157_right : Option (Grid 12) := box27686_2_gram157_rightRows.map Grid.ofRows
private theorem box27686_2_gram157_right_eq : splitChild? row27686Orientation.signs box27686_2_gram157_run0 0 0 1 7 (-85803722768117) true = box27686_2_gram157_right := by decide +kernel

private def box27686_2_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram157_left.bind (run row27686Orientation.signs 24 0x8793987387a1974087a3a371974173419831403191434371439191739741917397419173974191739741917497317031))).map Grid.toRows)
private def box27686_2_gram158_run0 : Option (Grid 12) := box27686_2_gram158_run0Rows.map Grid.ofRows
private theorem box27686_2_gram158_run0_eq : (box27686_2_gram157_left.bind (run row27686Orientation.signs 24 0x8793987387a1974087a3a371974173419831403191434371439191739741917397419173974191739741917497317031)) = box27686_2_gram158_run0 := by decide +kernel

private theorem box27686_2_gram158_run : box27686_2_gram157_left.bind (run row27686Orientation.signs 24 0x8793987387a1974087a3a371974173419831403191434371439191739741917397419173974191739741917497317031) = box27686_2_gram158_run0 :=
  box27686_2_gram158_run0_eq

def box27686_2_gram158 : Tree 12 := .close 24 0x8793987387a1974087a3a371974173419831403191434371439191739741917397419173974191739741917497317031
private theorem box27686_2_gram158_checked : box27686_2_gram158.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram157_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram158_run (by decide +kernel)

private def box27686_2_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram157_right.bind (run row27686Orientation.signs 22 0x9731974090849174849397838073703287a14381987184719741321084a791748173217387a1a47197317031))).map Grid.toRows)
private def box27686_2_gram159_run0 : Option (Grid 12) := box27686_2_gram159_run0Rows.map Grid.ofRows
private theorem box27686_2_gram159_run0_eq : (box27686_2_gram157_right.bind (run row27686Orientation.signs 22 0x9731974090849174849397838073703287a14381987184719741321084a791748173217387a1a47197317031)) = box27686_2_gram159_run0 := by decide +kernel

private theorem box27686_2_gram159_run : box27686_2_gram157_right.bind (run row27686Orientation.signs 22 0x9731974090849174849397838073703287a14381987184719741321084a791748173217387a1a47197317031) = box27686_2_gram159_run0 :=
  box27686_2_gram159_run0_eq

def box27686_2_gram159 : Tree 12 := .close 22 0x9731974090849174849397838073703287a14381987184719741321084a791748173217387a1a47197317031
private theorem box27686_2_gram159_checked : box27686_2_gram159.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram157_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram159_run (by decide +kernel)

def box27686_2_gram157 : Tree 12 := .split 2 0x32707031 1 7 (-85803722768117) box27686_2_gram158 box27686_2_gram159
private theorem box27686_2_gram157_checked : box27686_2_gram157.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram156_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram157_run box27686_2_gram157_left_eq box27686_2_gram157_right_eq box27686_2_gram158_checked box27686_2_gram159_checked

private theorem box27686_2_gram160_run : box27686_2_gram156_right.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram156_right :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram156_right

private def box27686_2_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram156_right 0 0 1 7 (-85803722768117) false).map Grid.toRows)
private def box27686_2_gram160_left : Option (Grid 12) := box27686_2_gram160_leftRows.map Grid.ofRows
private theorem box27686_2_gram160_left_eq : splitChild? row27686Orientation.signs box27686_2_gram156_right 0 0 1 7 (-85803722768117) false = box27686_2_gram160_left := by decide +kernel

private def box27686_2_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram156_right 0 0 1 7 (-85803722768117) true).map Grid.toRows)
private def box27686_2_gram160_right : Option (Grid 12) := box27686_2_gram160_rightRows.map Grid.ofRows
private theorem box27686_2_gram160_right_eq : splitChild? row27686Orientation.signs box27686_2_gram156_right 0 0 1 7 (-85803722768117) true = box27686_2_gram160_right := by decide +kernel

private def box27686_2_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram160_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_2_gram161_run0 : Option (Grid 12) := box27686_2_gram161_run0Rows.map Grid.ofRows
private theorem box27686_2_gram161_run0_eq : (box27686_2_gram160_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_2_gram161_run0 := by decide +kernel

private theorem box27686_2_gram161_run : box27686_2_gram160_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_2_gram161_run0 :=
  box27686_2_gram161_run0_eq

private def box27686_2_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram161_run0 0 0 1 10 (38388397075799) false).map Grid.toRows)
private def box27686_2_gram161_left : Option (Grid 12) := box27686_2_gram161_leftRows.map Grid.ofRows
private theorem box27686_2_gram161_left_eq : splitChild? row27686Orientation.signs box27686_2_gram161_run0 0 0 1 10 (38388397075799) false = box27686_2_gram161_left := by decide +kernel

private def box27686_2_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram161_run0 0 0 1 10 (38388397075799) true).map Grid.toRows)
private def box27686_2_gram161_right : Option (Grid 12) := box27686_2_gram161_rightRows.map Grid.ofRows
private theorem box27686_2_gram161_right_eq : splitChild? row27686Orientation.signs box27686_2_gram161_run0 0 0 1 10 (38388397075799) true = box27686_2_gram161_right := by decide +kernel

private def box27686_2_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram161_left.bind (run row27686Orientation.signs 8 0x874184909840983084a7807387a1a471))).map Grid.toRows)
private def box27686_2_gram162_run0 : Option (Grid 12) := box27686_2_gram162_run0Rows.map Grid.ofRows
private theorem box27686_2_gram162_run0_eq : (box27686_2_gram161_left.bind (run row27686Orientation.signs 8 0x874184909840983084a7807387a1a471)) = box27686_2_gram162_run0 := by decide +kernel

private theorem box27686_2_gram162_run : box27686_2_gram161_left.bind (run row27686Orientation.signs 8 0x874184909840983084a7807387a1a471) = box27686_2_gram162_run0 :=
  box27686_2_gram162_run0_eq

def box27686_2_gram162 : Tree 12 := .close 8 0x874184909840983084a7807387a1a471
private theorem box27686_2_gram162_checked : box27686_2_gram162.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram161_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram162_run (by decide +kernel)

private def box27686_2_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram161_right.bind (run row27686Orientation.signs 13 0x849384a143719840983084a743758173807387a175a154a1a471))).map Grid.toRows)
private def box27686_2_gram163_run0 : Option (Grid 12) := box27686_2_gram163_run0Rows.map Grid.ofRows
private theorem box27686_2_gram163_run0_eq : (box27686_2_gram161_right.bind (run row27686Orientation.signs 13 0x849384a143719840983084a743758173807387a175a154a1a471)) = box27686_2_gram163_run0 := by decide +kernel

private theorem box27686_2_gram163_run : box27686_2_gram161_right.bind (run row27686Orientation.signs 13 0x849384a143719840983084a743758173807387a175a154a1a471) = box27686_2_gram163_run0 :=
  box27686_2_gram163_run0_eq

def box27686_2_gram163 : Tree 12 := .close 13 0x849384a143719840983084a743758173807387a175a154a1a471
private theorem box27686_2_gram163_checked : box27686_2_gram163.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram161_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram163_run (by decide +kernel)

def box27686_2_gram161 : Tree 12 := .split 2 0x84717031 1 10 (38388397075799) box27686_2_gram162 box27686_2_gram163
private theorem box27686_2_gram161_checked : box27686_2_gram161.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram160_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram161_run box27686_2_gram161_left_eq box27686_2_gram161_right_eq box27686_2_gram162_checked box27686_2_gram163_checked

private def box27686_2_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram160_right.bind (run row27686Orientation.signs 13 0x981091749783807387a19840983084a78173807387a1a4718471))).map Grid.toRows)
private def box27686_2_gram164_run0 : Option (Grid 12) := box27686_2_gram164_run0Rows.map Grid.ofRows
private theorem box27686_2_gram164_run0_eq : (box27686_2_gram160_right.bind (run row27686Orientation.signs 13 0x981091749783807387a19840983084a78173807387a1a4718471)) = box27686_2_gram164_run0 := by decide +kernel

private theorem box27686_2_gram164_run : box27686_2_gram160_right.bind (run row27686Orientation.signs 13 0x981091749783807387a19840983084a78173807387a1a4718471) = box27686_2_gram164_run0 :=
  box27686_2_gram164_run0_eq

def box27686_2_gram164 : Tree 12 := .close 13 0x981091749783807387a19840983084a78173807387a1a4718471
private theorem box27686_2_gram164_checked : box27686_2_gram164.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram160_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram164_run (by decide +kernel)

def box27686_2_gram160 : Tree 12 := .split 0 0x0 1 7 (-85803722768117) box27686_2_gram161 box27686_2_gram164
private theorem box27686_2_gram160_checked : box27686_2_gram160.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram156_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram160_run box27686_2_gram160_left_eq box27686_2_gram160_right_eq box27686_2_gram161_checked box27686_2_gram164_checked

def box27686_2_gram156 : Tree 12 := .split 0 0x0 3 7 (-14002409233223) box27686_2_gram157 box27686_2_gram160
private theorem box27686_2_gram156_checked : box27686_2_gram156.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram155_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram156_run box27686_2_gram156_left_eq box27686_2_gram156_right_eq box27686_2_gram157_checked box27686_2_gram160_checked

private def box27686_2_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram155_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_2_gram165_run0 : Option (Grid 12) := box27686_2_gram165_run0Rows.map Grid.ofRows
private theorem box27686_2_gram165_run0_eq : (box27686_2_gram155_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_2_gram165_run0 := by decide +kernel

private theorem box27686_2_gram165_run : box27686_2_gram155_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_2_gram165_run0 :=
  box27686_2_gram165_run0_eq

private def box27686_2_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram165_run0 0 0 3 7 (-14002409233223) false).map Grid.toRows)
private def box27686_2_gram165_left : Option (Grid 12) := box27686_2_gram165_leftRows.map Grid.ofRows
private theorem box27686_2_gram165_left_eq : splitChild? row27686Orientation.signs box27686_2_gram165_run0 0 0 3 7 (-14002409233223) false = box27686_2_gram165_left := by decide +kernel

private def box27686_2_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram165_run0 0 0 3 7 (-14002409233223) true).map Grid.toRows)
private def box27686_2_gram165_right : Option (Grid 12) := box27686_2_gram165_rightRows.map Grid.ofRows
private theorem box27686_2_gram165_right_eq : splitChild? row27686Orientation.signs box27686_2_gram165_run0 0 0 3 7 (-14002409233223) true = box27686_2_gram165_right := by decide +kernel

private def box27686_2_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram165_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_2_gram166_run0 : Option (Grid 12) := box27686_2_gram166_run0Rows.map Grid.ofRows
private theorem box27686_2_gram166_run0_eq : (box27686_2_gram165_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_2_gram166_run0 := by decide +kernel

private theorem box27686_2_gram166_run : box27686_2_gram165_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_2_gram166_run0 :=
  box27686_2_gram166_run0_eq

private def box27686_2_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram166_run0 0 0 1 7 (-85803722768117) false).map Grid.toRows)
private def box27686_2_gram166_left : Option (Grid 12) := box27686_2_gram166_leftRows.map Grid.ofRows
private theorem box27686_2_gram166_left_eq : splitChild? row27686Orientation.signs box27686_2_gram166_run0 0 0 1 7 (-85803722768117) false = box27686_2_gram166_left := by decide +kernel

private def box27686_2_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram166_run0 0 0 1 7 (-85803722768117) true).map Grid.toRows)
private def box27686_2_gram166_right : Option (Grid 12) := box27686_2_gram166_rightRows.map Grid.ofRows
private theorem box27686_2_gram166_right_eq : splitChild? row27686Orientation.signs box27686_2_gram166_run0 0 0 1 7 (-85803722768117) true = box27686_2_gram166_right := by decide +kernel

private def box27686_2_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram166_left.bind (run row27686Orientation.signs 32 0xa087a08487938493a0839873807387a18091a37173a887a38793a37173a88793983191739740914097417341a041703140319143a37143717341437575a1a4715471))).map Grid.toRows)
private def box27686_2_gram167_run0 : Option (Grid 12) := box27686_2_gram167_run0Rows.map Grid.ofRows
private theorem box27686_2_gram167_run0_eq : (box27686_2_gram166_left.bind (run row27686Orientation.signs 32 0xa087a08487938493a0839873807387a18091a37173a887a38793a37173a88793983191739740914097417341a041703140319143a37143717341437575a1a4715471)) = box27686_2_gram167_run0 := by decide +kernel

private def box27686_2_gram167_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram167_run0.bind (run row27686Orientation.signs 1 0xa087))).map Grid.toRows)
private def box27686_2_gram167_run32 : Option (Grid 12) := box27686_2_gram167_run32Rows.map Grid.ofRows
private theorem box27686_2_gram167_run32_eq : (box27686_2_gram167_run0.bind (run row27686Orientation.signs 1 0xa087)) = box27686_2_gram167_run32 := by decide +kernel

private theorem box27686_2_gram167_run : box27686_2_gram166_left.bind (run row27686Orientation.signs 33 0xa087a08487938493a0839873807387a18091a37173a887a38793a37173a88793983191739740914097417341a041703140319143a37143717341437575a1a4715471) = box27686_2_gram167_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xa087a08487938493a0839873807387a18091a37173a887a38793a37173a88793983191739740914097417341a041703140319143a37143717341437575a1a4715471 box27686_2_gram167_run0_eq (box27686_2_gram167_run32_eq)

def box27686_2_gram167 : Tree 12 := .close 33 0xa087a08487938493a0839873807387a18091a37173a887a38793a37173a88793983191739740914097417341a041703140319143a37143717341437575a1a4715471
private theorem box27686_2_gram167_checked : box27686_2_gram167.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram166_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram167_run (by decide +kernel)

private def box27686_2_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram166_right.bind (run row27686Orientation.signs 32 0x918771849174817487938493978387a1987184714371974091407320a18770947184849397839083987381738073703287a197418741914032107094849397838173217387a19871847197417341403121303210847381732173914387a143712130321043a787a32173a471a3719731))).map Grid.toRows)
private def box27686_2_gram168_run0 : Option (Grid 12) := box27686_2_gram168_run0Rows.map Grid.ofRows
private theorem box27686_2_gram168_run0_eq : (box27686_2_gram166_right.bind (run row27686Orientation.signs 32 0x918771849174817487938493978387a1987184714371974091407320a18770947184849397839083987381738073703287a197418741914032107094849397838173217387a19871847197417341403121303210847381732173914387a143712130321043a787a32173a471a3719731)) = box27686_2_gram168_run0 := by decide +kernel

private def box27686_2_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram168_run0.bind (run row27686Orientation.signs 24 0x918771849174817487938493978387a1987184714371974091407320a187709471848493978390839873817380737032))).map Grid.toRows)
private def box27686_2_gram168_run32 : Option (Grid 12) := box27686_2_gram168_run32Rows.map Grid.ofRows
private theorem box27686_2_gram168_run32_eq : (box27686_2_gram168_run0.bind (run row27686Orientation.signs 24 0x918771849174817487938493978387a1987184714371974091407320a187709471848493978390839873817380737032)) = box27686_2_gram168_run32 := by decide +kernel

private theorem box27686_2_gram168_run : box27686_2_gram166_right.bind (run row27686Orientation.signs 56 0x918771849174817487938493978387a1987184714371974091407320a18770947184849397839083987381738073703287a197418741914032107094849397838173217387a19871847197417341403121303210847381732173914387a143712130321043a787a32173a471a3719731) = box27686_2_gram168_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x918771849174817487938493978387a1987184714371974091407320a18770947184849397839083987381738073703287a197418741914032107094849397838173217387a19871847197417341403121303210847381732173914387a143712130321043a787a32173a471a3719731 box27686_2_gram168_run0_eq (box27686_2_gram168_run32_eq)

def box27686_2_gram168 : Tree 12 := .close 56 0x918771849174817487938493978387a1987184714371974091407320a18770947184849397839083987381738073703287a197418741914032107094849397838173217387a19871847197417341403121303210847381732173914387a143712130321043a787a32173a471a3719731
private theorem box27686_2_gram168_checked : box27686_2_gram168.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram166_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram168_run (by decide +kernel)

def box27686_2_gram166 : Tree 12 := .split 2 0x32707031 1 7 (-85803722768117) box27686_2_gram167 box27686_2_gram168
private theorem box27686_2_gram166_checked : box27686_2_gram166.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram165_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram166_run box27686_2_gram166_left_eq box27686_2_gram166_right_eq box27686_2_gram167_checked box27686_2_gram168_checked

private theorem box27686_2_gram169_run : box27686_2_gram165_right.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram165_right :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram165_right

private def box27686_2_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram165_right 0 0 1 7 (-85803722768117) false).map Grid.toRows)
private def box27686_2_gram169_left : Option (Grid 12) := box27686_2_gram169_leftRows.map Grid.ofRows
private theorem box27686_2_gram169_left_eq : splitChild? row27686Orientation.signs box27686_2_gram165_right 0 0 1 7 (-85803722768117) false = box27686_2_gram169_left := by decide +kernel

private def box27686_2_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram165_right 0 0 1 7 (-85803722768117) true).map Grid.toRows)
private def box27686_2_gram169_right : Option (Grid 12) := box27686_2_gram169_rightRows.map Grid.ofRows
private theorem box27686_2_gram169_right_eq : splitChild? row27686Orientation.signs box27686_2_gram165_right 0 0 1 7 (-85803722768117) true = box27686_2_gram169_right := by decide +kernel

private def box27686_2_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram169_left.bind (run row27686Orientation.signs 8 0x849391434371437587a375a15471a371))).map Grid.toRows)
private def box27686_2_gram170_run0 : Option (Grid 12) := box27686_2_gram170_run0Rows.map Grid.ofRows
private theorem box27686_2_gram170_run0_eq : (box27686_2_gram169_left.bind (run row27686Orientation.signs 8 0x849391434371437587a375a15471a371)) = box27686_2_gram170_run0 := by decide +kernel

private theorem box27686_2_gram170_run : box27686_2_gram169_left.bind (run row27686Orientation.signs 8 0x849391434371437587a375a15471a371) = box27686_2_gram170_run0 :=
  box27686_2_gram170_run0_eq

private def box27686_2_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram170_run0 0 0 1 10 (85803722768117) false).map Grid.toRows)
private def box27686_2_gram170_left : Option (Grid 12) := box27686_2_gram170_leftRows.map Grid.ofRows
private theorem box27686_2_gram170_left_eq : splitChild? row27686Orientation.signs box27686_2_gram170_run0 0 0 1 10 (85803722768117) false = box27686_2_gram170_left := by decide +kernel

private def box27686_2_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram170_run0 0 0 1 10 (85803722768117) true).map Grid.toRows)
private def box27686_2_gram170_right : Option (Grid 12) := box27686_2_gram170_rightRows.map Grid.ofRows
private theorem box27686_2_gram170_right_eq : splitChild? row27686Orientation.signs box27686_2_gram170_run0 0 0 1 10 (85803722768117) true = box27686_2_gram170_right := by decide +kernel

private def box27686_2_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram170_left.bind (run row27686Orientation.signs 8 0x87418490984084a78173807387a1a471))).map Grid.toRows)
private def box27686_2_gram171_run0 : Option (Grid 12) := box27686_2_gram171_run0Rows.map Grid.ofRows
private theorem box27686_2_gram171_run0_eq : (box27686_2_gram170_left.bind (run row27686Orientation.signs 8 0x87418490984084a78173807387a1a471)) = box27686_2_gram171_run0 := by decide +kernel

private theorem box27686_2_gram171_run : box27686_2_gram170_left.bind (run row27686Orientation.signs 8 0x87418490984084a78173807387a1a471) = box27686_2_gram171_run0 :=
  box27686_2_gram171_run0_eq

def box27686_2_gram171 : Tree 12 := .close 8 0x87418490984084a78173807387a1a471
private theorem box27686_2_gram171_checked : box27686_2_gram171.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram170_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram171_run (by decide +kernel)

private def box27686_2_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram170_right.bind (run row27686Orientation.signs 9 0x8174849387a198108173807387a187a3a371))).map Grid.toRows)
private def box27686_2_gram172_run0 : Option (Grid 12) := box27686_2_gram172_run0Rows.map Grid.ofRows
private theorem box27686_2_gram172_run0_eq : (box27686_2_gram170_right.bind (run row27686Orientation.signs 9 0x8174849387a198108173807387a187a3a371)) = box27686_2_gram172_run0 := by decide +kernel

private theorem box27686_2_gram172_run : box27686_2_gram170_right.bind (run row27686Orientation.signs 9 0x8174849387a198108173807387a187a3a371) = box27686_2_gram172_run0 :=
  box27686_2_gram172_run0_eq

def box27686_2_gram172 : Tree 12 := .close 9 0x8174849387a198108173807387a187a3a371
private theorem box27686_2_gram172_checked : box27686_2_gram172.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram170_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram172_run (by decide +kernel)

def box27686_2_gram170 : Tree 12 := .split 8 0x849391434371437587a375a15471a371 1 10 (85803722768117) box27686_2_gram171 box27686_2_gram172
private theorem box27686_2_gram170_checked : box27686_2_gram170.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram169_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram170_run box27686_2_gram170_left_eq box27686_2_gram170_right_eq box27686_2_gram171_checked box27686_2_gram172_checked

private def box27686_2_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram169_right.bind (run row27686Orientation.signs 32 0x71a881a7a18771848174849387a143918741a1877184917484939783817387a14391847187419874917484939783817387a1847197419810847381738073914387a143714375817387a15471537187a375a1a371))).map Grid.toRows)
private def box27686_2_gram173_run0 : Option (Grid 12) := box27686_2_gram173_run0Rows.map Grid.ofRows
private theorem box27686_2_gram173_run0_eq : (box27686_2_gram169_right.bind (run row27686Orientation.signs 32 0x71a881a7a18771848174849387a143918741a1877184917484939783817387a14391847187419874917484939783817387a1847197419810847381738073914387a143714375817387a15471537187a375a1a371)) = box27686_2_gram173_run0 := by decide +kernel

private def box27686_2_gram173_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram173_run0.bind (run row27686Orientation.signs 10 0x71a881a7a18771848174849387a143918741a187))).map Grid.toRows)
private def box27686_2_gram173_run32 : Option (Grid 12) := box27686_2_gram173_run32Rows.map Grid.ofRows
private theorem box27686_2_gram173_run32_eq : (box27686_2_gram173_run0.bind (run row27686Orientation.signs 10 0x71a881a7a18771848174849387a143918741a187)) = box27686_2_gram173_run32 := by decide +kernel

private theorem box27686_2_gram173_run : box27686_2_gram169_right.bind (run row27686Orientation.signs 42 0x71a881a7a18771848174849387a143918741a1877184917484939783817387a14391847187419874917484939783817387a1847197419810847381738073914387a143714375817387a15471537187a375a1a371) = box27686_2_gram173_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x71a881a7a18771848174849387a143918741a1877184917484939783817387a14391847187419874917484939783817387a1847197419810847381738073914387a143714375817387a15471537187a375a1a371 box27686_2_gram173_run0_eq (box27686_2_gram173_run32_eq)

def box27686_2_gram173 : Tree 12 := .close 42 0x71a881a7a18771848174849387a143918741a1877184917484939783817387a14391847187419874917484939783817387a1847197419810847381738073914387a143714375817387a15471537187a375a1a371
private theorem box27686_2_gram173_checked : box27686_2_gram173.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram169_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram173_run (by decide +kernel)

def box27686_2_gram169 : Tree 12 := .split 0 0x0 1 7 (-85803722768117) box27686_2_gram170 box27686_2_gram173
private theorem box27686_2_gram169_checked : box27686_2_gram169.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram165_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram169_run box27686_2_gram169_left_eq box27686_2_gram169_right_eq box27686_2_gram170_checked box27686_2_gram173_checked

def box27686_2_gram165 : Tree 12 := .split 1 0x75a1 3 7 (-14002409233223) box27686_2_gram166 box27686_2_gram169
private theorem box27686_2_gram165_checked : box27686_2_gram165.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram155_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram165_run box27686_2_gram165_left_eq box27686_2_gram165_right_eq box27686_2_gram166_checked box27686_2_gram169_checked

def box27686_2_gram155 : Tree 12 := .split 0 0x0 1 10 (62096059921958) box27686_2_gram156 box27686_2_gram165
private theorem box27686_2_gram155_checked : box27686_2_gram155.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram154_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram155_run box27686_2_gram155_left_eq box27686_2_gram155_right_eq box27686_2_gram156_checked box27686_2_gram165_checked

private def box27686_2_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram154_right.bind (run row27686Orientation.signs 32 0x87a3423143724231213032102173437271322130321042a7a273a471a371a2714271732121303210a27321737132732121303210217373212130321021737321213032102173327121303210217332707031))).map Grid.toRows)
private def box27686_2_gram174_run0 : Option (Grid 12) := box27686_2_gram174_run0Rows.map Grid.ofRows
private theorem box27686_2_gram174_run0_eq : (box27686_2_gram154_right.bind (run row27686Orientation.signs 32 0x87a3423143724231213032102173437271322130321042a7a273a471a371a2714271732121303210a27321737132732121303210217373212130321021737321213032102173327121303210217332707031)) = box27686_2_gram174_run0 := by decide +kernel

private def box27686_2_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram174_run0.bind (run row27686Orientation.signs 9 0x87a342314372423121303210217343727132))).map Grid.toRows)
private def box27686_2_gram174_run32 : Option (Grid 12) := box27686_2_gram174_run32Rows.map Grid.ofRows
private theorem box27686_2_gram174_run32_eq : (box27686_2_gram174_run0.bind (run row27686Orientation.signs 9 0x87a342314372423121303210217343727132)) = box27686_2_gram174_run32 := by decide +kernel

private theorem box27686_2_gram174_run : box27686_2_gram154_right.bind (run row27686Orientation.signs 41 0x87a3423143724231213032102173437271322130321042a7a273a471a371a2714271732121303210a27321737132732121303210217373212130321021737321213032102173327121303210217332707031) = box27686_2_gram174_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x87a3423143724231213032102173437271322130321042a7a273a471a371a2714271732121303210a27321737132732121303210217373212130321021737321213032102173327121303210217332707031 box27686_2_gram174_run0_eq (box27686_2_gram174_run32_eq)

private def box27686_2_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram174_run32 0 0 1 10 (62096059921958) false).map Grid.toRows)
private def box27686_2_gram174_left : Option (Grid 12) := box27686_2_gram174_leftRows.map Grid.ofRows
private theorem box27686_2_gram174_left_eq : splitChild? row27686Orientation.signs box27686_2_gram174_run32 0 0 1 10 (62096059921958) false = box27686_2_gram174_left := by decide +kernel

private def box27686_2_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram174_run32 0 0 1 10 (62096059921958) true).map Grid.toRows)
private def box27686_2_gram174_right : Option (Grid 12) := box27686_2_gram174_rightRows.map Grid.ofRows
private theorem box27686_2_gram174_right_eq : splitChild? row27686Orientation.signs box27686_2_gram174_run32 0 0 1 10 (62096059921958) true = box27686_2_gram174_right := by decide +kernel

private def box27686_2_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram174_left.bind (run row27686Orientation.signs 14 0xa8718741849098108410817380739143843287a182a1437182317321))).map Grid.toRows)
private def box27686_2_gram175_run0 : Option (Grid 12) := box27686_2_gram175_run0Rows.map Grid.ofRows
private theorem box27686_2_gram175_run0_eq : (box27686_2_gram174_left.bind (run row27686Orientation.signs 14 0xa8718741849098108410817380739143843287a182a1437182317321)) = box27686_2_gram175_run0 := by decide +kernel

private theorem box27686_2_gram175_run : box27686_2_gram174_left.bind (run row27686Orientation.signs 14 0xa8718741849098108410817380739143843287a182a1437182317321) = box27686_2_gram175_run0 :=
  box27686_2_gram175_run0_eq

def box27686_2_gram175 : Tree 12 := .close 14 0xa8718741849098108410817380739143843287a182a1437182317321
private theorem box27686_2_gram175_checked : box27686_2_gram175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram174_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram175_run (by decide +kernel)

private def box27686_2_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram174_right.bind (run row27686Orientation.signs 29 0x862186b996b896726152973186219810927491749783827352738173807387a1537142719741981075a3817380739143713287a175a143717321))).map Grid.toRows)
private def box27686_2_gram176_run0 : Option (Grid 12) := box27686_2_gram176_run0Rows.map Grid.ofRows
private theorem box27686_2_gram176_run0_eq : (box27686_2_gram174_right.bind (run row27686Orientation.signs 29 0x862186b996b896726152973186219810927491749783827352738173807387a1537142719741981075a3817380739143713287a175a143717321)) = box27686_2_gram176_run0 := by decide +kernel

private theorem box27686_2_gram176_run : box27686_2_gram174_right.bind (run row27686Orientation.signs 29 0x862186b996b896726152973186219810927491749783827352738173807387a1537142719741981075a3817380739143713287a175a143717321) = box27686_2_gram176_run0 :=
  box27686_2_gram176_run0_eq

def box27686_2_gram176 : Tree 12 := .close 29 0x862186b996b896726152973186219810927491749783827352738173807387a1537142719741981075a3817380739143713287a175a143717321
private theorem box27686_2_gram176_checked : box27686_2_gram176.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram174_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram176_run (by decide +kernel)

def box27686_2_gram174 : Tree 12 := .split 41 0x87a3423143724231213032102173437271322130321042a7a273a471a371a2714271732121303210a27321737132732121303210217373212130321021737321213032102173327121303210217332707031 1 10 (62096059921958) box27686_2_gram175 box27686_2_gram176
private theorem box27686_2_gram174_checked : box27686_2_gram174.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram154_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram174_run box27686_2_gram174_left_eq box27686_2_gram174_right_eq box27686_2_gram175_checked box27686_2_gram176_checked

def box27686_2_gram154 : Tree 12 := .split 1 0x7032 1 7 (-62096059921958) box27686_2_gram155 box27686_2_gram174
private theorem box27686_2_gram154_checked : box27686_2_gram154.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram144_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram154_run box27686_2_gram154_left_eq box27686_2_gram154_right_eq box27686_2_gram155_checked box27686_2_gram174_checked

def box27686_2_gram144 : Tree 12 := .split 0 0x0 3 7 (-38262903259016) box27686_2_gram145 box27686_2_gram154
theorem box27686_2_gram144_checked : box27686_2_gram144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram143_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram144_run box27686_2_gram144_left_eq box27686_2_gram144_right_eq box27686_2_gram145_checked box27686_2_gram154_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
