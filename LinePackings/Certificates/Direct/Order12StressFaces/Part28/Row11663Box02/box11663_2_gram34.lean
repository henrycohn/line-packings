module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box02.Bounds

/-! # Gram checks for row 11663 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11663_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram33_left.bind (run row11663Orientation.signs 1 0xb286))).map Grid.toRows)
private def box11663_2_gram34_run0 : Option (Grid 12) := box11663_2_gram34_run0Rows.map Grid.ofRows
private theorem box11663_2_gram34_run0_eq : (box11663_2_gram33_left.bind (run row11663Orientation.signs 1 0xb286)) = box11663_2_gram34_run0 := by decide +kernel

private theorem box11663_2_gram34_run : box11663_2_gram33_left.bind (run row11663Orientation.signs 1 0xb286) = box11663_2_gram34_run0 :=
  box11663_2_gram34_run0_eq

private def box11663_2_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram34_run0 0 0 0 11 (127553589530170) false).map Grid.toRows)
private def box11663_2_gram34_left : Option (Grid 12) := box11663_2_gram34_leftRows.map Grid.ofRows
private theorem box11663_2_gram34_left_eq : splitChild? row11663Orientation.signs box11663_2_gram34_run0 0 0 0 11 (127553589530170) false = box11663_2_gram34_left := by decide +kernel

private def box11663_2_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram34_run0 0 0 0 11 (127553589530170) true).map Grid.toRows)
private def box11663_2_gram34_right : Option (Grid 12) := box11663_2_gram34_rightRows.map Grid.ofRows
private theorem box11663_2_gram34_right_eq : splitChild? row11663Orientation.signs box11663_2_gram34_run0 0 0 0 11 (127553589530170) true = box11663_2_gram34_right := by decide +kernel

private theorem box11663_2_gram35_run : box11663_2_gram34_left.bind (run row11663Orientation.signs 0 0x0) = box11663_2_gram34_left :=
  run_from_zero row11663Orientation.signs 0 box11663_2_gram34_left

private def box11663_2_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram34_left 0 0 3 11 (63039195157742) false).map Grid.toRows)
private def box11663_2_gram35_left : Option (Grid 12) := box11663_2_gram35_leftRows.map Grid.ofRows
private theorem box11663_2_gram35_left_eq : splitChild? row11663Orientation.signs box11663_2_gram34_left 0 0 3 11 (63039195157742) false = box11663_2_gram35_left := by decide +kernel

private def box11663_2_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram34_left 0 0 3 11 (63039195157742) true).map Grid.toRows)
private def box11663_2_gram35_right : Option (Grid 12) := box11663_2_gram35_rightRows.map Grid.ofRows
private theorem box11663_2_gram35_right_eq : splitChild? row11663Orientation.signs box11663_2_gram34_left 0 0 3 11 (63039195157742) true = box11663_2_gram35_right := by decide +kernel

private def box11663_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram35_left.bind (run row11663Orientation.signs 1 0xb130))).map Grid.toRows)
private def box11663_2_gram36_run0 : Option (Grid 12) := box11663_2_gram36_run0Rows.map Grid.ofRows
private theorem box11663_2_gram36_run0_eq : (box11663_2_gram35_left.bind (run row11663Orientation.signs 1 0xb130)) = box11663_2_gram36_run0 := by decide +kernel

private theorem box11663_2_gram36_run : box11663_2_gram35_left.bind (run row11663Orientation.signs 1 0xb130) = box11663_2_gram36_run0 :=
  box11663_2_gram36_run0_eq

private def box11663_2_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram36_run0 0 0 8 11 (-157610525625456) false).map Grid.toRows)
private def box11663_2_gram36_left : Option (Grid 12) := box11663_2_gram36_leftRows.map Grid.ofRows
private theorem box11663_2_gram36_left_eq : splitChild? row11663Orientation.signs box11663_2_gram36_run0 0 0 8 11 (-157610525625456) false = box11663_2_gram36_left := by decide +kernel

private def box11663_2_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram36_run0 0 0 8 11 (-157610525625456) true).map Grid.toRows)
private def box11663_2_gram36_right : Option (Grid 12) := box11663_2_gram36_rightRows.map Grid.ofRows
private theorem box11663_2_gram36_right_eq : splitChild? row11663Orientation.signs box11663_2_gram36_run0 0 0 8 11 (-157610525625456) true = box11663_2_gram36_right := by decide +kernel

private def box11663_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram36_left.bind (run row11663Orientation.signs 19 0xb087b89090bab0a9a07390a1903191baa0b387a3ba83a1839183708393baa3b887b381b3ba83))).map Grid.toRows)
private def box11663_2_gram37_run0 : Option (Grid 12) := box11663_2_gram37_run0Rows.map Grid.ofRows
private theorem box11663_2_gram37_run0_eq : (box11663_2_gram36_left.bind (run row11663Orientation.signs 19 0xb087b89090bab0a9a07390a1903191baa0b387a3ba83a1839183708393baa3b887b381b3ba83)) = box11663_2_gram37_run0 := by decide +kernel

private theorem box11663_2_gram37_run : box11663_2_gram36_left.bind (run row11663Orientation.signs 19 0xb087b89090bab0a9a07390a1903191baa0b387a3ba83a1839183708393baa3b887b381b3ba83) = box11663_2_gram37_run0 :=
  box11663_2_gram37_run0_eq

def box11663_2_gram37 : Tree 12 := .close 19 0xb087b89090bab0a9a07390a1903191baa0b387a3ba83a1839183708393baa3b887b381b3ba83
private theorem box11663_2_gram37_checked : box11663_2_gram37.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram36_left = true :=
  Tree.checkToFrom_close_eq box11663_2_gram37_run (by decide +kernel)

private def box11663_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram36_right.bind (run row11663Orientation.signs 13 0xb26332b0b26332b0b26332b0b26332b0b26332b096b8b26332b0))).map Grid.toRows)
private def box11663_2_gram38_run0 : Option (Grid 12) := box11663_2_gram38_run0Rows.map Grid.ofRows
private theorem box11663_2_gram38_run0_eq : (box11663_2_gram36_right.bind (run row11663Orientation.signs 13 0xb26332b0b26332b0b26332b0b26332b0b26332b096b8b26332b0)) = box11663_2_gram38_run0 := by decide +kernel

private theorem box11663_2_gram38_run : box11663_2_gram36_right.bind (run row11663Orientation.signs 13 0xb26332b0b26332b0b26332b0b26332b0b26332b096b8b26332b0) = box11663_2_gram38_run0 :=
  box11663_2_gram38_run0_eq

private def box11663_2_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram38_run0 0 0 0 11 (88882288865599) false).map Grid.toRows)
private def box11663_2_gram38_left : Option (Grid 12) := box11663_2_gram38_leftRows.map Grid.ofRows
private theorem box11663_2_gram38_left_eq : splitChild? row11663Orientation.signs box11663_2_gram38_run0 0 0 0 11 (88882288865599) false = box11663_2_gram38_left := by decide +kernel

private def box11663_2_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram38_run0 0 0 0 11 (88882288865599) true).map Grid.toRows)
private def box11663_2_gram38_right : Option (Grid 12) := box11663_2_gram38_rightRows.map Grid.ofRows
private theorem box11663_2_gram38_right_eq : splitChild? row11663Orientation.signs box11663_2_gram38_run0 0 0 0 11 (88882288865599) true = box11663_2_gram38_right := by decide +kernel

private def box11663_2_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram38_left.bind (run row11663Orientation.signs 13 0x81b991b8b19891839380813090b890b680b681b360b36032b130))).map Grid.toRows)
private def box11663_2_gram39_run0 : Option (Grid 12) := box11663_2_gram39_run0Rows.map Grid.ofRows
private theorem box11663_2_gram39_run0_eq : (box11663_2_gram38_left.bind (run row11663Orientation.signs 13 0x81b991b8b19891839380813090b890b680b681b360b36032b130)) = box11663_2_gram39_run0 := by decide +kernel

private theorem box11663_2_gram39_run : box11663_2_gram38_left.bind (run row11663Orientation.signs 13 0x81b991b8b19891839380813090b890b680b681b360b36032b130) = box11663_2_gram39_run0 :=
  box11663_2_gram39_run0_eq

def box11663_2_gram39 : Tree 12 := .close 13 0x81b991b8b19891839380813090b890b680b681b360b36032b130
private theorem box11663_2_gram39_checked : box11663_2_gram39.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram38_left = true :=
  Tree.checkToFrom_close_eq box11663_2_gram39_run (by decide +kernel)

private def box11663_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram38_right.bind (run row11663Orientation.signs 12 0x823121808130213082b680b681b360b3603282b032b0b230))).map Grid.toRows)
private def box11663_2_gram40_run0 : Option (Grid 12) := box11663_2_gram40_run0Rows.map Grid.ofRows
private theorem box11663_2_gram40_run0_eq : (box11663_2_gram38_right.bind (run row11663Orientation.signs 12 0x823121808130213082b680b681b360b3603282b032b0b230)) = box11663_2_gram40_run0 := by decide +kernel

private theorem box11663_2_gram40_run : box11663_2_gram38_right.bind (run row11663Orientation.signs 12 0x823121808130213082b680b681b360b3603282b032b0b230) = box11663_2_gram40_run0 :=
  box11663_2_gram40_run0_eq

def box11663_2_gram40 : Tree 12 := .close 12 0x823121808130213082b680b681b360b3603282b032b0b230
private theorem box11663_2_gram40_checked : box11663_2_gram40.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram38_right = true :=
  Tree.checkToFrom_close_eq box11663_2_gram40_run (by decide +kernel)

def box11663_2_gram38 : Tree 12 := .split 13 0xb26332b0b26332b0b26332b0b26332b0b26332b096b8b26332b0 0 11 (88882288865599) box11663_2_gram39 box11663_2_gram40
private theorem box11663_2_gram38_checked : box11663_2_gram38.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram36_right = true :=
  Tree.checkToFrom_split_eq box11663_2_gram38_run box11663_2_gram38_left_eq box11663_2_gram38_right_eq box11663_2_gram39_checked box11663_2_gram40_checked

def box11663_2_gram36 : Tree 12 := .split 1 0xb130 8 11 (-157610525625456) box11663_2_gram37 box11663_2_gram38
private theorem box11663_2_gram36_checked : box11663_2_gram36.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram35_left = true :=
  Tree.checkToFrom_split_eq box11663_2_gram36_run box11663_2_gram36_left_eq box11663_2_gram36_right_eq box11663_2_gram37_checked box11663_2_gram38_checked

private def box11663_2_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram35_right.bind (run row11663Orientation.signs 8 0x81b3a0b3ba73a073b130a3b870b3b083))).map Grid.toRows)
private def box11663_2_gram41_run0 : Option (Grid 12) := box11663_2_gram41_run0Rows.map Grid.ofRows
private theorem box11663_2_gram41_run0_eq : (box11663_2_gram35_right.bind (run row11663Orientation.signs 8 0x81b3a0b3ba73a073b130a3b870b3b083)) = box11663_2_gram41_run0 := by decide +kernel

private theorem box11663_2_gram41_run : box11663_2_gram35_right.bind (run row11663Orientation.signs 8 0x81b3a0b3ba73a073b130a3b870b3b083) = box11663_2_gram41_run0 :=
  box11663_2_gram41_run0_eq

private def box11663_2_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram41_run0 0 0 8 11 (-147911696273037) false).map Grid.toRows)
private def box11663_2_gram41_left : Option (Grid 12) := box11663_2_gram41_leftRows.map Grid.ofRows
private theorem box11663_2_gram41_left_eq : splitChild? row11663Orientation.signs box11663_2_gram41_run0 0 0 8 11 (-147911696273037) false = box11663_2_gram41_left := by decide +kernel

private def box11663_2_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram41_run0 0 0 8 11 (-147911696273037) true).map Grid.toRows)
private def box11663_2_gram41_right : Option (Grid 12) := box11663_2_gram41_rightRows.map Grid.ofRows
private theorem box11663_2_gram41_right_eq : splitChild? row11663Orientation.signs box11663_2_gram41_run0 0 0 8 11 (-147911696273037) true = box11663_2_gram41_right := by decide +kernel

private def box11663_2_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram41_left.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_2_gram42_run0 : Option (Grid 12) := box11663_2_gram42_run0Rows.map Grid.ofRows
private theorem box11663_2_gram42_run0_eq : (box11663_2_gram41_left.bind (run row11663Orientation.signs 1 0xb083)) = box11663_2_gram42_run0 := by decide +kernel

private theorem box11663_2_gram42_run : box11663_2_gram41_left.bind (run row11663Orientation.signs 1 0xb083) = box11663_2_gram42_run0 :=
  box11663_2_gram42_run0_eq

def box11663_2_gram42 : Tree 12 := .close 1 0xb083
private theorem box11663_2_gram42_checked : box11663_2_gram42.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram41_left = true :=
  Tree.checkToFrom_close_eq box11663_2_gram42_run (by decide +kernel)

private def box11663_2_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram41_right.bind (run row11663Orientation.signs 3 0x90b696b860b8))).map Grid.toRows)
private def box11663_2_gram43_run0 : Option (Grid 12) := box11663_2_gram43_run0Rows.map Grid.ofRows
private theorem box11663_2_gram43_run0_eq : (box11663_2_gram41_right.bind (run row11663Orientation.signs 3 0x90b696b860b8)) = box11663_2_gram43_run0 := by decide +kernel

private theorem box11663_2_gram43_run : box11663_2_gram41_right.bind (run row11663Orientation.signs 3 0x90b696b860b8) = box11663_2_gram43_run0 :=
  box11663_2_gram43_run0_eq

private def box11663_2_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram43_run0 0 0 0 11 (95888978479846) false).map Grid.toRows)
private def box11663_2_gram43_left : Option (Grid 12) := box11663_2_gram43_leftRows.map Grid.ofRows
private theorem box11663_2_gram43_left_eq : splitChild? row11663Orientation.signs box11663_2_gram43_run0 0 0 0 11 (95888978479846) false = box11663_2_gram43_left := by decide +kernel

private def box11663_2_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram43_run0 0 0 0 11 (95888978479846) true).map Grid.toRows)
private def box11663_2_gram43_right : Option (Grid 12) := box11663_2_gram43_rightRows.map Grid.ofRows
private theorem box11663_2_gram43_right_eq : splitChild? row11663Orientation.signs box11663_2_gram43_run0 0 0 0 11 (95888978479846) true = box11663_2_gram43_right := by decide +kernel

private def box11663_2_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram43_left.bind (run row11663Orientation.signs 9 0x81b991b8b19891839380b130813090b880b6))).map Grid.toRows)
private def box11663_2_gram44_run0 : Option (Grid 12) := box11663_2_gram44_run0Rows.map Grid.ofRows
private theorem box11663_2_gram44_run0_eq : (box11663_2_gram43_left.bind (run row11663Orientation.signs 9 0x81b991b8b19891839380b130813090b880b6)) = box11663_2_gram44_run0 := by decide +kernel

private theorem box11663_2_gram44_run : box11663_2_gram43_left.bind (run row11663Orientation.signs 9 0x81b991b8b19891839380b130813090b880b6) = box11663_2_gram44_run0 :=
  box11663_2_gram44_run0_eq

def box11663_2_gram44 : Tree 12 := .close 9 0x81b991b8b19891839380b130813090b880b6
private theorem box11663_2_gram44_checked : box11663_2_gram44.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram43_left = true :=
  Tree.checkToFrom_close_eq box11663_2_gram44_run (by decide +kernel)

private def box11663_2_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram43_right.bind (run row11663Orientation.signs 29 0x94b1b491b48184319180b13090ba81b991b8b498b19880b6b0869183a0836032843132b0ba80b3809380b260813090b860b880b6603232b0b130))).map Grid.toRows)
private def box11663_2_gram45_run0 : Option (Grid 12) := box11663_2_gram45_run0Rows.map Grid.ofRows
private theorem box11663_2_gram45_run0_eq : (box11663_2_gram43_right.bind (run row11663Orientation.signs 29 0x94b1b491b48184319180b13090ba81b991b8b498b19880b6b0869183a0836032843132b0ba80b3809380b260813090b860b880b6603232b0b130)) = box11663_2_gram45_run0 := by decide +kernel

private theorem box11663_2_gram45_run : box11663_2_gram43_right.bind (run row11663Orientation.signs 29 0x94b1b491b48184319180b13090ba81b991b8b498b19880b6b0869183a0836032843132b0ba80b3809380b260813090b860b880b6603232b0b130) = box11663_2_gram45_run0 :=
  box11663_2_gram45_run0_eq

def box11663_2_gram45 : Tree 12 := .close 29 0x94b1b491b48184319180b13090ba81b991b8b498b19880b6b0869183a0836032843132b0ba80b3809380b260813090b860b880b6603232b0b130
private theorem box11663_2_gram45_checked : box11663_2_gram45.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram43_right = true :=
  Tree.checkToFrom_close_eq box11663_2_gram45_run (by decide +kernel)

def box11663_2_gram43 : Tree 12 := .split 3 0x90b696b860b8 0 11 (95888978479846) box11663_2_gram44 box11663_2_gram45
private theorem box11663_2_gram43_checked : box11663_2_gram43.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram41_right = true :=
  Tree.checkToFrom_split_eq box11663_2_gram43_run box11663_2_gram43_left_eq box11663_2_gram43_right_eq box11663_2_gram44_checked box11663_2_gram45_checked

def box11663_2_gram41 : Tree 12 := .split 8 0x81b3a0b3ba73a073b130a3b870b3b083 8 11 (-147911696273037) box11663_2_gram42 box11663_2_gram43
private theorem box11663_2_gram41_checked : box11663_2_gram41.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram35_right = true :=
  Tree.checkToFrom_split_eq box11663_2_gram41_run box11663_2_gram41_left_eq box11663_2_gram41_right_eq box11663_2_gram42_checked box11663_2_gram43_checked

def box11663_2_gram35 : Tree 12 := .split 0 0x0 3 11 (63039195157742) box11663_2_gram36 box11663_2_gram41
private theorem box11663_2_gram35_checked : box11663_2_gram35.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram34_left = true :=
  Tree.checkToFrom_split_eq box11663_2_gram35_run box11663_2_gram35_left_eq box11663_2_gram35_right_eq box11663_2_gram36_checked box11663_2_gram41_checked

private def box11663_2_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram34_right.bind (run row11663Orientation.signs 1 0xb230))).map Grid.toRows)
private def box11663_2_gram46_run0 : Option (Grid 12) := box11663_2_gram46_run0Rows.map Grid.ofRows
private theorem box11663_2_gram46_run0_eq : (box11663_2_gram34_right.bind (run row11663Orientation.signs 1 0xb230)) = box11663_2_gram46_run0 := by decide +kernel

private theorem box11663_2_gram46_run : box11663_2_gram34_right.bind (run row11663Orientation.signs 1 0xb230) = box11663_2_gram46_run0 :=
  box11663_2_gram46_run0_eq

private def box11663_2_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram46_run0 0 0 3 11 (63039195157742) false).map Grid.toRows)
private def box11663_2_gram46_left : Option (Grid 12) := box11663_2_gram46_leftRows.map Grid.ofRows
private theorem box11663_2_gram46_left_eq : splitChild? row11663Orientation.signs box11663_2_gram46_run0 0 0 3 11 (63039195157742) false = box11663_2_gram46_left := by decide +kernel

private def box11663_2_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram46_run0 0 0 3 11 (63039195157742) true).map Grid.toRows)
private def box11663_2_gram46_right : Option (Grid 12) := box11663_2_gram46_rightRows.map Grid.ofRows
private theorem box11663_2_gram46_right_eq : splitChild? row11663Orientation.signs box11663_2_gram46_run0 0 0 3 11 (63039195157742) true = box11663_2_gram46_right := by decide +kernel

private def box11663_2_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram46_left.bind (run row11663Orientation.signs 3 0xb32032b6b230))).map Grid.toRows)
private def box11663_2_gram47_run0 : Option (Grid 12) := box11663_2_gram47_run0Rows.map Grid.ofRows
private theorem box11663_2_gram47_run0_eq : (box11663_2_gram46_left.bind (run row11663Orientation.signs 3 0xb32032b6b230)) = box11663_2_gram47_run0 := by decide +kernel

private theorem box11663_2_gram47_run : box11663_2_gram46_left.bind (run row11663Orientation.signs 3 0xb32032b6b230) = box11663_2_gram47_run0 :=
  box11663_2_gram47_run0_eq

def box11663_2_gram47 : Tree 12 := .close 3 0xb32032b6b230
private theorem box11663_2_gram47_checked : box11663_2_gram47.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram46_left = true :=
  Tree.checkToFrom_close_eq box11663_2_gram47_run (by decide +kernel)

private def box11663_2_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram46_right.bind (run row11663Orientation.signs 1 0x32b0))).map Grid.toRows)
private def box11663_2_gram48_run0 : Option (Grid 12) := box11663_2_gram48_run0Rows.map Grid.ofRows
private theorem box11663_2_gram48_run0_eq : (box11663_2_gram46_right.bind (run row11663Orientation.signs 1 0x32b0)) = box11663_2_gram48_run0 := by decide +kernel

private theorem box11663_2_gram48_run : box11663_2_gram46_right.bind (run row11663Orientation.signs 1 0x32b0) = box11663_2_gram48_run0 :=
  box11663_2_gram48_run0_eq

private def box11663_2_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram48_run0 0 0 8 11 (-152515988288664) false).map Grid.toRows)
private def box11663_2_gram48_left : Option (Grid 12) := box11663_2_gram48_leftRows.map Grid.ofRows
private theorem box11663_2_gram48_left_eq : splitChild? row11663Orientation.signs box11663_2_gram48_run0 0 0 8 11 (-152515988288664) false = box11663_2_gram48_left := by decide +kernel

private def box11663_2_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram48_run0 0 0 8 11 (-152515988288664) true).map Grid.toRows)
private def box11663_2_gram48_right : Option (Grid 12) := box11663_2_gram48_rightRows.map Grid.ofRows
private theorem box11663_2_gram48_right_eq : splitChild? row11663Orientation.signs box11663_2_gram48_run0 0 0 8 11 (-152515988288664) true = box11663_2_gram48_right := by decide +kernel

private def box11663_2_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram48_left.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_2_gram49_run0 : Option (Grid 12) := box11663_2_gram49_run0Rows.map Grid.ofRows
private theorem box11663_2_gram49_run0_eq : (box11663_2_gram48_left.bind (run row11663Orientation.signs 1 0xb083)) = box11663_2_gram49_run0 := by decide +kernel

private theorem box11663_2_gram49_run : box11663_2_gram48_left.bind (run row11663Orientation.signs 1 0xb083) = box11663_2_gram49_run0 :=
  box11663_2_gram49_run0_eq

def box11663_2_gram49 : Tree 12 := .close 1 0xb083
private theorem box11663_2_gram49_checked : box11663_2_gram49.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram48_left = true :=
  Tree.checkToFrom_close_eq box11663_2_gram49_run (by decide +kernel)

private def box11663_2_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram48_right.bind (run row11663Orientation.signs 1 0x82b6))).map Grid.toRows)
private def box11663_2_gram50_run0 : Option (Grid 12) := box11663_2_gram50_run0Rows.map Grid.ofRows
private theorem box11663_2_gram50_run0_eq : (box11663_2_gram48_right.bind (run row11663Orientation.signs 1 0x82b6)) = box11663_2_gram50_run0 := by decide +kernel

private theorem box11663_2_gram50_run : box11663_2_gram48_right.bind (run row11663Orientation.signs 1 0x82b6) = box11663_2_gram50_run0 :=
  box11663_2_gram50_run0_eq

private def box11663_2_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram50_run0 0 0 0 11 (166224890194741) false).map Grid.toRows)
private def box11663_2_gram50_left : Option (Grid 12) := box11663_2_gram50_leftRows.map Grid.ofRows
private theorem box11663_2_gram50_left_eq : splitChild? row11663Orientation.signs box11663_2_gram50_run0 0 0 0 11 (166224890194741) false = box11663_2_gram50_left := by decide +kernel

private def box11663_2_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram50_run0 0 0 0 11 (166224890194741) true).map Grid.toRows)
private def box11663_2_gram50_right : Option (Grid 12) := box11663_2_gram50_rightRows.map Grid.ofRows
private theorem box11663_2_gram50_right_eq : splitChild? row11663Orientation.signs box11663_2_gram50_run0 0 0 0 11 (166224890194741) true = box11663_2_gram50_right := by decide +kernel

private def box11663_2_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram50_left.bind (run row11663Orientation.signs 11 0x8321213032102183813232b0213081b3b26332b0b130))).map Grid.toRows)
private def box11663_2_gram51_run0 : Option (Grid 12) := box11663_2_gram51_run0Rows.map Grid.ofRows
private theorem box11663_2_gram51_run0_eq : (box11663_2_gram50_left.bind (run row11663Orientation.signs 11 0x8321213032102183813232b0213081b3b26332b0b130)) = box11663_2_gram51_run0 := by decide +kernel

private theorem box11663_2_gram51_run : box11663_2_gram50_left.bind (run row11663Orientation.signs 11 0x8321213032102183813232b0213081b3b26332b0b130) = box11663_2_gram51_run0 :=
  box11663_2_gram51_run0_eq

def box11663_2_gram51 : Tree 12 := .close 11 0x8321213032102183813232b0213081b3b26332b0b130
private theorem box11663_2_gram51_checked : box11663_2_gram51.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram50_left = true :=
  Tree.checkToFrom_close_eq box11663_2_gram51_run (by decide +kernel)

private def box11663_2_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram50_right.bind (run row11663Orientation.signs 14 0x8172813272b172b032b0b230b1302130b32082b632b670b332b0b230))).map Grid.toRows)
private def box11663_2_gram52_run0 : Option (Grid 12) := box11663_2_gram52_run0Rows.map Grid.ofRows
private theorem box11663_2_gram52_run0_eq : (box11663_2_gram50_right.bind (run row11663Orientation.signs 14 0x8172813272b172b032b0b230b1302130b32082b632b670b332b0b230)) = box11663_2_gram52_run0 := by decide +kernel

private theorem box11663_2_gram52_run : box11663_2_gram50_right.bind (run row11663Orientation.signs 14 0x8172813272b172b032b0b230b1302130b32082b632b670b332b0b230) = box11663_2_gram52_run0 :=
  box11663_2_gram52_run0_eq

def box11663_2_gram52 : Tree 12 := .close 14 0x8172813272b172b032b0b230b1302130b32082b632b670b332b0b230
private theorem box11663_2_gram52_checked : box11663_2_gram52.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram50_right = true :=
  Tree.checkToFrom_close_eq box11663_2_gram52_run (by decide +kernel)

def box11663_2_gram50 : Tree 12 := .split 1 0x82b6 0 11 (166224890194741) box11663_2_gram51 box11663_2_gram52
private theorem box11663_2_gram50_checked : box11663_2_gram50.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram48_right = true :=
  Tree.checkToFrom_split_eq box11663_2_gram50_run box11663_2_gram50_left_eq box11663_2_gram50_right_eq box11663_2_gram51_checked box11663_2_gram52_checked

def box11663_2_gram48 : Tree 12 := .split 1 0x32b0 8 11 (-152515988288664) box11663_2_gram49 box11663_2_gram50
private theorem box11663_2_gram48_checked : box11663_2_gram48.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram46_right = true :=
  Tree.checkToFrom_split_eq box11663_2_gram48_run box11663_2_gram48_left_eq box11663_2_gram48_right_eq box11663_2_gram49_checked box11663_2_gram50_checked

def box11663_2_gram46 : Tree 12 := .split 1 0xb230 3 11 (63039195157742) box11663_2_gram47 box11663_2_gram48
private theorem box11663_2_gram46_checked : box11663_2_gram46.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram34_right = true :=
  Tree.checkToFrom_split_eq box11663_2_gram46_run box11663_2_gram46_left_eq box11663_2_gram46_right_eq box11663_2_gram47_checked box11663_2_gram48_checked

def box11663_2_gram34 : Tree 12 := .split 1 0xb286 0 11 (127553589530170) box11663_2_gram35 box11663_2_gram46
theorem box11663_2_gram34_checked : box11663_2_gram34.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram33_left = true :=
  Tree.checkToFrom_split_eq box11663_2_gram34_run box11663_2_gram34_left_eq box11663_2_gram34_right_eq box11663_2_gram35_checked box11663_2_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
