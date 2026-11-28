module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box01.Bounds

/-! # Gram checks for row 11663 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11663_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram29_left.bind (run row11663Orientation.signs 1 0xb286))).map Grid.toRows)
private def box11663_1_gram30_run0 : Option (Grid 12) := box11663_1_gram30_run0Rows.map Grid.ofRows
private theorem box11663_1_gram30_run0_eq : (box11663_1_gram29_left.bind (run row11663Orientation.signs 1 0xb286)) = box11663_1_gram30_run0 := by decide +kernel

private theorem box11663_1_gram30_run : box11663_1_gram29_left.bind (run row11663Orientation.signs 1 0xb286) = box11663_1_gram30_run0 :=
  box11663_1_gram30_run0_eq

private def box11663_1_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram30_run0 0 0 0 11 (126506814609015) false).map Grid.toRows)
private def box11663_1_gram30_left : Option (Grid 12) := box11663_1_gram30_leftRows.map Grid.ofRows
private theorem box11663_1_gram30_left_eq : splitChild? row11663Orientation.signs box11663_1_gram30_run0 0 0 0 11 (126506814609015) false = box11663_1_gram30_left := by decide +kernel

private def box11663_1_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram30_run0 0 0 0 11 (126506814609015) true).map Grid.toRows)
private def box11663_1_gram30_right : Option (Grid 12) := box11663_1_gram30_rightRows.map Grid.ofRows
private theorem box11663_1_gram30_right_eq : splitChild? row11663Orientation.signs box11663_1_gram30_run0 0 0 0 11 (126506814609015) true = box11663_1_gram30_right := by decide +kernel

private theorem box11663_1_gram31_run : box11663_1_gram30_left.bind (run row11663Orientation.signs 0 0x0) = box11663_1_gram30_left :=
  run_from_zero row11663Orientation.signs 0 box11663_1_gram30_left

private def box11663_1_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram30_left 0 0 3 11 (62142239410324) false).map Grid.toRows)
private def box11663_1_gram31_left : Option (Grid 12) := box11663_1_gram31_leftRows.map Grid.ofRows
private theorem box11663_1_gram31_left_eq : splitChild? row11663Orientation.signs box11663_1_gram30_left 0 0 3 11 (62142239410324) false = box11663_1_gram31_left := by decide +kernel

private def box11663_1_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram30_left 0 0 3 11 (62142239410324) true).map Grid.toRows)
private def box11663_1_gram31_right : Option (Grid 12) := box11663_1_gram31_rightRows.map Grid.ofRows
private theorem box11663_1_gram31_right_eq : splitChild? row11663Orientation.signs box11663_1_gram30_left 0 0 3 11 (62142239410324) true = box11663_1_gram31_right := by decide +kernel

private def box11663_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram31_left.bind (run row11663Orientation.signs 1 0xb130))).map Grid.toRows)
private def box11663_1_gram32_run0 : Option (Grid 12) := box11663_1_gram32_run0Rows.map Grid.ofRows
private theorem box11663_1_gram32_run0_eq : (box11663_1_gram31_left.bind (run row11663Orientation.signs 1 0xb130)) = box11663_1_gram32_run0 := by decide +kernel

private theorem box11663_1_gram32_run : box11663_1_gram31_left.bind (run row11663Orientation.signs 1 0xb130) = box11663_1_gram32_run0 :=
  box11663_1_gram32_run0_eq

private def box11663_1_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram32_run0 0 0 8 11 (-157065249771695) false).map Grid.toRows)
private def box11663_1_gram32_left : Option (Grid 12) := box11663_1_gram32_leftRows.map Grid.ofRows
private theorem box11663_1_gram32_left_eq : splitChild? row11663Orientation.signs box11663_1_gram32_run0 0 0 8 11 (-157065249771695) false = box11663_1_gram32_left := by decide +kernel

private def box11663_1_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram32_run0 0 0 8 11 (-157065249771695) true).map Grid.toRows)
private def box11663_1_gram32_right : Option (Grid 12) := box11663_1_gram32_rightRows.map Grid.ofRows
private theorem box11663_1_gram32_right_eq : splitChild? row11663Orientation.signs box11663_1_gram32_run0 0 0 8 11 (-157065249771695) true = box11663_1_gram32_right := by decide +kernel

private def box11663_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram32_left.bind (run row11663Orientation.signs 28 0xb310b1a9b0a9ba8690a191a0a690a98090baa07390a1903191baa0b3ba83a18391837083603232b093ba96b8a3b887b381b3ba83b26332b0))).map Grid.toRows)
private def box11663_1_gram33_run0 : Option (Grid 12) := box11663_1_gram33_run0Rows.map Grid.ofRows
private theorem box11663_1_gram33_run0_eq : (box11663_1_gram32_left.bind (run row11663Orientation.signs 28 0xb310b1a9b0a9ba8690a191a0a690a98090baa07390a1903191baa0b3ba83a18391837083603232b093ba96b8a3b887b381b3ba83b26332b0)) = box11663_1_gram33_run0 := by decide +kernel

private theorem box11663_1_gram33_run : box11663_1_gram32_left.bind (run row11663Orientation.signs 28 0xb310b1a9b0a9ba8690a191a0a690a98090baa07390a1903191baa0b3ba83a18391837083603232b093ba96b8a3b887b381b3ba83b26332b0) = box11663_1_gram33_run0 :=
  box11663_1_gram33_run0_eq

def box11663_1_gram33 : Tree 12 := .close 28 0xb310b1a9b0a9ba8690a191a0a690a98090baa07390a1903191baa0b3ba83a18391837083603232b093ba96b8a3b887b381b3ba83b26332b0
private theorem box11663_1_gram33_checked : box11663_1_gram33.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram32_left = true :=
  Tree.checkToFrom_close_eq box11663_1_gram33_run (by decide +kernel)

private def box11663_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram32_right.bind (run row11663Orientation.signs 6 0x32b0b26332b0b26332b096b8))).map Grid.toRows)
private def box11663_1_gram34_run0 : Option (Grid 12) := box11663_1_gram34_run0Rows.map Grid.ofRows
private theorem box11663_1_gram34_run0_eq : (box11663_1_gram32_right.bind (run row11663Orientation.signs 6 0x32b0b26332b0b26332b096b8)) = box11663_1_gram34_run0 := by decide +kernel

private theorem box11663_1_gram34_run : box11663_1_gram32_right.bind (run row11663Orientation.signs 6 0x32b0b26332b0b26332b096b8) = box11663_1_gram34_run0 :=
  box11663_1_gram34_run0_eq

private def box11663_1_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram34_run0 0 0 0 11 (87496844437333) false).map Grid.toRows)
private def box11663_1_gram34_left : Option (Grid 12) := box11663_1_gram34_leftRows.map Grid.ofRows
private theorem box11663_1_gram34_left_eq : splitChild? row11663Orientation.signs box11663_1_gram34_run0 0 0 0 11 (87496844437333) false = box11663_1_gram34_left := by decide +kernel

private def box11663_1_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram34_run0 0 0 0 11 (87496844437333) true).map Grid.toRows)
private def box11663_1_gram34_right : Option (Grid 12) := box11663_1_gram34_rightRows.map Grid.ofRows
private theorem box11663_1_gram34_right_eq : splitChild? row11663Orientation.signs box11663_1_gram34_run0 0 0 0 11 (87496844437333) true = box11663_1_gram34_right := by decide +kernel

private def box11663_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram34_left.bind (run row11663Orientation.signs 12 0x81b991b8b19891839380813090b890b680b681b360b3b130))).map Grid.toRows)
private def box11663_1_gram35_run0 : Option (Grid 12) := box11663_1_gram35_run0Rows.map Grid.ofRows
private theorem box11663_1_gram35_run0_eq : (box11663_1_gram34_left.bind (run row11663Orientation.signs 12 0x81b991b8b19891839380813090b890b680b681b360b3b130)) = box11663_1_gram35_run0 := by decide +kernel

private theorem box11663_1_gram35_run : box11663_1_gram34_left.bind (run row11663Orientation.signs 12 0x81b991b8b19891839380813090b890b680b681b360b3b130) = box11663_1_gram35_run0 :=
  box11663_1_gram35_run0_eq

def box11663_1_gram35 : Tree 12 := .close 12 0x81b991b8b19891839380813090b890b680b681b360b3b130
private theorem box11663_1_gram35_checked : box11663_1_gram35.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram34_left = true :=
  Tree.checkToFrom_close_eq box11663_1_gram35_run (by decide +kernel)

private def box11663_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram34_right.bind (run row11663Orientation.signs 13 0x823132b0b28021808130213082b680b681b360b3603232b0b230))).map Grid.toRows)
private def box11663_1_gram36_run0 : Option (Grid 12) := box11663_1_gram36_run0Rows.map Grid.ofRows
private theorem box11663_1_gram36_run0_eq : (box11663_1_gram34_right.bind (run row11663Orientation.signs 13 0x823132b0b28021808130213082b680b681b360b3603232b0b230)) = box11663_1_gram36_run0 := by decide +kernel

private theorem box11663_1_gram36_run : box11663_1_gram34_right.bind (run row11663Orientation.signs 13 0x823132b0b28021808130213082b680b681b360b3603232b0b230) = box11663_1_gram36_run0 :=
  box11663_1_gram36_run0_eq

def box11663_1_gram36 : Tree 12 := .close 13 0x823132b0b28021808130213082b680b681b360b3603232b0b230
private theorem box11663_1_gram36_checked : box11663_1_gram36.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram34_right = true :=
  Tree.checkToFrom_close_eq box11663_1_gram36_run (by decide +kernel)

def box11663_1_gram34 : Tree 12 := .split 6 0x32b0b26332b0b26332b096b8 0 11 (87496844437333) box11663_1_gram35 box11663_1_gram36
private theorem box11663_1_gram34_checked : box11663_1_gram34.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram32_right = true :=
  Tree.checkToFrom_split_eq box11663_1_gram34_run box11663_1_gram34_left_eq box11663_1_gram34_right_eq box11663_1_gram35_checked box11663_1_gram36_checked

def box11663_1_gram32 : Tree 12 := .split 1 0xb130 8 11 (-157065249771695) box11663_1_gram33 box11663_1_gram34
private theorem box11663_1_gram32_checked : box11663_1_gram32.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram31_left = true :=
  Tree.checkToFrom_split_eq box11663_1_gram32_run box11663_1_gram32_left_eq box11663_1_gram32_right_eq box11663_1_gram33_checked box11663_1_gram34_checked

private def box11663_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram31_right.bind (run row11663Orientation.signs 7 0x81b3a0b3a073b130a3b870b3ba83))).map Grid.toRows)
private def box11663_1_gram37_run0 : Option (Grid 12) := box11663_1_gram37_run0Rows.map Grid.ofRows
private theorem box11663_1_gram37_run0_eq : (box11663_1_gram31_right.bind (run row11663Orientation.signs 7 0x81b3a0b3a073b130a3b870b3ba83)) = box11663_1_gram37_run0 := by decide +kernel

private theorem box11663_1_gram37_run : box11663_1_gram31_right.bind (run row11663Orientation.signs 7 0x81b3a0b3a073b130a3b870b3ba83) = box11663_1_gram37_run0 :=
  box11663_1_gram37_run0_eq

private def box11663_1_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram37_run0 0 0 8 11 (-147921465774531) false).map Grid.toRows)
private def box11663_1_gram37_left : Option (Grid 12) := box11663_1_gram37_leftRows.map Grid.ofRows
private theorem box11663_1_gram37_left_eq : splitChild? row11663Orientation.signs box11663_1_gram37_run0 0 0 8 11 (-147921465774531) false = box11663_1_gram37_left := by decide +kernel

private def box11663_1_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram37_run0 0 0 8 11 (-147921465774531) true).map Grid.toRows)
private def box11663_1_gram37_right : Option (Grid 12) := box11663_1_gram37_rightRows.map Grid.ofRows
private theorem box11663_1_gram37_right_eq : splitChild? row11663Orientation.signs box11663_1_gram37_run0 0 0 8 11 (-147921465774531) true = box11663_1_gram37_right := by decide +kernel

private def box11663_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram37_left.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_1_gram38_run0 : Option (Grid 12) := box11663_1_gram38_run0Rows.map Grid.ofRows
private theorem box11663_1_gram38_run0_eq : (box11663_1_gram37_left.bind (run row11663Orientation.signs 1 0xb083)) = box11663_1_gram38_run0 := by decide +kernel

private theorem box11663_1_gram38_run : box11663_1_gram37_left.bind (run row11663Orientation.signs 1 0xb083) = box11663_1_gram38_run0 :=
  box11663_1_gram38_run0_eq

def box11663_1_gram38 : Tree 12 := .close 1 0xb083
private theorem box11663_1_gram38_checked : box11663_1_gram38.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram37_left = true :=
  Tree.checkToFrom_close_eq box11663_1_gram38_run (by decide +kernel)

private def box11663_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram37_right.bind (run row11663Orientation.signs 4 0x90b696b8a3b860b8))).map Grid.toRows)
private def box11663_1_gram39_run0 : Option (Grid 12) := box11663_1_gram39_run0Rows.map Grid.ofRows
private theorem box11663_1_gram39_run0_eq : (box11663_1_gram37_right.bind (run row11663Orientation.signs 4 0x90b696b8a3b860b8)) = box11663_1_gram39_run0 := by decide +kernel

private theorem box11663_1_gram39_run : box11663_1_gram37_right.bind (run row11663Orientation.signs 4 0x90b696b8a3b860b8) = box11663_1_gram39_run0 :=
  box11663_1_gram39_run0_eq

private def box11663_1_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram39_run0 0 0 0 11 (93464097222497) false).map Grid.toRows)
private def box11663_1_gram39_left : Option (Grid 12) := box11663_1_gram39_leftRows.map Grid.ofRows
private theorem box11663_1_gram39_left_eq : splitChild? row11663Orientation.signs box11663_1_gram39_run0 0 0 0 11 (93464097222497) false = box11663_1_gram39_left := by decide +kernel

private def box11663_1_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram39_run0 0 0 0 11 (93464097222497) true).map Grid.toRows)
private def box11663_1_gram39_right : Option (Grid 12) := box11663_1_gram39_rightRows.map Grid.ofRows
private theorem box11663_1_gram39_right_eq : splitChild? row11663Orientation.signs box11663_1_gram39_run0 0 0 0 11 (93464097222497) true = box11663_1_gram39_right := by decide +kernel

private def box11663_1_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram39_left.bind (run row11663Orientation.signs 12 0x81b991b8b19891839380b130813090b880b6603232b0b380))).map Grid.toRows)
private def box11663_1_gram40_run0 : Option (Grid 12) := box11663_1_gram40_run0Rows.map Grid.ofRows
private theorem box11663_1_gram40_run0_eq : (box11663_1_gram39_left.bind (run row11663Orientation.signs 12 0x81b991b8b19891839380b130813090b880b6603232b0b380)) = box11663_1_gram40_run0 := by decide +kernel

private theorem box11663_1_gram40_run : box11663_1_gram39_left.bind (run row11663Orientation.signs 12 0x81b991b8b19891839380b130813090b880b6603232b0b380) = box11663_1_gram40_run0 :=
  box11663_1_gram40_run0_eq

def box11663_1_gram40 : Tree 12 := .close 12 0x81b991b8b19891839380b130813090b880b6603232b0b380
private theorem box11663_1_gram40_checked : box11663_1_gram40.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram39_left = true :=
  Tree.checkToFrom_close_eq box11663_1_gram40_run (by decide +kernel)

private def box11663_1_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram39_right.bind (run row11663Orientation.signs 24 0x3091938190819341918090ba81b991b890b880b6b0869183a083603232b09380b260813090b860b880b6603232b0b130))).map Grid.toRows)
private def box11663_1_gram41_run0 : Option (Grid 12) := box11663_1_gram41_run0Rows.map Grid.ofRows
private theorem box11663_1_gram41_run0_eq : (box11663_1_gram39_right.bind (run row11663Orientation.signs 24 0x3091938190819341918090ba81b991b890b880b6b0869183a083603232b09380b260813090b860b880b6603232b0b130)) = box11663_1_gram41_run0 := by decide +kernel

private theorem box11663_1_gram41_run : box11663_1_gram39_right.bind (run row11663Orientation.signs 24 0x3091938190819341918090ba81b991b890b880b6b0869183a083603232b09380b260813090b860b880b6603232b0b130) = box11663_1_gram41_run0 :=
  box11663_1_gram41_run0_eq

def box11663_1_gram41 : Tree 12 := .close 24 0x3091938190819341918090ba81b991b890b880b6b0869183a083603232b09380b260813090b860b880b6603232b0b130
private theorem box11663_1_gram41_checked : box11663_1_gram41.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram39_right = true :=
  Tree.checkToFrom_close_eq box11663_1_gram41_run (by decide +kernel)

def box11663_1_gram39 : Tree 12 := .split 4 0x90b696b8a3b860b8 0 11 (93464097222497) box11663_1_gram40 box11663_1_gram41
private theorem box11663_1_gram39_checked : box11663_1_gram39.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram37_right = true :=
  Tree.checkToFrom_split_eq box11663_1_gram39_run box11663_1_gram39_left_eq box11663_1_gram39_right_eq box11663_1_gram40_checked box11663_1_gram41_checked

def box11663_1_gram37 : Tree 12 := .split 7 0x81b3a0b3a073b130a3b870b3ba83 8 11 (-147921465774531) box11663_1_gram38 box11663_1_gram39
private theorem box11663_1_gram37_checked : box11663_1_gram37.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram31_right = true :=
  Tree.checkToFrom_split_eq box11663_1_gram37_run box11663_1_gram37_left_eq box11663_1_gram37_right_eq box11663_1_gram38_checked box11663_1_gram39_checked

def box11663_1_gram31 : Tree 12 := .split 0 0x0 3 11 (62142239410324) box11663_1_gram32 box11663_1_gram37
private theorem box11663_1_gram31_checked : box11663_1_gram31.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram30_left = true :=
  Tree.checkToFrom_split_eq box11663_1_gram31_run box11663_1_gram31_left_eq box11663_1_gram31_right_eq box11663_1_gram32_checked box11663_1_gram37_checked

private def box11663_1_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram30_right.bind (run row11663Orientation.signs 1 0xb230))).map Grid.toRows)
private def box11663_1_gram42_run0 : Option (Grid 12) := box11663_1_gram42_run0Rows.map Grid.ofRows
private theorem box11663_1_gram42_run0_eq : (box11663_1_gram30_right.bind (run row11663Orientation.signs 1 0xb230)) = box11663_1_gram42_run0 := by decide +kernel

private theorem box11663_1_gram42_run : box11663_1_gram30_right.bind (run row11663Orientation.signs 1 0xb230) = box11663_1_gram42_run0 :=
  box11663_1_gram42_run0_eq

private def box11663_1_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram42_run0 0 0 3 11 (62142239410324) false).map Grid.toRows)
private def box11663_1_gram42_left : Option (Grid 12) := box11663_1_gram42_leftRows.map Grid.ofRows
private theorem box11663_1_gram42_left_eq : splitChild? row11663Orientation.signs box11663_1_gram42_run0 0 0 3 11 (62142239410324) false = box11663_1_gram42_left := by decide +kernel

private def box11663_1_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram42_run0 0 0 3 11 (62142239410324) true).map Grid.toRows)
private def box11663_1_gram42_right : Option (Grid 12) := box11663_1_gram42_rightRows.map Grid.ofRows
private theorem box11663_1_gram42_right_eq : splitChild? row11663Orientation.signs box11663_1_gram42_run0 0 0 3 11 (62142239410324) true = box11663_1_gram42_right := by decide +kernel

private def box11663_1_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram42_left.bind (run row11663Orientation.signs 5 0x632032b660b3b063b230))).map Grid.toRows)
private def box11663_1_gram43_run0 : Option (Grid 12) := box11663_1_gram43_run0Rows.map Grid.ofRows
private theorem box11663_1_gram43_run0_eq : (box11663_1_gram42_left.bind (run row11663Orientation.signs 5 0x632032b660b3b063b230)) = box11663_1_gram43_run0 := by decide +kernel

private theorem box11663_1_gram43_run : box11663_1_gram42_left.bind (run row11663Orientation.signs 5 0x632032b660b3b063b230) = box11663_1_gram43_run0 :=
  box11663_1_gram43_run0_eq

def box11663_1_gram43 : Tree 12 := .close 5 0x632032b660b3b063b230
private theorem box11663_1_gram43_checked : box11663_1_gram43.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram42_left = true :=
  Tree.checkToFrom_close_eq box11663_1_gram43_run (by decide +kernel)

private def box11663_1_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram42_right.bind (run row11663Orientation.signs 2 0x817387b3))).map Grid.toRows)
private def box11663_1_gram44_run0 : Option (Grid 12) := box11663_1_gram44_run0Rows.map Grid.ofRows
private theorem box11663_1_gram44_run0_eq : (box11663_1_gram42_right.bind (run row11663Orientation.signs 2 0x817387b3)) = box11663_1_gram44_run0 := by decide +kernel

private theorem box11663_1_gram44_run : box11663_1_gram42_right.bind (run row11663Orientation.signs 2 0x817387b3) = box11663_1_gram44_run0 :=
  box11663_1_gram44_run0_eq

private def box11663_1_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram44_run0 0 0 8 11 (-152463133684940) false).map Grid.toRows)
private def box11663_1_gram44_left : Option (Grid 12) := box11663_1_gram44_leftRows.map Grid.ofRows
private theorem box11663_1_gram44_left_eq : splitChild? row11663Orientation.signs box11663_1_gram44_run0 0 0 8 11 (-152463133684940) false = box11663_1_gram44_left := by decide +kernel

private def box11663_1_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram44_run0 0 0 8 11 (-152463133684940) true).map Grid.toRows)
private def box11663_1_gram44_right : Option (Grid 12) := box11663_1_gram44_rightRows.map Grid.ofRows
private theorem box11663_1_gram44_right_eq : splitChild? row11663Orientation.signs box11663_1_gram44_run0 0 0 8 11 (-152463133684940) true = box11663_1_gram44_right := by decide +kernel

private def box11663_1_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram44_left.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_1_gram45_run0 : Option (Grid 12) := box11663_1_gram45_run0Rows.map Grid.ofRows
private theorem box11663_1_gram45_run0_eq : (box11663_1_gram44_left.bind (run row11663Orientation.signs 1 0xb083)) = box11663_1_gram45_run0 := by decide +kernel

private theorem box11663_1_gram45_run : box11663_1_gram44_left.bind (run row11663Orientation.signs 1 0xb083) = box11663_1_gram45_run0 :=
  box11663_1_gram45_run0_eq

def box11663_1_gram45 : Tree 12 := .close 1 0xb083
private theorem box11663_1_gram45_checked : box11663_1_gram45.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram44_left = true :=
  Tree.checkToFrom_close_eq box11663_1_gram45_run (by decide +kernel)

private def box11663_1_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram44_right.bind (run row11663Orientation.signs 1 0x82b6))).map Grid.toRows)
private def box11663_1_gram46_run0 : Option (Grid 12) := box11663_1_gram46_run0Rows.map Grid.ofRows
private theorem box11663_1_gram46_run0_eq : (box11663_1_gram44_right.bind (run row11663Orientation.signs 1 0x82b6)) = box11663_1_gram46_run0 := by decide +kernel

private theorem box11663_1_gram46_run : box11663_1_gram44_right.bind (run row11663Orientation.signs 1 0x82b6) = box11663_1_gram46_run0 :=
  box11663_1_gram46_run0_eq

private def box11663_1_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram46_run0 0 0 0 11 (165516784780697) false).map Grid.toRows)
private def box11663_1_gram46_left : Option (Grid 12) := box11663_1_gram46_leftRows.map Grid.ofRows
private theorem box11663_1_gram46_left_eq : splitChild? row11663Orientation.signs box11663_1_gram46_run0 0 0 0 11 (165516784780697) false = box11663_1_gram46_left := by decide +kernel

private def box11663_1_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_1_gram46_run0 0 0 0 11 (165516784780697) true).map Grid.toRows)
private def box11663_1_gram46_right : Option (Grid 12) := box11663_1_gram46_rightRows.map Grid.ofRows
private theorem box11663_1_gram46_right_eq : splitChild? row11663Orientation.signs box11663_1_gram46_run0 0 0 0 11 (165516784780697) true = box11663_1_gram46_right := by decide +kernel

private def box11663_1_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram46_left.bind (run row11663Orientation.signs 10 0x3120218332b0b28080b681b360b3b26332b0b130))).map Grid.toRows)
private def box11663_1_gram47_run0 : Option (Grid 12) := box11663_1_gram47_run0Rows.map Grid.ofRows
private theorem box11663_1_gram47_run0_eq : (box11663_1_gram46_left.bind (run row11663Orientation.signs 10 0x3120218332b0b28080b681b360b3b26332b0b130)) = box11663_1_gram47_run0 := by decide +kernel

private theorem box11663_1_gram47_run : box11663_1_gram46_left.bind (run row11663Orientation.signs 10 0x3120218332b0b28080b681b360b3b26332b0b130) = box11663_1_gram47_run0 :=
  box11663_1_gram47_run0_eq

def box11663_1_gram47 : Tree 12 := .close 10 0x3120218332b0b28080b681b360b3b26332b0b130
private theorem box11663_1_gram47_checked : box11663_1_gram47.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram46_left = true :=
  Tree.checkToFrom_close_eq box11663_1_gram47_run (by decide +kernel)

private def box11663_1_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_1_gram46_right.bind (run row11663Orientation.signs 10 0x813232b0b2302130b32082b632b6b26332b0b230))).map Grid.toRows)
private def box11663_1_gram48_run0 : Option (Grid 12) := box11663_1_gram48_run0Rows.map Grid.ofRows
private theorem box11663_1_gram48_run0_eq : (box11663_1_gram46_right.bind (run row11663Orientation.signs 10 0x813232b0b2302130b32082b632b6b26332b0b230)) = box11663_1_gram48_run0 := by decide +kernel

private theorem box11663_1_gram48_run : box11663_1_gram46_right.bind (run row11663Orientation.signs 10 0x813232b0b2302130b32082b632b6b26332b0b230) = box11663_1_gram48_run0 :=
  box11663_1_gram48_run0_eq

def box11663_1_gram48 : Tree 12 := .close 10 0x813232b0b2302130b32082b632b6b26332b0b230
private theorem box11663_1_gram48_checked : box11663_1_gram48.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram46_right = true :=
  Tree.checkToFrom_close_eq box11663_1_gram48_run (by decide +kernel)

def box11663_1_gram46 : Tree 12 := .split 1 0x82b6 0 11 (165516784780697) box11663_1_gram47 box11663_1_gram48
private theorem box11663_1_gram46_checked : box11663_1_gram46.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram44_right = true :=
  Tree.checkToFrom_split_eq box11663_1_gram46_run box11663_1_gram46_left_eq box11663_1_gram46_right_eq box11663_1_gram47_checked box11663_1_gram48_checked

def box11663_1_gram44 : Tree 12 := .split 2 0x817387b3 8 11 (-152463133684940) box11663_1_gram45 box11663_1_gram46
private theorem box11663_1_gram44_checked : box11663_1_gram44.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram42_right = true :=
  Tree.checkToFrom_split_eq box11663_1_gram44_run box11663_1_gram44_left_eq box11663_1_gram44_right_eq box11663_1_gram45_checked box11663_1_gram46_checked

def box11663_1_gram42 : Tree 12 := .split 1 0xb230 3 11 (62142239410324) box11663_1_gram43 box11663_1_gram44
private theorem box11663_1_gram42_checked : box11663_1_gram42.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram30_right = true :=
  Tree.checkToFrom_split_eq box11663_1_gram42_run box11663_1_gram42_left_eq box11663_1_gram42_right_eq box11663_1_gram43_checked box11663_1_gram44_checked

def box11663_1_gram30 : Tree 12 := .split 1 0xb286 0 11 (126506814609015) box11663_1_gram31 box11663_1_gram42
theorem box11663_1_gram30_checked : box11663_1_gram30.checkToFrom row11663Orientation.signs (fun _ => false) box11663_1_gram29_left = true :=
  Tree.checkToFrom_split_eq box11663_1_gram30_run box11663_1_gram30_left_eq box11663_1_gram30_right_eq box11663_1_gram31_checked box11663_1_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
