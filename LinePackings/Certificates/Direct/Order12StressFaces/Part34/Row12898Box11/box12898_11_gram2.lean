module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box11.Bounds

/-! # Gram checks for row 12898 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12898_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram1_left.bind (run row12898Orientation.signs 2 0x97b88173))).map Grid.toRows)
private def box12898_11_gram2_run0 : Option (Grid 12) := box12898_11_gram2_run0Rows.map Grid.ofRows
private theorem box12898_11_gram2_run0_eq : (box12898_11_gram1_left.bind (run row12898Orientation.signs 2 0x97b88173)) = box12898_11_gram2_run0 := by decide +kernel

private theorem box12898_11_gram2_run : box12898_11_gram1_left.bind (run row12898Orientation.signs 2 0x97b88173) = box12898_11_gram2_run0 :=
  box12898_11_gram2_run0_eq

private def box12898_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram2_run0 0 0 6 7 (71177256309250) false).map Grid.toRows)
private def box12898_11_gram2_left : Option (Grid 12) := box12898_11_gram2_leftRows.map Grid.ofRows
private theorem box12898_11_gram2_left_eq : splitChild? row12898Orientation.signs box12898_11_gram2_run0 0 0 6 7 (71177256309250) false = box12898_11_gram2_left := by decide +kernel

private def box12898_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram2_run0 0 0 6 7 (71177256309250) true).map Grid.toRows)
private def box12898_11_gram2_right : Option (Grid 12) := box12898_11_gram2_rightRows.map Grid.ofRows
private theorem box12898_11_gram2_right_eq : splitChild? row12898Orientation.signs box12898_11_gram2_run0 0 0 6 7 (71177256309250) true = box12898_11_gram2_right := by decide +kernel

private theorem box12898_11_gram3_run : box12898_11_gram2_left.bind (run row12898Orientation.signs 0 0x0) = box12898_11_gram2_left :=
  run_from_zero row12898Orientation.signs 0 box12898_11_gram2_left

private def box12898_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram2_left 0 0 7 8 (76155801888004) false).map Grid.toRows)
private def box12898_11_gram3_left : Option (Grid 12) := box12898_11_gram3_leftRows.map Grid.ofRows
private theorem box12898_11_gram3_left_eq : splitChild? row12898Orientation.signs box12898_11_gram2_left 0 0 7 8 (76155801888004) false = box12898_11_gram3_left := by decide +kernel

private def box12898_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram2_left 0 0 7 8 (76155801888004) true).map Grid.toRows)
private def box12898_11_gram3_right : Option (Grid 12) := box12898_11_gram3_rightRows.map Grid.ofRows
private theorem box12898_11_gram3_right_eq : splitChild? row12898Orientation.signs box12898_11_gram2_left 0 0 7 8 (76155801888004) true = box12898_11_gram3_right := by decide +kernel

private def box12898_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram3_left.bind (run row12898Orientation.signs 6 0xa87171a881a7a1878173a871))).map Grid.toRows)
private def box12898_11_gram4_run0 : Option (Grid 12) := box12898_11_gram4_run0Rows.map Grid.ofRows
private theorem box12898_11_gram4_run0_eq : (box12898_11_gram3_left.bind (run row12898Orientation.signs 6 0xa87171a881a7a1878173a871)) = box12898_11_gram4_run0 := by decide +kernel

private theorem box12898_11_gram4_run : box12898_11_gram3_left.bind (run row12898Orientation.signs 6 0xa87171a881a7a1878173a871) = box12898_11_gram4_run0 :=
  box12898_11_gram4_run0_eq

def box12898_11_gram4 : Tree 12 := .close 6 0xa87171a881a7a1878173a871
private theorem box12898_11_gram4_checked : box12898_11_gram4.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box12898_11_gram4_run (by decide +kernel)

private theorem box12898_11_gram5_run : box12898_11_gram3_right.bind (run row12898Orientation.signs 0 0x0) = box12898_11_gram3_right :=
  run_from_zero row12898Orientation.signs 0 box12898_11_gram3_right

private def box12898_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram3_right 0 0 6 7 (48336613357174) false).map Grid.toRows)
private def box12898_11_gram5_left : Option (Grid 12) := box12898_11_gram5_leftRows.map Grid.ofRows
private theorem box12898_11_gram5_left_eq : splitChild? row12898Orientation.signs box12898_11_gram3_right 0 0 6 7 (48336613357174) false = box12898_11_gram5_left := by decide +kernel

private def box12898_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram3_right 0 0 6 7 (48336613357174) true).map Grid.toRows)
private def box12898_11_gram5_right : Option (Grid 12) := box12898_11_gram5_rightRows.map Grid.ofRows
private theorem box12898_11_gram5_right_eq : splitChild? row12898Orientation.signs box12898_11_gram3_right 0 0 6 7 (48336613357174) true = box12898_11_gram5_right := by decide +kernel

private def box12898_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram5_left.bind (run row12898Orientation.signs 2 0x97a6ba76))).map Grid.toRows)
private def box12898_11_gram6_run0 : Option (Grid 12) := box12898_11_gram6_run0Rows.map Grid.ofRows
private theorem box12898_11_gram6_run0_eq : (box12898_11_gram5_left.bind (run row12898Orientation.signs 2 0x97a6ba76)) = box12898_11_gram6_run0 := by decide +kernel

private theorem box12898_11_gram6_run : box12898_11_gram5_left.bind (run row12898Orientation.signs 2 0x97a6ba76) = box12898_11_gram6_run0 :=
  box12898_11_gram6_run0_eq

private def box12898_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram6_run0 0 0 7 8 (96636192340240) false).map Grid.toRows)
private def box12898_11_gram6_left : Option (Grid 12) := box12898_11_gram6_leftRows.map Grid.ofRows
private theorem box12898_11_gram6_left_eq : splitChild? row12898Orientation.signs box12898_11_gram6_run0 0 0 7 8 (96636192340240) false = box12898_11_gram6_left := by decide +kernel

private def box12898_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram6_run0 0 0 7 8 (96636192340240) true).map Grid.toRows)
private def box12898_11_gram6_right : Option (Grid 12) := box12898_11_gram6_rightRows.map Grid.ofRows
private theorem box12898_11_gram6_right_eq : splitChild? row12898Orientation.signs box12898_11_gram6_run0 0 0 7 8 (96636192340240) true = box12898_11_gram6_right := by decide +kernel

private def box12898_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram6_left.bind (run row12898Orientation.signs 15 0x8694649884a78496749664a374baa3b8ba87ba71b183718381a7b3879786))).map Grid.toRows)
private def box12898_11_gram7_run0 : Option (Grid 12) := box12898_11_gram7_run0Rows.map Grid.ofRows
private theorem box12898_11_gram7_run0_eq : (box12898_11_gram6_left.bind (run row12898Orientation.signs 15 0x8694649884a78496749664a374baa3b8ba87ba71b183718381a7b3879786)) = box12898_11_gram7_run0 := by decide +kernel

private theorem box12898_11_gram7_run : box12898_11_gram6_left.bind (run row12898Orientation.signs 15 0x8694649884a78496749664a374baa3b8ba87ba71b183718381a7b3879786) = box12898_11_gram7_run0 :=
  box12898_11_gram7_run0_eq

def box12898_11_gram7 : Tree 12 := .close 15 0x8694649884a78496749664a374baa3b8ba87ba71b183718381a7b3879786
private theorem box12898_11_gram7_checked : box12898_11_gram7.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box12898_11_gram7_run (by decide +kernel)

private def box12898_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram6_right.bind (run row12898Orientation.signs 7 0x63b8b67363b8b687b673b3879786))).map Grid.toRows)
private def box12898_11_gram8_run0 : Option (Grid 12) := box12898_11_gram8_run0Rows.map Grid.ofRows
private theorem box12898_11_gram8_run0_eq : (box12898_11_gram6_right.bind (run row12898Orientation.signs 7 0x63b8b67363b8b687b673b3879786)) = box12898_11_gram8_run0 := by decide +kernel

private theorem box12898_11_gram8_run : box12898_11_gram6_right.bind (run row12898Orientation.signs 7 0x63b8b67363b8b687b673b3879786) = box12898_11_gram8_run0 :=
  box12898_11_gram8_run0_eq

private def box12898_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram8_run0 0 0 6 7 (36916291881136) false).map Grid.toRows)
private def box12898_11_gram8_left : Option (Grid 12) := box12898_11_gram8_leftRows.map Grid.ofRows
private theorem box12898_11_gram8_left_eq : splitChild? row12898Orientation.signs box12898_11_gram8_run0 0 0 6 7 (36916291881136) false = box12898_11_gram8_left := by decide +kernel

private def box12898_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram8_run0 0 0 6 7 (36916291881136) true).map Grid.toRows)
private def box12898_11_gram8_right : Option (Grid 12) := box12898_11_gram8_rightRows.map Grid.ofRows
private theorem box12898_11_gram8_right_eq : splitChild? row12898Orientation.signs box12898_11_gram8_run0 0 0 6 7 (36916291881136) true = box12898_11_gram8_right := by decide +kernel

private def box12898_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram8_left.bind (run row12898Orientation.signs 16 0x704174a8a8968496a964649343b764a77496937664a363b897a69786a376b673))).map Grid.toRows)
private def box12898_11_gram9_run0 : Option (Grid 12) := box12898_11_gram9_run0Rows.map Grid.ofRows
private theorem box12898_11_gram9_run0_eq : (box12898_11_gram8_left.bind (run row12898Orientation.signs 16 0x704174a8a8968496a964649343b764a77496937664a363b897a69786a376b673)) = box12898_11_gram9_run0 := by decide +kernel

private theorem box12898_11_gram9_run : box12898_11_gram8_left.bind (run row12898Orientation.signs 16 0x704174a8a8968496a964649343b764a77496937664a363b897a69786a376b673) = box12898_11_gram9_run0 :=
  box12898_11_gram9_run0_eq

def box12898_11_gram9 : Tree 12 := .close 16 0x704174a8a8968496a964649343b764a77496937664a363b897a69786a376b673
private theorem box12898_11_gram9_checked : box12898_11_gram9.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box12898_11_gram9_run (by decide +kernel)

private def box12898_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram8_right.bind (run row12898Orientation.signs 14 0xa387a8968796a976a376a96363b8b697b98797a69786a976a3769376))).map Grid.toRows)
private def box12898_11_gram10_run0 : Option (Grid 12) := box12898_11_gram10_run0Rows.map Grid.ofRows
private theorem box12898_11_gram10_run0_eq : (box12898_11_gram8_right.bind (run row12898Orientation.signs 14 0xa387a8968796a976a376a96363b8b697b98797a69786a976a3769376)) = box12898_11_gram10_run0 := by decide +kernel

private theorem box12898_11_gram10_run : box12898_11_gram8_right.bind (run row12898Orientation.signs 14 0xa387a8968796a976a376a96363b8b697b98797a69786a976a3769376) = box12898_11_gram10_run0 :=
  box12898_11_gram10_run0_eq

def box12898_11_gram10 : Tree 12 := .close 14 0xa387a8968796a976a376a96363b8b697b98797a69786a976a3769376
private theorem box12898_11_gram10_checked : box12898_11_gram10.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box12898_11_gram10_run (by decide +kernel)

def box12898_11_gram8 : Tree 12 := .split 7 0x63b8b67363b8b687b673b3879786 6 7 (36916291881136) box12898_11_gram9 box12898_11_gram10
private theorem box12898_11_gram8_checked : box12898_11_gram8.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box12898_11_gram8_run box12898_11_gram8_left_eq box12898_11_gram8_right_eq box12898_11_gram9_checked box12898_11_gram10_checked

def box12898_11_gram6 : Tree 12 := .split 2 0x97a6ba76 7 8 (96636192340240) box12898_11_gram7 box12898_11_gram8
private theorem box12898_11_gram6_checked : box12898_11_gram6.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box12898_11_gram6_run box12898_11_gram6_left_eq box12898_11_gram6_right_eq box12898_11_gram7_checked box12898_11_gram8_checked

private theorem box12898_11_gram11_run : box12898_11_gram5_right.bind (run row12898Orientation.signs 0 0x0) = box12898_11_gram5_right :=
  run_from_zero row12898Orientation.signs 0 box12898_11_gram5_right

private def box12898_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram5_right 0 0 7 8 (96636192340240) false).map Grid.toRows)
private def box12898_11_gram11_left : Option (Grid 12) := box12898_11_gram11_leftRows.map Grid.ofRows
private theorem box12898_11_gram11_left_eq : splitChild? row12898Orientation.signs box12898_11_gram5_right 0 0 7 8 (96636192340240) false = box12898_11_gram11_left := by decide +kernel

private def box12898_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram5_right 0 0 7 8 (96636192340240) true).map Grid.toRows)
private def box12898_11_gram11_right : Option (Grid 12) := box12898_11_gram11_rightRows.map Grid.ofRows
private theorem box12898_11_gram11_right_eq : splitChild? row12898Orientation.signs box12898_11_gram5_right 0 0 7 8 (96636192340240) true = box12898_11_gram11_right := by decide +kernel

private def box12898_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram11_left.bind (run row12898Orientation.signs 7 0xa871873171a881a7a187a8768173))).map Grid.toRows)
private def box12898_11_gram12_run0 : Option (Grid 12) := box12898_11_gram12_run0Rows.map Grid.ofRows
private theorem box12898_11_gram12_run0_eq : (box12898_11_gram11_left.bind (run row12898Orientation.signs 7 0xa871873171a881a7a187a8768173)) = box12898_11_gram12_run0 := by decide +kernel

private theorem box12898_11_gram12_run : box12898_11_gram11_left.bind (run row12898Orientation.signs 7 0xa871873171a881a7a187a8768173) = box12898_11_gram12_run0 :=
  box12898_11_gram12_run0_eq

def box12898_11_gram12 : Tree 12 := .close 7 0xa871873171a881a7a187a8768173
private theorem box12898_11_gram12_checked : box12898_11_gram12.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box12898_11_gram12_run (by decide +kernel)

private def box12898_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram11_right.bind (run row12898Orientation.signs 2 0xb183b387))).map Grid.toRows)
private def box12898_11_gram13_run0 : Option (Grid 12) := box12898_11_gram13_run0Rows.map Grid.ofRows
private theorem box12898_11_gram13_run0_eq : (box12898_11_gram11_right.bind (run row12898Orientation.signs 2 0xb183b387)) = box12898_11_gram13_run0 := by decide +kernel

private theorem box12898_11_gram13_run : box12898_11_gram11_right.bind (run row12898Orientation.signs 2 0xb183b387) = box12898_11_gram13_run0 :=
  box12898_11_gram13_run0_eq

private def box12898_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram13_run0 0 0 6 7 (59756934833212) false).map Grid.toRows)
private def box12898_11_gram13_left : Option (Grid 12) := box12898_11_gram13_leftRows.map Grid.ofRows
private theorem box12898_11_gram13_left_eq : splitChild? row12898Orientation.signs box12898_11_gram13_run0 0 0 6 7 (59756934833212) false = box12898_11_gram13_left := by decide +kernel

private def box12898_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram13_run0 0 0 6 7 (59756934833212) true).map Grid.toRows)
private def box12898_11_gram13_right : Option (Grid 12) := box12898_11_gram13_rightRows.map Grid.ofRows
private theorem box12898_11_gram13_right_eq : splitChild? row12898Orientation.signs box12898_11_gram13_run0 0 0 6 7 (59756934833212) true = box12898_11_gram13_right := by decide +kernel

private def box12898_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram13_left.bind (run row12898Orientation.signs 7 0x968797a6a9769786978393b797a6))).map Grid.toRows)
private def box12898_11_gram14_run0 : Option (Grid 12) := box12898_11_gram14_run0Rows.map Grid.ofRows
private theorem box12898_11_gram14_run0_eq : (box12898_11_gram13_left.bind (run row12898Orientation.signs 7 0x968797a6a9769786978393b797a6)) = box12898_11_gram14_run0 := by decide +kernel

private theorem box12898_11_gram14_run : box12898_11_gram13_left.bind (run row12898Orientation.signs 7 0x968797a6a9769786978393b797a6) = box12898_11_gram14_run0 :=
  box12898_11_gram14_run0_eq

def box12898_11_gram14 : Tree 12 := .close 7 0x968797a6a9769786978393b797a6
private theorem box12898_11_gram14_checked : box12898_11_gram14.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram13_left = true :=
  Tree.checkToFrom_close_eq box12898_11_gram14_run (by decide +kernel)

private def box12898_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram13_right.bind (run row12898Orientation.signs 20 0x91b221303260603193b761a7619881a39783b18391b293b7b187a37681a3a387638797a6a3766173))).map Grid.toRows)
private def box12898_11_gram15_run0 : Option (Grid 12) := box12898_11_gram15_run0Rows.map Grid.ofRows
private theorem box12898_11_gram15_run0_eq : (box12898_11_gram13_right.bind (run row12898Orientation.signs 20 0x91b221303260603193b761a7619881a39783b18391b293b7b187a37681a3a387638797a6a3766173)) = box12898_11_gram15_run0 := by decide +kernel

private theorem box12898_11_gram15_run : box12898_11_gram13_right.bind (run row12898Orientation.signs 20 0x91b221303260603193b761a7619881a39783b18391b293b7b187a37681a3a387638797a6a3766173) = box12898_11_gram15_run0 :=
  box12898_11_gram15_run0_eq

private def box12898_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram15_run0 0 0 7 8 (106876387566358) false).map Grid.toRows)
private def box12898_11_gram15_left : Option (Grid 12) := box12898_11_gram15_leftRows.map Grid.ofRows
private theorem box12898_11_gram15_left_eq : splitChild? row12898Orientation.signs box12898_11_gram15_run0 0 0 7 8 (106876387566358) false = box12898_11_gram15_left := by decide +kernel

private def box12898_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram15_run0 0 0 7 8 (106876387566358) true).map Grid.toRows)
private def box12898_11_gram15_right : Option (Grid 12) := box12898_11_gram15_rightRows.map Grid.ofRows
private theorem box12898_11_gram15_right_eq : splitChild? row12898Orientation.signs box12898_11_gram15_run0 0 0 7 8 (106876387566358) true = box12898_11_gram15_right := by decide +kernel

private def box12898_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram15_left.bind (run row12898Orientation.signs 4 0x97a6a9869786a876))).map Grid.toRows)
private def box12898_11_gram16_run0 : Option (Grid 12) := box12898_11_gram16_run0Rows.map Grid.ofRows
private theorem box12898_11_gram16_run0_eq : (box12898_11_gram15_left.bind (run row12898Orientation.signs 4 0x97a6a9869786a876)) = box12898_11_gram16_run0 := by decide +kernel

private theorem box12898_11_gram16_run : box12898_11_gram15_left.bind (run row12898Orientation.signs 4 0x97a6a9869786a876) = box12898_11_gram16_run0 :=
  box12898_11_gram16_run0_eq

def box12898_11_gram16 : Tree 12 := .close 4 0x97a6a9869786a876
private theorem box12898_11_gram16_checked : box12898_11_gram16.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram15_left = true :=
  Tree.checkToFrom_close_eq box12898_11_gram16_run (by decide +kernel)

private def box12898_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram15_right.bind (run row12898Orientation.signs 32 0x765353626532326161302130321075b965b953b963b893b753b76197b987b687938797a6a97693762176729572636032603161302130321075b921b961a7b697b3876387b187978697837183))).map Grid.toRows)
private def box12898_11_gram17_run0 : Option (Grid 12) := box12898_11_gram17_run0Rows.map Grid.ofRows
private theorem box12898_11_gram17_run0_eq : (box12898_11_gram15_right.bind (run row12898Orientation.signs 32 0x765353626532326161302130321075b965b953b963b893b753b76197b987b687938797a6a97693762176729572636032603161302130321075b921b961a7b697b3876387b187978697837183)) = box12898_11_gram17_run0 := by decide +kernel

private def box12898_11_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram17_run0.bind (run row12898Orientation.signs 6 0x765353626532326161302130))).map Grid.toRows)
private def box12898_11_gram17_run32 : Option (Grid 12) := box12898_11_gram17_run32Rows.map Grid.ofRows
private theorem box12898_11_gram17_run32_eq : (box12898_11_gram17_run0.bind (run row12898Orientation.signs 6 0x765353626532326161302130)) = box12898_11_gram17_run32 := by decide +kernel

private theorem box12898_11_gram17_run : box12898_11_gram15_right.bind (run row12898Orientation.signs 38 0x765353626532326161302130321075b965b953b963b893b753b76197b987b687938797a6a97693762176729572636032603161302130321075b921b961a7b697b3876387b187978697837183) = box12898_11_gram17_run32 :=
  run_from_eq row12898Orientation.signs 32 6 0x765353626532326161302130321075b965b953b963b893b753b76197b987b687938797a6a97693762176729572636032603161302130321075b921b961a7b697b3876387b187978697837183 box12898_11_gram17_run0_eq (box12898_11_gram17_run32_eq)

def box12898_11_gram17 : Tree 12 := .close 38 0x765353626532326161302130321075b965b953b963b893b753b76197b987b687938797a6a97693762176729572636032603161302130321075b921b961a7b697b3876387b187978697837183
private theorem box12898_11_gram17_checked : box12898_11_gram17.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram15_right = true :=
  Tree.checkToFrom_close_eq box12898_11_gram17_run (by decide +kernel)

def box12898_11_gram15 : Tree 12 := .split 20 0x91b221303260603193b761a7619881a39783b18391b293b7b187a37681a3a387638797a6a3766173 7 8 (106876387566358) box12898_11_gram16 box12898_11_gram17
private theorem box12898_11_gram15_checked : box12898_11_gram15.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram13_right = true :=
  Tree.checkToFrom_split_eq box12898_11_gram15_run box12898_11_gram15_left_eq box12898_11_gram15_right_eq box12898_11_gram16_checked box12898_11_gram17_checked

def box12898_11_gram13 : Tree 12 := .split 2 0xb183b387 6 7 (59756934833212) box12898_11_gram14 box12898_11_gram15
private theorem box12898_11_gram13_checked : box12898_11_gram13.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram11_right = true :=
  Tree.checkToFrom_split_eq box12898_11_gram13_run box12898_11_gram13_left_eq box12898_11_gram13_right_eq box12898_11_gram14_checked box12898_11_gram15_checked

def box12898_11_gram11 : Tree 12 := .split 0 0x0 7 8 (96636192340240) box12898_11_gram12 box12898_11_gram13
private theorem box12898_11_gram11_checked : box12898_11_gram11.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box12898_11_gram11_run box12898_11_gram11_left_eq box12898_11_gram11_right_eq box12898_11_gram12_checked box12898_11_gram13_checked

def box12898_11_gram5 : Tree 12 := .split 0 0x0 6 7 (48336613357174) box12898_11_gram6 box12898_11_gram11
private theorem box12898_11_gram5_checked : box12898_11_gram5.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box12898_11_gram5_run box12898_11_gram5_left_eq box12898_11_gram5_right_eq box12898_11_gram6_checked box12898_11_gram11_checked

def box12898_11_gram3 : Tree 12 := .split 0 0x0 7 8 (76155801888004) box12898_11_gram4 box12898_11_gram5
private theorem box12898_11_gram3_checked : box12898_11_gram3.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box12898_11_gram3_run box12898_11_gram3_left_eq box12898_11_gram3_right_eq box12898_11_gram4_checked box12898_11_gram5_checked

private def box12898_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram2_right.bind (run row12898Orientation.signs 1 0x6173))).map Grid.toRows)
private def box12898_11_gram18_run0 : Option (Grid 12) := box12898_11_gram18_run0Rows.map Grid.ofRows
private theorem box12898_11_gram18_run0_eq : (box12898_11_gram2_right.bind (run row12898Orientation.signs 1 0x6173)) = box12898_11_gram18_run0 := by decide +kernel

private theorem box12898_11_gram18_run : box12898_11_gram2_right.bind (run row12898Orientation.signs 1 0x6173) = box12898_11_gram18_run0 :=
  box12898_11_gram18_run0_eq

private def box12898_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram18_run0 0 0 7 8 (76155801888004) false).map Grid.toRows)
private def box12898_11_gram18_left : Option (Grid 12) := box12898_11_gram18_leftRows.map Grid.ofRows
private theorem box12898_11_gram18_left_eq : splitChild? row12898Orientation.signs box12898_11_gram18_run0 0 0 7 8 (76155801888004) false = box12898_11_gram18_left := by decide +kernel

private def box12898_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram18_run0 0 0 7 8 (76155801888004) true).map Grid.toRows)
private def box12898_11_gram18_right : Option (Grid 12) := box12898_11_gram18_rightRows.map Grid.ofRows
private theorem box12898_11_gram18_right_eq : splitChild? row12898Orientation.signs box12898_11_gram18_run0 0 0 7 8 (76155801888004) true = box12898_11_gram18_right := by decide +kernel

private def box12898_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram18_left.bind (run row12898Orientation.signs 6 0xa87171a881a7a1878173a871))).map Grid.toRows)
private def box12898_11_gram19_run0 : Option (Grid 12) := box12898_11_gram19_run0Rows.map Grid.ofRows
private theorem box12898_11_gram19_run0_eq : (box12898_11_gram18_left.bind (run row12898Orientation.signs 6 0xa87171a881a7a1878173a871)) = box12898_11_gram19_run0 := by decide +kernel

private theorem box12898_11_gram19_run : box12898_11_gram18_left.bind (run row12898Orientation.signs 6 0xa87171a881a7a1878173a871) = box12898_11_gram19_run0 :=
  box12898_11_gram19_run0_eq

def box12898_11_gram19 : Tree 12 := .close 6 0xa87171a881a7a1878173a871
private theorem box12898_11_gram19_checked : box12898_11_gram19.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram18_left = true :=
  Tree.checkToFrom_close_eq box12898_11_gram19_run (by decide +kernel)

private theorem box12898_11_gram20_run : box12898_11_gram18_right.bind (run row12898Orientation.signs 0 0x0) = box12898_11_gram18_right :=
  run_from_zero row12898Orientation.signs 0 box12898_11_gram18_right

private def box12898_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram18_right 0 0 6 7 (94017899261326) false).map Grid.toRows)
private def box12898_11_gram20_left : Option (Grid 12) := box12898_11_gram20_leftRows.map Grid.ofRows
private theorem box12898_11_gram20_left_eq : splitChild? row12898Orientation.signs box12898_11_gram18_right 0 0 6 7 (94017899261326) false = box12898_11_gram20_left := by decide +kernel

private def box12898_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram18_right 0 0 6 7 (94017899261326) true).map Grid.toRows)
private def box12898_11_gram20_right : Option (Grid 12) := box12898_11_gram20_rightRows.map Grid.ofRows
private theorem box12898_11_gram20_right_eq : splitChild? row12898Orientation.signs box12898_11_gram18_right 0 0 6 7 (94017899261326) true = box12898_11_gram20_right := by decide +kernel

private def box12898_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram20_left.bind (run row12898Orientation.signs 2 0x81a3a376))).map Grid.toRows)
private def box12898_11_gram21_run0 : Option (Grid 12) := box12898_11_gram21_run0Rows.map Grid.ofRows
private theorem box12898_11_gram21_run0_eq : (box12898_11_gram20_left.bind (run row12898Orientation.signs 2 0x81a3a376)) = box12898_11_gram21_run0 := by decide +kernel

private theorem box12898_11_gram21_run : box12898_11_gram20_left.bind (run row12898Orientation.signs 2 0x81a3a376) = box12898_11_gram21_run0 :=
  box12898_11_gram21_run0_eq

private def box12898_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram21_run0 0 0 7 8 (96636192340240) false).map Grid.toRows)
private def box12898_11_gram21_left : Option (Grid 12) := box12898_11_gram21_leftRows.map Grid.ofRows
private theorem box12898_11_gram21_left_eq : splitChild? row12898Orientation.signs box12898_11_gram21_run0 0 0 7 8 (96636192340240) false = box12898_11_gram21_left := by decide +kernel

private def box12898_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram21_run0 0 0 7 8 (96636192340240) true).map Grid.toRows)
private def box12898_11_gram21_right : Option (Grid 12) := box12898_11_gram21_rightRows.map Grid.ofRows
private theorem box12898_11_gram21_right_eq : splitChild? row12898Orientation.signs box12898_11_gram21_run0 0 0 7 8 (96636192340240) true = box12898_11_gram21_right := by decide +kernel

private def box12898_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram21_left.bind (run row12898Orientation.signs 7 0x31a881a7a387a187a8768173a871))).map Grid.toRows)
private def box12898_11_gram22_run0 : Option (Grid 12) := box12898_11_gram22_run0Rows.map Grid.ofRows
private theorem box12898_11_gram22_run0_eq : (box12898_11_gram21_left.bind (run row12898Orientation.signs 7 0x31a881a7a387a187a8768173a871)) = box12898_11_gram22_run0 := by decide +kernel

private theorem box12898_11_gram22_run : box12898_11_gram21_left.bind (run row12898Orientation.signs 7 0x31a881a7a387a187a8768173a871) = box12898_11_gram22_run0 :=
  box12898_11_gram22_run0_eq

def box12898_11_gram22 : Tree 12 := .close 7 0x31a881a7a387a187a8768173a871
private theorem box12898_11_gram22_checked : box12898_11_gram22.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram21_left = true :=
  Tree.checkToFrom_close_eq box12898_11_gram22_run (by decide +kernel)

private def box12898_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram21_right.bind (run row12898Orientation.signs 8 0x61a7619891b2b18781a3b183b387a387))).map Grid.toRows)
private def box12898_11_gram23_run0 : Option (Grid 12) := box12898_11_gram23_run0Rows.map Grid.ofRows
private theorem box12898_11_gram23_run0_eq : (box12898_11_gram21_right.bind (run row12898Orientation.signs 8 0x61a7619891b2b18781a3b183b387a387)) = box12898_11_gram23_run0 := by decide +kernel

private theorem box12898_11_gram23_run : box12898_11_gram21_right.bind (run row12898Orientation.signs 8 0x61a7619891b2b18781a3b183b387a387) = box12898_11_gram23_run0 :=
  box12898_11_gram23_run0_eq

private def box12898_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram23_run0 0 0 6 7 (82597577785288) false).map Grid.toRows)
private def box12898_11_gram23_left : Option (Grid 12) := box12898_11_gram23_leftRows.map Grid.ofRows
private theorem box12898_11_gram23_left_eq : splitChild? row12898Orientation.signs box12898_11_gram23_run0 0 0 6 7 (82597577785288) false = box12898_11_gram23_left := by decide +kernel

private def box12898_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram23_run0 0 0 6 7 (82597577785288) true).map Grid.toRows)
private def box12898_11_gram23_right : Option (Grid 12) := box12898_11_gram23_rightRows.map Grid.ofRows
private theorem box12898_11_gram23_right_eq : splitChild? row12898Orientation.signs box12898_11_gram23_run0 0 0 6 7 (82597577785288) true = box12898_11_gram23_right := by decide +kernel

private def box12898_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram23_left.bind (run row12898Orientation.signs 2 0x81a3a376))).map Grid.toRows)
private def box12898_11_gram24_run0 : Option (Grid 12) := box12898_11_gram24_run0Rows.map Grid.ofRows
private theorem box12898_11_gram24_run0_eq : (box12898_11_gram23_left.bind (run row12898Orientation.signs 2 0x81a3a376)) = box12898_11_gram24_run0 := by decide +kernel

private theorem box12898_11_gram24_run : box12898_11_gram23_left.bind (run row12898Orientation.signs 2 0x81a3a376) = box12898_11_gram24_run0 :=
  box12898_11_gram24_run0_eq

private def box12898_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram24_run0 0 0 7 8 (106876387566358) false).map Grid.toRows)
private def box12898_11_gram24_left : Option (Grid 12) := box12898_11_gram24_leftRows.map Grid.ofRows
private theorem box12898_11_gram24_left_eq : splitChild? row12898Orientation.signs box12898_11_gram24_run0 0 0 7 8 (106876387566358) false = box12898_11_gram24_left := by decide +kernel

private def box12898_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram24_run0 0 0 7 8 (106876387566358) true).map Grid.toRows)
private def box12898_11_gram24_right : Option (Grid 12) := box12898_11_gram24_rightRows.map Grid.ofRows
private theorem box12898_11_gram24_right_eq : splitChild? row12898Orientation.signs box12898_11_gram24_run0 0 0 7 8 (106876387566358) true = box12898_11_gram24_right := by decide +kernel

private def box12898_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram24_left.bind (run row12898Orientation.signs 3 0xa187a8768173))).map Grid.toRows)
private def box12898_11_gram25_run0 : Option (Grid 12) := box12898_11_gram25_run0Rows.map Grid.ofRows
private theorem box12898_11_gram25_run0_eq : (box12898_11_gram24_left.bind (run row12898Orientation.signs 3 0xa187a8768173)) = box12898_11_gram25_run0 := by decide +kernel

private theorem box12898_11_gram25_run : box12898_11_gram24_left.bind (run row12898Orientation.signs 3 0xa187a8768173) = box12898_11_gram25_run0 :=
  box12898_11_gram25_run0_eq

def box12898_11_gram25 : Tree 12 := .close 3 0xa187a8768173
private theorem box12898_11_gram25_checked : box12898_11_gram25.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box12898_11_gram25_run (by decide +kernel)

private def box12898_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram24_right.bind (run row12898Orientation.signs 16 0x63212130612032102176726360312130321021767263321021b961a7b1877183))).map Grid.toRows)
private def box12898_11_gram26_run0 : Option (Grid 12) := box12898_11_gram26_run0Rows.map Grid.ofRows
private theorem box12898_11_gram26_run0_eq : (box12898_11_gram24_right.bind (run row12898Orientation.signs 16 0x63212130612032102176726360312130321021767263321021b961a7b1877183)) = box12898_11_gram26_run0 := by decide +kernel

private theorem box12898_11_gram26_run : box12898_11_gram24_right.bind (run row12898Orientation.signs 16 0x63212130612032102176726360312130321021767263321021b961a7b1877183) = box12898_11_gram26_run0 :=
  box12898_11_gram26_run0_eq

def box12898_11_gram26 : Tree 12 := .close 16 0x63212130612032102176726360312130321021767263321021b961a7b1877183
private theorem box12898_11_gram26_checked : box12898_11_gram26.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box12898_11_gram26_run (by decide +kernel)

def box12898_11_gram24 : Tree 12 := .split 2 0x81a3a376 7 8 (106876387566358) box12898_11_gram25 box12898_11_gram26
private theorem box12898_11_gram24_checked : box12898_11_gram24.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram23_left = true :=
  Tree.checkToFrom_split_eq box12898_11_gram24_run box12898_11_gram24_left_eq box12898_11_gram24_right_eq box12898_11_gram25_checked box12898_11_gram26_checked

private def box12898_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram23_right.bind (run row12898Orientation.signs 15 0x632121306120321061a721767263716360312130321061a7217661737263))).map Grid.toRows)
private def box12898_11_gram27_run0 : Option (Grid 12) := box12898_11_gram27_run0Rows.map Grid.ofRows
private theorem box12898_11_gram27_run0_eq : (box12898_11_gram23_right.bind (run row12898Orientation.signs 15 0x632121306120321061a721767263716360312130321061a7217661737263)) = box12898_11_gram27_run0 := by decide +kernel

private theorem box12898_11_gram27_run : box12898_11_gram23_right.bind (run row12898Orientation.signs 15 0x632121306120321061a721767263716360312130321061a7217661737263) = box12898_11_gram27_run0 :=
  box12898_11_gram27_run0_eq

def box12898_11_gram27 : Tree 12 := .close 15 0x632121306120321061a721767263716360312130321061a7217661737263
private theorem box12898_11_gram27_checked : box12898_11_gram27.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram23_right = true :=
  Tree.checkToFrom_close_eq box12898_11_gram27_run (by decide +kernel)

def box12898_11_gram23 : Tree 12 := .split 8 0x61a7619891b2b18781a3b183b387a387 6 7 (82597577785288) box12898_11_gram24 box12898_11_gram27
private theorem box12898_11_gram23_checked : box12898_11_gram23.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram21_right = true :=
  Tree.checkToFrom_split_eq box12898_11_gram23_run box12898_11_gram23_left_eq box12898_11_gram23_right_eq box12898_11_gram24_checked box12898_11_gram27_checked

def box12898_11_gram21 : Tree 12 := .split 2 0x81a3a376 7 8 (96636192340240) box12898_11_gram22 box12898_11_gram23
private theorem box12898_11_gram21_checked : box12898_11_gram21.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram20_left = true :=
  Tree.checkToFrom_split_eq box12898_11_gram21_run box12898_11_gram21_left_eq box12898_11_gram21_right_eq box12898_11_gram22_checked box12898_11_gram23_checked

private def box12898_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram20_right.bind (run row12898Orientation.signs 3 0xa37663a76173))).map Grid.toRows)
private def box12898_11_gram28_run0 : Option (Grid 12) := box12898_11_gram28_run0Rows.map Grid.ofRows
private theorem box12898_11_gram28_run0_eq : (box12898_11_gram20_right.bind (run row12898Orientation.signs 3 0xa37663a76173)) = box12898_11_gram28_run0 := by decide +kernel

private theorem box12898_11_gram28_run : box12898_11_gram20_right.bind (run row12898Orientation.signs 3 0xa37663a76173) = box12898_11_gram28_run0 :=
  box12898_11_gram28_run0_eq

private def box12898_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram28_run0 0 0 7 8 (96636192340240) false).map Grid.toRows)
private def box12898_11_gram28_left : Option (Grid 12) := box12898_11_gram28_leftRows.map Grid.ofRows
private theorem box12898_11_gram28_left_eq : splitChild? row12898Orientation.signs box12898_11_gram28_run0 0 0 7 8 (96636192340240) false = box12898_11_gram28_left := by decide +kernel

private def box12898_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram28_run0 0 0 7 8 (96636192340240) true).map Grid.toRows)
private def box12898_11_gram28_right : Option (Grid 12) := box12898_11_gram28_rightRows.map Grid.ofRows
private theorem box12898_11_gram28_right_eq : splitChild? row12898Orientation.signs box12898_11_gram28_run0 0 0 7 8 (96636192340240) true = box12898_11_gram28_right := by decide +kernel

private def box12898_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram28_left.bind (run row12898Orientation.signs 5 0xa18781a3718381a7a387))).map Grid.toRows)
private def box12898_11_gram29_run0 : Option (Grid 12) := box12898_11_gram29_run0Rows.map Grid.ofRows
private theorem box12898_11_gram29_run0_eq : (box12898_11_gram28_left.bind (run row12898Orientation.signs 5 0xa18781a3718381a7a387)) = box12898_11_gram29_run0 := by decide +kernel

private theorem box12898_11_gram29_run : box12898_11_gram28_left.bind (run row12898Orientation.signs 5 0xa18781a3718381a7a387) = box12898_11_gram29_run0 :=
  box12898_11_gram29_run0_eq

def box12898_11_gram29 : Tree 12 := .close 5 0xa18781a3718381a7a387
private theorem box12898_11_gram29_checked : box12898_11_gram29.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram28_left = true :=
  Tree.checkToFrom_close_eq box12898_11_gram29_run (by decide +kernel)

private def box12898_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram28_right.bind (run row12898Orientation.signs 4 0x918393b6b687b387))).map Grid.toRows)
private def box12898_11_gram30_run0 : Option (Grid 12) := box12898_11_gram30_run0Rows.map Grid.ofRows
private theorem box12898_11_gram30_run0_eq : (box12898_11_gram28_right.bind (run row12898Orientation.signs 4 0x918393b6b687b387)) = box12898_11_gram30_run0 := by decide +kernel

private theorem box12898_11_gram30_run : box12898_11_gram28_right.bind (run row12898Orientation.signs 4 0x918393b6b687b387) = box12898_11_gram30_run0 :=
  box12898_11_gram30_run0_eq

private def box12898_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram30_run0 0 0 6 7 (105438220737364) false).map Grid.toRows)
private def box12898_11_gram30_left : Option (Grid 12) := box12898_11_gram30_leftRows.map Grid.ofRows
private theorem box12898_11_gram30_left_eq : splitChild? row12898Orientation.signs box12898_11_gram30_run0 0 0 6 7 (105438220737364) false = box12898_11_gram30_left := by decide +kernel

private def box12898_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_11_gram30_run0 0 0 6 7 (105438220737364) true).map Grid.toRows)
private def box12898_11_gram30_right : Option (Grid 12) := box12898_11_gram30_rightRows.map Grid.ofRows
private theorem box12898_11_gram30_right_eq : splitChild? row12898Orientation.signs box12898_11_gram30_run0 0 0 6 7 (105438220737364) true = box12898_11_gram30_right := by decide +kernel

private def box12898_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram30_left.bind (run row12898Orientation.signs 24 0x612061a7217672957163603260312130321021b961a7918797a672a6a9839783b1837183619893b797a681a3a983a376))).map Grid.toRows)
private def box12898_11_gram31_run0 : Option (Grid 12) := box12898_11_gram31_run0Rows.map Grid.ofRows
private theorem box12898_11_gram31_run0_eq : (box12898_11_gram30_left.bind (run row12898Orientation.signs 24 0x612061a7217672957163603260312130321021b961a7918797a672a6a9839783b1837183619893b797a681a3a983a376)) = box12898_11_gram31_run0 := by decide +kernel

private theorem box12898_11_gram31_run : box12898_11_gram30_left.bind (run row12898Orientation.signs 24 0x612061a7217672957163603260312130321021b961a7918797a672a6a9839783b1837183619893b797a681a3a983a376) = box12898_11_gram31_run0 :=
  box12898_11_gram31_run0_eq

def box12898_11_gram31 : Tree 12 := .close 24 0x612061a7217672957163603260312130321021b961a7918797a672a6a9839783b1837183619893b797a681a3a983a376
private theorem box12898_11_gram31_checked : box12898_11_gram31.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram30_left = true :=
  Tree.checkToFrom_close_eq box12898_11_gram31_run (by decide +kernel)

private def box12898_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_11_gram30_right.bind (run row12898Orientation.signs 7 0x76a16198918781a39786a3766173))).map Grid.toRows)
private def box12898_11_gram32_run0 : Option (Grid 12) := box12898_11_gram32_run0Rows.map Grid.ofRows
private theorem box12898_11_gram32_run0_eq : (box12898_11_gram30_right.bind (run row12898Orientation.signs 7 0x76a16198918781a39786a3766173)) = box12898_11_gram32_run0 := by decide +kernel

private theorem box12898_11_gram32_run : box12898_11_gram30_right.bind (run row12898Orientation.signs 7 0x76a16198918781a39786a3766173) = box12898_11_gram32_run0 :=
  box12898_11_gram32_run0_eq

def box12898_11_gram32 : Tree 12 := .close 7 0x76a16198918781a39786a3766173
private theorem box12898_11_gram32_checked : box12898_11_gram32.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram30_right = true :=
  Tree.checkToFrom_close_eq box12898_11_gram32_run (by decide +kernel)

def box12898_11_gram30 : Tree 12 := .split 4 0x918393b6b687b387 6 7 (105438220737364) box12898_11_gram31 box12898_11_gram32
private theorem box12898_11_gram30_checked : box12898_11_gram30.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram28_right = true :=
  Tree.checkToFrom_split_eq box12898_11_gram30_run box12898_11_gram30_left_eq box12898_11_gram30_right_eq box12898_11_gram31_checked box12898_11_gram32_checked

def box12898_11_gram28 : Tree 12 := .split 3 0xa37663a76173 7 8 (96636192340240) box12898_11_gram29 box12898_11_gram30
private theorem box12898_11_gram28_checked : box12898_11_gram28.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram20_right = true :=
  Tree.checkToFrom_split_eq box12898_11_gram28_run box12898_11_gram28_left_eq box12898_11_gram28_right_eq box12898_11_gram29_checked box12898_11_gram30_checked

def box12898_11_gram20 : Tree 12 := .split 0 0x0 6 7 (94017899261326) box12898_11_gram21 box12898_11_gram28
private theorem box12898_11_gram20_checked : box12898_11_gram20.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram18_right = true :=
  Tree.checkToFrom_split_eq box12898_11_gram20_run box12898_11_gram20_left_eq box12898_11_gram20_right_eq box12898_11_gram21_checked box12898_11_gram28_checked

def box12898_11_gram18 : Tree 12 := .split 1 0x6173 7 8 (76155801888004) box12898_11_gram19 box12898_11_gram20
private theorem box12898_11_gram18_checked : box12898_11_gram18.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box12898_11_gram18_run box12898_11_gram18_left_eq box12898_11_gram18_right_eq box12898_11_gram19_checked box12898_11_gram20_checked

def box12898_11_gram2 : Tree 12 := .split 2 0x97b88173 6 7 (71177256309250) box12898_11_gram3 box12898_11_gram18
theorem box12898_11_gram2_checked : box12898_11_gram2.checkToFrom row12898Orientation.signs (fun _ => false) box12898_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box12898_11_gram2_run box12898_11_gram2_left_eq box12898_11_gram2_right_eq box12898_11_gram3_checked box12898_11_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
