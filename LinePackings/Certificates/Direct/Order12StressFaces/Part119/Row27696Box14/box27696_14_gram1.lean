module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box14.Bounds

/-! # Gram checks for row 27696 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27696_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram0_left.bind (run row27696Orientation.signs 5 0x73b842b7b397b79676b4))).map Grid.toRows)
private def box27696_14_gram1_run0 : Option (Grid 12) := box27696_14_gram1_run0Rows.map Grid.ofRows
private theorem box27696_14_gram1_run0_eq : (box27696_14_gram0_left.bind (run row27696Orientation.signs 5 0x73b842b7b397b79676b4)) = box27696_14_gram1_run0 := by decide +kernel

private theorem box27696_14_gram1_run : box27696_14_gram0_left.bind (run row27696Orientation.signs 5 0x73b842b7b397b79676b4) = box27696_14_gram1_run0 :=
  box27696_14_gram1_run0_eq

private def box27696_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram1_run0 0 0 6 7 (81890220338081) false).map Grid.toRows)
private def box27696_14_gram1_left : Option (Grid 12) := box27696_14_gram1_leftRows.map Grid.ofRows
private theorem box27696_14_gram1_left_eq : splitChild? row27696Orientation.signs box27696_14_gram1_run0 0 0 6 7 (81890220338081) false = box27696_14_gram1_left := by decide +kernel

private def box27696_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram1_run0 0 0 6 7 (81890220338081) true).map Grid.toRows)
private def box27696_14_gram1_right : Option (Grid 12) := box27696_14_gram1_rightRows.map Grid.ofRows
private theorem box27696_14_gram1_right_eq : splitChild? row27696Orientation.signs box27696_14_gram1_run0 0 0 6 7 (81890220338081) true = box27696_14_gram1_right := by decide +kernel

private def box27696_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram1_left.bind (run row27696Orientation.signs 1 0xb576))).map Grid.toRows)
private def box27696_14_gram2_run0 : Option (Grid 12) := box27696_14_gram2_run0Rows.map Grid.ofRows
private theorem box27696_14_gram2_run0_eq : (box27696_14_gram1_left.bind (run row27696Orientation.signs 1 0xb576)) = box27696_14_gram2_run0 := by decide +kernel

private theorem box27696_14_gram2_run : box27696_14_gram1_left.bind (run row27696Orientation.signs 1 0xb576) = box27696_14_gram2_run0 :=
  box27696_14_gram2_run0_eq

private def box27696_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram2_run0 0 0 7 11 (-134961537402305) false).map Grid.toRows)
private def box27696_14_gram2_left : Option (Grid 12) := box27696_14_gram2_leftRows.map Grid.ofRows
private theorem box27696_14_gram2_left_eq : splitChild? row27696Orientation.signs box27696_14_gram2_run0 0 0 7 11 (-134961537402305) false = box27696_14_gram2_left := by decide +kernel

private def box27696_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram2_run0 0 0 7 11 (-134961537402305) true).map Grid.toRows)
private def box27696_14_gram2_right : Option (Grid 12) := box27696_14_gram2_rightRows.map Grid.ofRows
private theorem box27696_14_gram2_right_eq : splitChild? row27696Orientation.signs box27696_14_gram2_run0 0 0 7 11 (-134961537402305) true = box27696_14_gram2_right := by decide +kernel

private def box27696_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram2_left.bind (run row27696Orientation.signs 2 0x412042b7))).map Grid.toRows)
private def box27696_14_gram3_run0 : Option (Grid 12) := box27696_14_gram3_run0Rows.map Grid.ofRows
private theorem box27696_14_gram3_run0_eq : (box27696_14_gram2_left.bind (run row27696Orientation.signs 2 0x412042b7)) = box27696_14_gram3_run0 := by decide +kernel

private theorem box27696_14_gram3_run : box27696_14_gram2_left.bind (run row27696Orientation.signs 2 0x412042b7) = box27696_14_gram3_run0 :=
  box27696_14_gram3_run0_eq

def box27696_14_gram3 : Tree 12 := .close 2 0x412042b7
private theorem box27696_14_gram3_checked : box27696_14_gram3.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box27696_14_gram3_run (by decide +kernel)

private def box27696_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram2_right.bind (run row27696Orientation.signs 10 0x75bab58775bab58785ba75bab58785ba75baa8b7))).map Grid.toRows)
private def box27696_14_gram4_run0 : Option (Grid 12) := box27696_14_gram4_run0Rows.map Grid.ofRows
private theorem box27696_14_gram4_run0_eq : (box27696_14_gram2_right.bind (run row27696Orientation.signs 10 0x75bab58775bab58785ba75bab58785ba75baa8b7)) = box27696_14_gram4_run0 := by decide +kernel

private theorem box27696_14_gram4_run : box27696_14_gram2_right.bind (run row27696Orientation.signs 10 0x75bab58775bab58785ba75bab58785ba75baa8b7) = box27696_14_gram4_run0 :=
  box27696_14_gram4_run0_eq

private def box27696_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram4_run0 0 0 6 7 (55883296145841) false).map Grid.toRows)
private def box27696_14_gram4_left : Option (Grid 12) := box27696_14_gram4_leftRows.map Grid.ofRows
private theorem box27696_14_gram4_left_eq : splitChild? row27696Orientation.signs box27696_14_gram4_run0 0 0 6 7 (55883296145841) false = box27696_14_gram4_left := by decide +kernel

private def box27696_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram4_run0 0 0 6 7 (55883296145841) true).map Grid.toRows)
private def box27696_14_gram4_right : Option (Grid 12) := box27696_14_gram4_rightRows.map Grid.ofRows
private theorem box27696_14_gram4_right_eq : splitChild? row27696Orientation.signs box27696_14_gram4_run0 0 0 6 7 (55883296145841) true = box27696_14_gram4_right := by decide +kernel

private def box27696_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram4_left.bind (run row27696Orientation.signs 32 0x75bab587b5969576856375bab587b59695766375856375bab587b59695766375856375bab587b59695766375856375bab587b59695766375856375bab587b59695766375856375bab587b59695766375856375bab587b59695766375856375bab587b59695766375856375bab587b59695766375856375bab5876375856375bab58797b685766375))).map Grid.toRows)
private def box27696_14_gram5_run0 : Option (Grid 12) := box27696_14_gram5_run0Rows.map Grid.ofRows
private theorem box27696_14_gram5_run0_eq : (box27696_14_gram4_left.bind (run row27696Orientation.signs 32 0x75bab587b5969576856375bab587b59695766375856375bab587b59695766375856375bab587b59695766375856375bab587b59695766375856375bab587b59695766375856375bab587b59695766375856375bab587b59695766375856375bab587b59695766375856375bab587b59695766375856375bab5876375856375bab58797b685766375)) = box27696_14_gram5_run0 := by decide +kernel

private def box27696_14_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram5_run0.bind (run row27696Orientation.signs 32 0x75bab587b5969576856375bab587b59695766375856375bab587b59695766375856375bab587b59695766375856375bab587b59695766375856375bab587b59695766375856375ba))).map Grid.toRows)
private def box27696_14_gram5_run32 : Option (Grid 12) := box27696_14_gram5_run32Rows.map Grid.ofRows
private theorem box27696_14_gram5_run32_eq : (box27696_14_gram5_run0.bind (run row27696Orientation.signs 32 0x75bab587b5969576856375bab587b59695766375856375bab587b59695766375856375bab587b59695766375856375bab587b59695766375856375bab587b59695766375856375ba)) = box27696_14_gram5_run32 := by decide +kernel

private def box27696_14_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram5_run32.bind (run row27696Orientation.signs 4 0x75bab587b5969576))).map Grid.toRows)
private def box27696_14_gram5_run64 : Option (Grid 12) := box27696_14_gram5_run64Rows.map Grid.ofRows
private theorem box27696_14_gram5_run64_eq : (box27696_14_gram5_run32.bind (run row27696Orientation.signs 4 0x75bab587b5969576)) = box27696_14_gram5_run64 := by decide +kernel

private theorem box27696_14_gram5_run : box27696_14_gram4_left.bind (run row27696Orientation.signs 68 0x75bab587b5969576856375bab587b59695766375856375bab587b59695766375856375bab587b59695766375856375bab587b59695766375856375bab587b59695766375856375bab587b59695766375856375bab587b59695766375856375bab587b59695766375856375bab587b59695766375856375bab5876375856375bab58797b685766375) = box27696_14_gram5_run64 :=
  run_from_eq row27696Orientation.signs 32 36 0x75bab587b5969576856375bab587b59695766375856375bab587b59695766375856375bab587b59695766375856375bab587b59695766375856375bab587b59695766375856375bab587b59695766375856375bab587b59695766375856375bab587b59695766375856375bab587b59695766375856375bab5876375856375bab58797b685766375 box27696_14_gram5_run0_eq (run_from_eq row27696Orientation.signs 32 4 0x75bab587b5969576856375bab587b59695766375856375bab587b59695766375856375bab587b59695766375856375bab587b59695766375856375bab587b59695766375856375ba box27696_14_gram5_run32_eq (box27696_14_gram5_run64_eq))

private def box27696_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram5_run64 0 0 7 11 (-121654060327662) false).map Grid.toRows)
private def box27696_14_gram5_left : Option (Grid 12) := box27696_14_gram5_leftRows.map Grid.ofRows
private theorem box27696_14_gram5_left_eq : splitChild? row27696Orientation.signs box27696_14_gram5_run64 0 0 7 11 (-121654060327662) false = box27696_14_gram5_left := by decide +kernel

private def box27696_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram5_run64 0 0 7 11 (-121654060327662) true).map Grid.toRows)
private def box27696_14_gram5_right : Option (Grid 12) := box27696_14_gram5_rightRows.map Grid.ofRows
private theorem box27696_14_gram5_right_eq : splitChild? row27696Orientation.signs box27696_14_gram5_run64 0 0 7 11 (-121654060327662) true = box27696_14_gram5_right := by decide +kernel

private def box27696_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram5_left.bind (run row27696Orientation.signs 21 0xa387a895a395a9859875736585639853865385ba75baa3b873b8a8b7b397b58797b695b6b57653766375))).map Grid.toRows)
private def box27696_14_gram6_run0 : Option (Grid 12) := box27696_14_gram6_run0Rows.map Grid.ofRows
private theorem box27696_14_gram6_run0_eq : (box27696_14_gram5_left.bind (run row27696Orientation.signs 21 0xa387a895a395a9859875736585639853865385ba75baa3b873b8a8b7b397b58797b695b6b57653766375)) = box27696_14_gram6_run0 := by decide +kernel

private theorem box27696_14_gram6_run : box27696_14_gram5_left.bind (run row27696Orientation.signs 21 0xa387a895a395a9859875736585639853865385ba75baa3b873b8a8b7b397b58797b695b6b57653766375) = box27696_14_gram6_run0 :=
  box27696_14_gram6_run0_eq

def box27696_14_gram6 : Tree 12 := .close 21 0xa387a895a395a9859875736585639853865385ba75baa3b873b8a8b7b397b58797b695b6b57653766375
private theorem box27696_14_gram6_checked : box27696_14_gram6.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box27696_14_gram6_run (by decide +kernel)

private def box27696_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram5_right.bind (run row27696Orientation.signs 31 0x63b9b387b796978563757365856375639853765385ba75ba73b8b58795b6b396b5765376637585637563865385ba75ba73b8a8b7b587b396b576b3766375))).map Grid.toRows)
private def box27696_14_gram7_run0 : Option (Grid 12) := box27696_14_gram7_run0Rows.map Grid.ofRows
private theorem box27696_14_gram7_run0_eq : (box27696_14_gram5_right.bind (run row27696Orientation.signs 31 0x63b9b387b796978563757365856375639853765385ba75ba73b8b58795b6b396b5765376637585637563865385ba75ba73b8a8b7b587b396b576b3766375)) = box27696_14_gram7_run0 := by decide +kernel

private theorem box27696_14_gram7_run : box27696_14_gram5_right.bind (run row27696Orientation.signs 31 0x63b9b387b796978563757365856375639853765385ba75ba73b8b58795b6b396b5765376637585637563865385ba75ba73b8a8b7b587b396b576b3766375) = box27696_14_gram7_run0 :=
  box27696_14_gram7_run0_eq

def box27696_14_gram7 : Tree 12 := .close 31 0x63b9b387b796978563757365856375639853765385ba75ba73b8b58795b6b396b5765376637585637563865385ba75ba73b8a8b7b587b396b576b3766375
private theorem box27696_14_gram7_checked : box27696_14_gram7.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram5_right = true :=
  Tree.checkToFrom_close_eq box27696_14_gram7_run (by decide +kernel)

def box27696_14_gram5 : Tree 12 := .split 68 0x75bab587b5969576856375bab587b59695766375856375bab587b59695766375856375bab587b59695766375856375bab587b59695766375856375bab587b59695766375856375bab587b59695766375856375bab587b59695766375856375bab587b59695766375856375bab587b59695766375856375bab5876375856375bab58797b685766375 7 11 (-121654060327662) box27696_14_gram6 box27696_14_gram7
private theorem box27696_14_gram5_checked : box27696_14_gram5.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box27696_14_gram5_run box27696_14_gram5_left_eq box27696_14_gram5_right_eq box27696_14_gram6_checked box27696_14_gram7_checked

private def box27696_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram4_right.bind (run row27696Orientation.signs 2 0x75bab576))).map Grid.toRows)
private def box27696_14_gram8_run0 : Option (Grid 12) := box27696_14_gram8_run0Rows.map Grid.ofRows
private theorem box27696_14_gram8_run0_eq : (box27696_14_gram4_right.bind (run row27696Orientation.signs 2 0x75bab576)) = box27696_14_gram8_run0 := by decide +kernel

private theorem box27696_14_gram8_run : box27696_14_gram4_right.bind (run row27696Orientation.signs 2 0x75bab576) = box27696_14_gram8_run0 :=
  box27696_14_gram8_run0_eq

private def box27696_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram8_run0 0 0 7 11 (-121654060327662) false).map Grid.toRows)
private def box27696_14_gram8_left : Option (Grid 12) := box27696_14_gram8_leftRows.map Grid.ofRows
private theorem box27696_14_gram8_left_eq : splitChild? row27696Orientation.signs box27696_14_gram8_run0 0 0 7 11 (-121654060327662) false = box27696_14_gram8_left := by decide +kernel

private def box27696_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram8_run0 0 0 7 11 (-121654060327662) true).map Grid.toRows)
private def box27696_14_gram8_right : Option (Grid 12) := box27696_14_gram8_rightRows.map Grid.ofRows
private theorem box27696_14_gram8_right_eq : splitChild? row27696Orientation.signs box27696_14_gram8_run0 0 0 7 11 (-121654060327662) true = box27696_14_gram8_right := by decide +kernel

private def box27696_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram8_left.bind (run row27696Orientation.signs 22 0x73967695637597659573975375ba73b8b5a7b3a7b387b596a395957375baa3b873b8b5a7b397a39797b6b576))).map Grid.toRows)
private def box27696_14_gram9_run0 : Option (Grid 12) := box27696_14_gram9_run0Rows.map Grid.ofRows
private theorem box27696_14_gram9_run0_eq : (box27696_14_gram8_left.bind (run row27696Orientation.signs 22 0x73967695637597659573975375ba73b8b5a7b3a7b387b596a395957375baa3b873b8b5a7b397a39797b6b576)) = box27696_14_gram9_run0 := by decide +kernel

private theorem box27696_14_gram9_run : box27696_14_gram8_left.bind (run row27696Orientation.signs 22 0x73967695637597659573975375ba73b8b5a7b3a7b387b596a395957375baa3b873b8b5a7b397a39797b6b576) = box27696_14_gram9_run0 :=
  box27696_14_gram9_run0_eq

def box27696_14_gram9 : Tree 12 := .close 22 0x73967695637597659573975375ba73b8b5a7b3a7b387b596a395957375baa3b873b8b5a7b397a39797b6b576
private theorem box27696_14_gram9_checked : box27696_14_gram9.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box27696_14_gram9_run (by decide +kernel)

private def box27696_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram8_right.bind (run row27696Orientation.signs 3 0x985385baa8b7))).map Grid.toRows)
private def box27696_14_gram10_run0 : Option (Grid 12) := box27696_14_gram10_run0Rows.map Grid.ofRows
private theorem box27696_14_gram10_run0_eq : (box27696_14_gram8_right.bind (run row27696Orientation.signs 3 0x985385baa8b7)) = box27696_14_gram10_run0 := by decide +kernel

private theorem box27696_14_gram10_run : box27696_14_gram8_right.bind (run row27696Orientation.signs 3 0x985385baa8b7) = box27696_14_gram10_run0 :=
  box27696_14_gram10_run0_eq

private def box27696_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram10_run0 0 0 6 7 (68886758241961) false).map Grid.toRows)
private def box27696_14_gram10_left : Option (Grid 12) := box27696_14_gram10_leftRows.map Grid.ofRows
private theorem box27696_14_gram10_left_eq : splitChild? row27696Orientation.signs box27696_14_gram10_run0 0 0 6 7 (68886758241961) false = box27696_14_gram10_left := by decide +kernel

private def box27696_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram10_run0 0 0 6 7 (68886758241961) true).map Grid.toRows)
private def box27696_14_gram10_right : Option (Grid 12) := box27696_14_gram10_rightRows.map Grid.ofRows
private theorem box27696_14_gram10_right_eq : splitChild? row27696Orientation.signs box27696_14_gram10_run0 0 0 6 7 (68886758241961) true = box27696_14_gram10_right := by decide +kernel

private def box27696_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram10_left.bind (run row27696Orientation.signs 32 0x53878596759673965396957663759765957375639853975375ba85a973b863975397b596b39695769875637595739853975375ba85a973b8b587b596b39695765376637585639853975375ba85a973b8b587a9b6b396b576957653766375a67385639853975385ba75ba73b895b6b396b5769875637575ba73b8b3a8b3a7a687a386b576a395a36575baa6b786b7a397a68797b695b6b576))).map Grid.toRows)
private def box27696_14_gram11_run0 : Option (Grid 12) := box27696_14_gram11_run0Rows.map Grid.ofRows
private theorem box27696_14_gram11_run0_eq : (box27696_14_gram10_left.bind (run row27696Orientation.signs 32 0x53878596759673965396957663759765957375639853975375ba85a973b863975397b596b39695769875637595739853975375ba85a973b8b587b596b39695765376637585639853975375ba85a973b8b587a9b6b396b576957653766375a67385639853975385ba75ba73b895b6b396b5769875637575ba73b8b3a8b3a7a687a386b576a395a36575baa6b786b7a397a68797b695b6b576)) = box27696_14_gram11_run0 := by decide +kernel

private def box27696_14_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram11_run0.bind (run row27696Orientation.signs 32 0x53878596759673965396957663759765957375639853975375ba85a973b863975397b596b39695769875637595739853975375ba85a973b8b587b596b39695765376637585639853975375ba85a973b8b587a9b6b396b576))).map Grid.toRows)
private def box27696_14_gram11_run32 : Option (Grid 12) := box27696_14_gram11_run32Rows.map Grid.ofRows
private theorem box27696_14_gram11_run32_eq : (box27696_14_gram11_run0.bind (run row27696Orientation.signs 32 0x53878596759673965396957663759765957375639853975375ba85a973b863975397b596b39695769875637595739853975375ba85a973b8b587b596b39695765376637585639853975375ba85a973b8b587a9b6b396b576)) = box27696_14_gram11_run32 := by decide +kernel

private def box27696_14_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram11_run32.bind (run row27696Orientation.signs 12 0x538785967596739653969576637597659573756398539753))).map Grid.toRows)
private def box27696_14_gram11_run64 : Option (Grid 12) := box27696_14_gram11_run64Rows.map Grid.ofRows
private theorem box27696_14_gram11_run64_eq : (box27696_14_gram11_run32.bind (run row27696Orientation.signs 12 0x538785967596739653969576637597659573756398539753)) = box27696_14_gram11_run64 := by decide +kernel

private theorem box27696_14_gram11_run : box27696_14_gram10_left.bind (run row27696Orientation.signs 76 0x53878596759673965396957663759765957375639853975375ba85a973b863975397b596b39695769875637595739853975375ba85a973b8b587b596b39695765376637585639853975375ba85a973b8b587a9b6b396b576957653766375a67385639853975385ba75ba73b895b6b396b5769875637575ba73b8b3a8b3a7a687a386b576a395a36575baa6b786b7a397a68797b695b6b576) = box27696_14_gram11_run64 :=
  run_from_eq row27696Orientation.signs 32 44 0x53878596759673965396957663759765957375639853975375ba85a973b863975397b596b39695769875637595739853975375ba85a973b8b587b596b39695765376637585639853975375ba85a973b8b587a9b6b396b576957653766375a67385639853975385ba75ba73b895b6b396b5769875637575ba73b8b3a8b3a7a687a386b576a395a36575baa6b786b7a397a68797b695b6b576 box27696_14_gram11_run0_eq (run_from_eq row27696Orientation.signs 32 12 0x53878596759673965396957663759765957375639853975375ba85a973b863975397b596b39695769875637595739853975375ba85a973b8b587b596b39695765376637585639853975375ba85a973b8b587a9b6b396b576 box27696_14_gram11_run32_eq (box27696_14_gram11_run64_eq))

def box27696_14_gram11 : Tree 12 := .close 76 0x53878596759673965396957663759765957375639853975375ba85a973b863975397b596b39695769875637595739853975375ba85a973b8b587b596b39695765376637585639853975375ba85a973b8b587a9b6b396b576957653766375a67385639853975385ba75ba73b895b6b396b5769875637575ba73b8b3a8b3a7a687a386b576a395a36575baa6b786b7a397a68797b695b6b576
private theorem box27696_14_gram11_checked : box27696_14_gram11.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box27696_14_gram11_run (by decide +kernel)

private def box27696_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram10_right.bind (run row27696Orientation.signs 23 0x73b8b3a773b8b3a773b8b3a773b8b3a7a386a395a9b2a287827682b782a9b296927675baa397a68797b695b6b576))).map Grid.toRows)
private def box27696_14_gram12_run0 : Option (Grid 12) := box27696_14_gram12_run0Rows.map Grid.ofRows
private theorem box27696_14_gram12_run0_eq : (box27696_14_gram10_right.bind (run row27696Orientation.signs 23 0x73b8b3a773b8b3a773b8b3a773b8b3a7a386a395a9b2a287827682b782a9b296927675baa397a68797b695b6b576)) = box27696_14_gram12_run0 := by decide +kernel

private theorem box27696_14_gram12_run : box27696_14_gram10_right.bind (run row27696Orientation.signs 23 0x73b8b3a773b8b3a773b8b3a773b8b3a7a386a395a9b2a287827682b782a9b296927675baa397a68797b695b6b576) = box27696_14_gram12_run0 :=
  box27696_14_gram12_run0_eq

private def box27696_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram12_run0 0 0 7 11 (-115000321790340) false).map Grid.toRows)
private def box27696_14_gram12_left : Option (Grid 12) := box27696_14_gram12_leftRows.map Grid.ofRows
private theorem box27696_14_gram12_left_eq : splitChild? row27696Orientation.signs box27696_14_gram12_run0 0 0 7 11 (-115000321790340) false = box27696_14_gram12_left := by decide +kernel

private def box27696_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram12_run0 0 0 7 11 (-115000321790340) true).map Grid.toRows)
private def box27696_14_gram12_right : Option (Grid 12) := box27696_14_gram12_rightRows.map Grid.ofRows
private theorem box27696_14_gram12_right_eq : splitChild? row27696Orientation.signs box27696_14_gram12_run0 0 0 7 11 (-115000321790340) true = box27696_14_gram12_right := by decide +kernel

private def box27696_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram12_left.bind (run row27696Orientation.signs 10 0xa6838673a65363b9a3b873b8b3a8a8b7b39797b6))).map Grid.toRows)
private def box27696_14_gram13_run0 : Option (Grid 12) := box27696_14_gram13_run0Rows.map Grid.ofRows
private theorem box27696_14_gram13_run0_eq : (box27696_14_gram12_left.bind (run row27696Orientation.signs 10 0xa6838673a65363b9a3b873b8b3a8a8b7b39797b6)) = box27696_14_gram13_run0 := by decide +kernel

private theorem box27696_14_gram13_run : box27696_14_gram12_left.bind (run row27696Orientation.signs 10 0xa6838673a65363b9a3b873b8b3a8a8b7b39797b6) = box27696_14_gram13_run0 :=
  box27696_14_gram13_run0_eq

def box27696_14_gram13 : Tree 12 := .close 10 0xa6838673a65363b9a3b873b8b3a8a8b7b39797b6
private theorem box27696_14_gram13_checked : box27696_14_gram13.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box27696_14_gram13_run (by decide +kernel)

private def box27696_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram12_right.bind (run row27696Orientation.signs 32 0x765375ba63a953a973b8b398a9b698a6b596b396a3869576a395637586a3a673957398539753a65375ba85a963a953a973b8a9b698a6b596b396a3869576b376a3956375a673957398539753a653a9b275ba63b985a973b8b3a8b3975397a287a9b6b596b296a386957692768276a39598756375a6739573975363b973b8b3a8a8b7a6b786b7b3975397))).map Grid.toRows)
private def box27696_14_gram14_run0 : Option (Grid 12) := box27696_14_gram14_run0Rows.map Grid.ofRows
private theorem box27696_14_gram14_run0_eq : (box27696_14_gram12_right.bind (run row27696Orientation.signs 32 0x765375ba63a953a973b8b398a9b698a6b596b396a3869576a395637586a3a673957398539753a65375ba85a963a953a973b8a9b698a6b596b396a3869576b376a3956375a673957398539753a653a9b275ba63b985a973b8b3a8b3975397a287a9b6b596b296a386957692768276a39598756375a6739573975363b973b8b3a8a8b7a6b786b7b3975397)) = box27696_14_gram14_run0 := by decide +kernel

private def box27696_14_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram14_run0.bind (run row27696Orientation.signs 32 0x765375ba63a953a973b8b398a9b698a6b596b396a3869576a395637586a3a673957398539753a65375ba85a963a953a973b8a9b698a6b596b396a3869576b376a3956375a67395739853))).map Grid.toRows)
private def box27696_14_gram14_run32 : Option (Grid 12) := box27696_14_gram14_run32Rows.map Grid.ofRows
private theorem box27696_14_gram14_run32_eq : (box27696_14_gram14_run0.bind (run row27696Orientation.signs 32 0x765375ba63a953a973b8b398a9b698a6b596b396a3869576a395637586a3a673957398539753a65375ba85a963a953a973b8a9b698a6b596b396a3869576b376a3956375a67395739853)) = box27696_14_gram14_run32 := by decide +kernel

private def box27696_14_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram14_run32.bind (run row27696Orientation.signs 5 0x765375ba63a953a973b8))).map Grid.toRows)
private def box27696_14_gram14_run64 : Option (Grid 12) := box27696_14_gram14_run64Rows.map Grid.ofRows
private theorem box27696_14_gram14_run64_eq : (box27696_14_gram14_run32.bind (run row27696Orientation.signs 5 0x765375ba63a953a973b8)) = box27696_14_gram14_run64 := by decide +kernel

private theorem box27696_14_gram14_run : box27696_14_gram12_right.bind (run row27696Orientation.signs 69 0x765375ba63a953a973b8b398a9b698a6b596b396a3869576a395637586a3a673957398539753a65375ba85a963a953a973b8a9b698a6b596b396a3869576b376a3956375a673957398539753a653a9b275ba63b985a973b8b3a8b3975397a287a9b6b596b296a386957692768276a39598756375a6739573975363b973b8b3a8a8b7a6b786b7b3975397) = box27696_14_gram14_run64 :=
  run_from_eq row27696Orientation.signs 32 37 0x765375ba63a953a973b8b398a9b698a6b596b396a3869576a395637586a3a673957398539753a65375ba85a963a953a973b8a9b698a6b596b396a3869576b376a3956375a673957398539753a653a9b275ba63b985a973b8b3a8b3975397a287a9b6b596b296a386957692768276a39598756375a6739573975363b973b8b3a8a8b7a6b786b7b3975397 box27696_14_gram14_run0_eq (run_from_eq row27696Orientation.signs 32 5 0x765375ba63a953a973b8b398a9b698a6b596b396a3869576a395637586a3a673957398539753a65375ba85a963a953a973b8a9b698a6b596b396a3869576b376a3956375a67395739853 box27696_14_gram14_run32_eq (box27696_14_gram14_run64_eq))

def box27696_14_gram14 : Tree 12 := .close 69 0x765375ba63a953a973b8b398a9b698a6b596b396a3869576a395637586a3a673957398539753a65375ba85a963a953a973b8a9b698a6b596b396a3869576b376a3956375a673957398539753a653a9b275ba63b985a973b8b3a8b3975397a287a9b6b596b296a386957692768276a39598756375a6739573975363b973b8b3a8a8b7a6b786b7b3975397
private theorem box27696_14_gram14_checked : box27696_14_gram14.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram12_right = true :=
  Tree.checkToFrom_close_eq box27696_14_gram14_run (by decide +kernel)

def box27696_14_gram12 : Tree 12 := .split 23 0x73b8b3a773b8b3a773b8b3a773b8b3a7a386a395a9b2a287827682b782a9b296927675baa397a68797b695b6b576 7 11 (-115000321790340) box27696_14_gram13 box27696_14_gram14
private theorem box27696_14_gram12_checked : box27696_14_gram12.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box27696_14_gram12_run box27696_14_gram12_left_eq box27696_14_gram12_right_eq box27696_14_gram13_checked box27696_14_gram14_checked

def box27696_14_gram10 : Tree 12 := .split 3 0x985385baa8b7 6 7 (68886758241961) box27696_14_gram11 box27696_14_gram12
private theorem box27696_14_gram10_checked : box27696_14_gram10.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box27696_14_gram10_run box27696_14_gram10_left_eq box27696_14_gram10_right_eq box27696_14_gram11_checked box27696_14_gram12_checked

def box27696_14_gram8 : Tree 12 := .split 2 0x75bab576 7 11 (-121654060327662) box27696_14_gram9 box27696_14_gram10
private theorem box27696_14_gram8_checked : box27696_14_gram8.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box27696_14_gram8_run box27696_14_gram8_left_eq box27696_14_gram8_right_eq box27696_14_gram9_checked box27696_14_gram10_checked

def box27696_14_gram4 : Tree 12 := .split 10 0x75bab58775bab58785ba75bab58785ba75baa8b7 6 7 (55883296145841) box27696_14_gram5 box27696_14_gram8
private theorem box27696_14_gram4_checked : box27696_14_gram4.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box27696_14_gram4_run box27696_14_gram4_left_eq box27696_14_gram4_right_eq box27696_14_gram5_checked box27696_14_gram8_checked

def box27696_14_gram2 : Tree 12 := .split 1 0xb576 7 11 (-134961537402305) box27696_14_gram3 box27696_14_gram4
private theorem box27696_14_gram2_checked : box27696_14_gram2.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box27696_14_gram2_run box27696_14_gram2_left_eq box27696_14_gram2_right_eq box27696_14_gram3_checked box27696_14_gram4_checked

private def box27696_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram1_right.bind (run row27696Orientation.signs 32 0x20b9b0a79276a09570549573907350739753a9b2b072706276b1543160314031547075ba63b973b8b3a75397a28797b6b796b176a3957395439571b4b184618470549753a9b2706276b1b26182614351b3415431603140312130321075ba63b932b973b854b784a7b3a75397a28797b6b796b496a3869276b1764395a47571b42194b184618476b1648154818461b261826150614351b341603175ba73b8a8b7a6b754b797b691b6b796b496438671869276b176a39585b471b421b4b384b1846184816476b184614361864175ba64b742b7a397b09797b695b6b796b4967186b576b17676b461846472))).map Grid.toRows)
private def box27696_14_gram15_run0 : Option (Grid 12) := box27696_14_gram15_run0Rows.map Grid.ofRows
private theorem box27696_14_gram15_run0_eq : (box27696_14_gram1_right.bind (run row27696Orientation.signs 32 0x20b9b0a79276a09570549573907350739753a9b2b072706276b1543160314031547075ba63b973b8b3a75397a28797b6b796b176a3957395439571b4b184618470549753a9b2706276b1b26182614351b3415431603140312130321075ba63b932b973b854b784a7b3a75397a28797b6b796b496a3869276b1764395a47571b42194b184618476b1648154818461b261826150614351b341603175ba73b8a8b7a6b754b797b691b6b796b496438671869276b176a39585b471b421b4b384b1846184816476b184614361864175ba64b742b7a397b09797b695b6b796b4967186b576b17676b461846472)) = box27696_14_gram15_run0 := by decide +kernel

private def box27696_14_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram15_run0.bind (run row27696Orientation.signs 32 0x20b9b0a79276a09570549573907350739753a9b2b072706276b1543160314031547075ba63b973b8b3a75397a28797b6b796b176a3957395439571b4b184618470549753a9b2706276b1b26182614351b3415431603140312130321075ba63b932b973b854b784a7b3a75397a28797b6b796b496a3869276b1764395a47571b42194b184618476b1648154818461b261826150614351b341603175ba73b8a8b7a6b754b797b691b6b796))).map Grid.toRows)
private def box27696_14_gram15_run32 : Option (Grid 12) := box27696_14_gram15_run32Rows.map Grid.ofRows
private theorem box27696_14_gram15_run32_eq : (box27696_14_gram15_run0.bind (run row27696Orientation.signs 32 0x20b9b0a79276a09570549573907350739753a9b2b072706276b1543160314031547075ba63b973b8b3a75397a28797b6b796b176a3957395439571b4b184618470549753a9b2706276b1b26182614351b3415431603140312130321075ba63b932b973b854b784a7b3a75397a28797b6b796b496a3869276b1764395a47571b42194b184618476b1648154818461b261826150614351b341603175ba73b8a8b7a6b754b797b691b6b796)) = box27696_14_gram15_run32 := by decide +kernel

private def box27696_14_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram15_run32.bind (run row27696Orientation.signs 32 0x20b9b0a79276a09570549573907350739753a9b2b072706276b1543160314031547075ba63b973b8b3a75397a28797b6b796b176a3957395439571b4b184618470549753a9b2706276b1b26182614351b3415431603140312130321075ba63b932b973b854b784a7b3a7))).map Grid.toRows)
private def box27696_14_gram15_run64 : Option (Grid 12) := box27696_14_gram15_run64Rows.map Grid.ofRows
private theorem box27696_14_gram15_run64_eq : (box27696_14_gram15_run32.bind (run row27696Orientation.signs 32 0x20b9b0a79276a09570549573907350739753a9b2b072706276b1543160314031547075ba63b973b8b3a75397a28797b6b796b176a3957395439571b4b184618470549753a9b2706276b1b26182614351b3415431603140312130321075ba63b932b973b854b784a7b3a7)) = box27696_14_gram15_run64 := by decide +kernel

private def box27696_14_gram15_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram15_run64.bind (run row27696Orientation.signs 21 0x20b9b0a79276a09570549573907350739753a9b2b072706276b1543160314031547075ba63b973b8b3a7))).map Grid.toRows)
private def box27696_14_gram15_run96 : Option (Grid 12) := box27696_14_gram15_run96Rows.map Grid.ofRows
private theorem box27696_14_gram15_run96_eq : (box27696_14_gram15_run64.bind (run row27696Orientation.signs 21 0x20b9b0a79276a09570549573907350739753a9b2b072706276b1543160314031547075ba63b973b8b3a7)) = box27696_14_gram15_run96 := by decide +kernel

private theorem box27696_14_gram15_run : box27696_14_gram1_right.bind (run row27696Orientation.signs 117 0x20b9b0a79276a09570549573907350739753a9b2b072706276b1543160314031547075ba63b973b8b3a75397a28797b6b796b176a3957395439571b4b184618470549753a9b2706276b1b26182614351b3415431603140312130321075ba63b932b973b854b784a7b3a75397a28797b6b796b496a3869276b1764395a47571b42194b184618476b1648154818461b261826150614351b341603175ba73b8a8b7a6b754b797b691b6b796b496438671869276b176a39585b471b421b4b384b1846184816476b184614361864175ba64b742b7a397b09797b695b6b796b4967186b576b17676b461846472) = box27696_14_gram15_run96 :=
  run_from_eq row27696Orientation.signs 32 85 0x20b9b0a79276a09570549573907350739753a9b2b072706276b1543160314031547075ba63b973b8b3a75397a28797b6b796b176a3957395439571b4b184618470549753a9b2706276b1b26182614351b3415431603140312130321075ba63b932b973b854b784a7b3a75397a28797b6b796b496a3869276b1764395a47571b42194b184618476b1648154818461b261826150614351b341603175ba73b8a8b7a6b754b797b691b6b796b496438671869276b176a39585b471b421b4b384b1846184816476b184614361864175ba64b742b7a397b09797b695b6b796b4967186b576b17676b461846472 box27696_14_gram15_run0_eq (run_from_eq row27696Orientation.signs 32 53 0x20b9b0a79276a09570549573907350739753a9b2b072706276b1543160314031547075ba63b973b8b3a75397a28797b6b796b176a3957395439571b4b184618470549753a9b2706276b1b26182614351b3415431603140312130321075ba63b932b973b854b784a7b3a75397a28797b6b796b496a3869276b1764395a47571b42194b184618476b1648154818461b261826150614351b341603175ba73b8a8b7a6b754b797b691b6b796 box27696_14_gram15_run32_eq (run_from_eq row27696Orientation.signs 32 21 0x20b9b0a79276a09570549573907350739753a9b2b072706276b1543160314031547075ba63b973b8b3a75397a28797b6b796b176a3957395439571b4b184618470549753a9b2706276b1b26182614351b3415431603140312130321075ba63b932b973b854b784a7b3a7 box27696_14_gram15_run64_eq (box27696_14_gram15_run96_eq)))

def box27696_14_gram15 : Tree 12 := .close 117 0x20b9b0a79276a09570549573907350739753a9b2b072706276b1543160314031547075ba63b973b8b3a75397a28797b6b796b176a3957395439571b4b184618470549753a9b2706276b1b26182614351b3415431603140312130321075ba63b932b973b854b784a7b3a75397a28797b6b796b496a3869276b1764395a47571b42194b184618476b1648154818461b261826150614351b341603175ba73b8a8b7a6b754b797b691b6b796b496438671869276b176a39585b471b421b4b384b1846184816476b184614361864175ba64b742b7a397b09797b695b6b796b4967186b576b17676b461846472
private theorem box27696_14_gram15_checked : box27696_14_gram15.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box27696_14_gram15_run (by decide +kernel)

def box27696_14_gram1 : Tree 12 := .split 5 0x73b842b7b397b79676b4 6 7 (81890220338081) box27696_14_gram2 box27696_14_gram15
theorem box27696_14_gram1_checked : box27696_14_gram1.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box27696_14_gram1_run box27696_14_gram1_left_eq box27696_14_gram1_right_eq box27696_14_gram2_checked box27696_14_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
