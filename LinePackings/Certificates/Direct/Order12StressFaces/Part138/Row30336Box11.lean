module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30336 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30336_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30336Pattern row30336Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box30336_11_start : Option (Grid 12) := box30336_11_startRows.map Grid.ofRows
private theorem box30336_11_start_eq : (some (angleStart row30336Pattern row30336Cuts (207851678114774, 208221114021707))) = box30336_11_start := by decide +kernel

private def box30336_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_11_start.bind (run row30336Orientation.signs 4 0x91b481b482a37263))).map Grid.toRows)
private def box30336_11_gram0_run0 : Option (Grid 12) := box30336_11_gram0_run0Rows.map Grid.ofRows
private theorem box30336_11_gram0_run0_eq : (box30336_11_start.bind (run row30336Orientation.signs 4 0x91b481b482a37263)) = box30336_11_gram0_run0 := by decide +kernel

private theorem box30336_11_gram0_run : box30336_11_start.bind (run row30336Orientation.signs 4 0x91b481b482a37263) = box30336_11_gram0_run0 :=
  box30336_11_gram0_run0_eq

private def box30336_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_11_gram0_run0 0 0 4 7 (-115052523533645) false).map Grid.toRows)
private def box30336_11_gram0_left : Option (Grid 12) := box30336_11_gram0_leftRows.map Grid.ofRows
private theorem box30336_11_gram0_left_eq : splitChild? row30336Orientation.signs box30336_11_gram0_run0 0 0 4 7 (-115052523533645) false = box30336_11_gram0_left := by decide +kernel

private def box30336_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_11_gram0_run0 0 0 4 7 (-115052523533645) true).map Grid.toRows)
private def box30336_11_gram0_right : Option (Grid 12) := box30336_11_gram0_rightRows.map Grid.ofRows
private theorem box30336_11_gram0_right_eq : splitChild? row30336Orientation.signs box30336_11_gram0_run0 0 0 4 7 (-115052523533645) true = box30336_11_gram0_right := by decide +kernel

private def box30336_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_11_gram0_left.bind (run row30336Orientation.signs 2 0x71b487a4))).map Grid.toRows)
private def box30336_11_gram1_run0 : Option (Grid 12) := box30336_11_gram1_run0Rows.map Grid.ofRows
private theorem box30336_11_gram1_run0_eq : (box30336_11_gram0_left.bind (run row30336Orientation.signs 2 0x71b487a4)) = box30336_11_gram1_run0 := by decide +kernel

private theorem box30336_11_gram1_run : box30336_11_gram0_left.bind (run row30336Orientation.signs 2 0x71b487a4) = box30336_11_gram1_run0 :=
  box30336_11_gram1_run0_eq

private def box30336_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_11_gram1_run0 0 0 7 8 (82264878535736) false).map Grid.toRows)
private def box30336_11_gram1_left : Option (Grid 12) := box30336_11_gram1_leftRows.map Grid.ofRows
private theorem box30336_11_gram1_left_eq : splitChild? row30336Orientation.signs box30336_11_gram1_run0 0 0 7 8 (82264878535736) false = box30336_11_gram1_left := by decide +kernel

private def box30336_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_11_gram1_run0 0 0 7 8 (82264878535736) true).map Grid.toRows)
private def box30336_11_gram1_right : Option (Grid 12) := box30336_11_gram1_rightRows.map Grid.ofRows
private theorem box30336_11_gram1_right_eq : splitChild? row30336Orientation.signs box30336_11_gram1_run0 0 0 7 8 (82264878535736) true = box30336_11_gram1_right := by decide +kernel

private def box30336_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_11_gram1_left.bind (run row30336Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box30336_11_gram2_run0 : Option (Grid 12) := box30336_11_gram2_run0Rows.map Grid.ofRows
private theorem box30336_11_gram2_run0_eq : (box30336_11_gram1_left.bind (run row30336Orientation.signs 1 0xa1b4)) = box30336_11_gram2_run0 := by decide +kernel

private theorem box30336_11_gram2_run : box30336_11_gram1_left.bind (run row30336Orientation.signs 1 0xa1b4) = box30336_11_gram2_run0 :=
  box30336_11_gram2_run0_eq

private def box30336_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_11_gram2_run0 0 0 4 7 (-159830800097918) false).map Grid.toRows)
private def box30336_11_gram2_left : Option (Grid 12) := box30336_11_gram2_leftRows.map Grid.ofRows
private theorem box30336_11_gram2_left_eq : splitChild? row30336Orientation.signs box30336_11_gram2_run0 0 0 4 7 (-159830800097918) false = box30336_11_gram2_left := by decide +kernel

private def box30336_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_11_gram2_run0 0 0 4 7 (-159830800097918) true).map Grid.toRows)
private def box30336_11_gram2_right : Option (Grid 12) := box30336_11_gram2_rightRows.map Grid.ofRows
private theorem box30336_11_gram2_right_eq : splitChild? row30336Orientation.signs box30336_11_gram2_run0 0 0 4 7 (-159830800097918) true = box30336_11_gram2_right := by decide +kernel

private def box30336_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_11_gram2_left.bind (run row30336Orientation.signs 1 0xb374))).map Grid.toRows)
private def box30336_11_gram3_run0 : Option (Grid 12) := box30336_11_gram3_run0Rows.map Grid.ofRows
private theorem box30336_11_gram3_run0_eq : (box30336_11_gram2_left.bind (run row30336Orientation.signs 1 0xb374)) = box30336_11_gram3_run0 := by decide +kernel

private theorem box30336_11_gram3_run : box30336_11_gram2_left.bind (run row30336Orientation.signs 1 0xb374) = box30336_11_gram3_run0 :=
  box30336_11_gram3_run0_eq

def box30336_11_gram3 : Tree 12 := .close 1 0xb374
private theorem box30336_11_gram3_checked : box30336_11_gram3.checkToFrom row30336Orientation.signs (fun _ => false) box30336_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box30336_11_gram3_run (by decide +kernel)

private def box30336_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_11_gram2_right.bind (run row30336Orientation.signs 25 0x75a474b175a1547154a7a19775b471b475a491a471a4a974b17474b1b471547154a775b471a4b17474b171a4a19771a4a974))).map Grid.toRows)
private def box30336_11_gram4_run0 : Option (Grid 12) := box30336_11_gram4_run0Rows.map Grid.ofRows
private theorem box30336_11_gram4_run0_eq : (box30336_11_gram2_right.bind (run row30336Orientation.signs 25 0x75a474b175a1547154a7a19775b471b475a491a471a4a974b17474b1b471547154a775b471a4b17474b171a4a19771a4a974)) = box30336_11_gram4_run0 := by decide +kernel

private theorem box30336_11_gram4_run : box30336_11_gram2_right.bind (run row30336Orientation.signs 25 0x75a474b175a1547154a7a19775b471b475a491a471a4a974b17474b1b471547154a775b471a4b17474b171a4a19771a4a974) = box30336_11_gram4_run0 :=
  box30336_11_gram4_run0_eq

def box30336_11_gram4 : Tree 12 := .close 25 0x75a474b175a1547154a7a19775b471b475a491a471a4a974b17474b1b471547154a775b471a4b17474b171a4a19771a4a974
private theorem box30336_11_gram4_checked : box30336_11_gram4.checkToFrom row30336Orientation.signs (fun _ => false) box30336_11_gram2_right = true :=
  Tree.checkToFrom_close_eq box30336_11_gram4_run (by decide +kernel)

def box30336_11_gram2 : Tree 12 := .split 1 0xa1b4 4 7 (-159830800097918) box30336_11_gram3 box30336_11_gram4
private theorem box30336_11_gram2_checked : box30336_11_gram2.checkToFrom row30336Orientation.signs (fun _ => false) box30336_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box30336_11_gram2_run box30336_11_gram2_left_eq box30336_11_gram2_right_eq box30336_11_gram3_checked box30336_11_gram4_checked

private def box30336_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_11_gram1_right.bind (run row30336Orientation.signs 32 0xa873a863876363a2a362a6327691321063b8a3b731b7b6a7a687b3872196b1a587b491b471b491a471a4ba94b694a6946184a974817474b1ba91b971b47192a882a691b481b491a471a4a694a9749874a17474b1b47171a474b1a19771a4a198749676948194a984986474a8a6876487))).map Grid.toRows)
private def box30336_11_gram5_run0 : Option (Grid 12) := box30336_11_gram5_run0Rows.map Grid.ofRows
private theorem box30336_11_gram5_run0_eq : (box30336_11_gram1_right.bind (run row30336Orientation.signs 32 0xa873a863876363a2a362a6327691321063b8a3b731b7b6a7a687b3872196b1a587b491b471b491a471a4ba94b694a6946184a974817474b1ba91b971b47192a882a691b481b491a471a4a694a9749874a17474b1b47171a474b1a19771a4a198749676948194a984986474a8a6876487)) = box30336_11_gram5_run0 := by decide +kernel

private def box30336_11_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_11_gram5_run0.bind (run row30336Orientation.signs 24 0xa873a863876363a2a362a6327691321063b8a3b731b7b6a7a687b3872196b1a587b491b471b491a471a4ba94b694a694))).map Grid.toRows)
private def box30336_11_gram5_run32 : Option (Grid 12) := box30336_11_gram5_run32Rows.map Grid.ofRows
private theorem box30336_11_gram5_run32_eq : (box30336_11_gram5_run0.bind (run row30336Orientation.signs 24 0xa873a863876363a2a362a6327691321063b8a3b731b7b6a7a687b3872196b1a587b491b471b491a471a4ba94b694a694)) = box30336_11_gram5_run32 := by decide +kernel

private theorem box30336_11_gram5_run : box30336_11_gram1_right.bind (run row30336Orientation.signs 56 0xa873a863876363a2a362a6327691321063b8a3b731b7b6a7a687b3872196b1a587b491b471b491a471a4ba94b694a6946184a974817474b1ba91b971b47192a882a691b481b491a471a4a694a9749874a17474b1b47171a474b1a19771a4a198749676948194a984986474a8a6876487) = box30336_11_gram5_run32 :=
  run_from_eq row30336Orientation.signs 32 24 0xa873a863876363a2a362a6327691321063b8a3b731b7b6a7a687b3872196b1a587b491b471b491a471a4ba94b694a6946184a974817474b1ba91b971b47192a882a691b481b491a471a4a694a9749874a17474b1b47171a474b1a19771a4a198749676948194a984986474a8a6876487 box30336_11_gram5_run0_eq (box30336_11_gram5_run32_eq)

def box30336_11_gram5 : Tree 12 := .close 56 0xa873a863876363a2a362a6327691321063b8a3b731b7b6a7a687b3872196b1a587b491b471b491a471a4ba94b694a6946184a974817474b1ba91b971b47192a882a691b481b491a471a4a694a9749874a17474b1b47171a474b1a19771a4a198749676948194a984986474a8a6876487
private theorem box30336_11_gram5_checked : box30336_11_gram5.checkToFrom row30336Orientation.signs (fun _ => false) box30336_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box30336_11_gram5_run (by decide +kernel)

def box30336_11_gram1 : Tree 12 := .split 2 0x71b487a4 7 8 (82264878535736) box30336_11_gram2 box30336_11_gram5
private theorem box30336_11_gram1_checked : box30336_11_gram1.checkToFrom row30336Orientation.signs (fun _ => false) box30336_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box30336_11_gram1_run box30336_11_gram1_left_eq box30336_11_gram1_right_eq box30336_11_gram2_checked box30336_11_gram5_checked

private theorem box30336_11_gram6_run : box30336_11_gram0_right.bind (run row30336Orientation.signs 0 0x0) = box30336_11_gram0_right :=
  run_from_zero row30336Orientation.signs 0 box30336_11_gram0_right

private def box30336_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_11_gram0_right 0 0 7 8 (115052523533644) false).map Grid.toRows)
private def box30336_11_gram6_left : Option (Grid 12) := box30336_11_gram6_leftRows.map Grid.ofRows
private theorem box30336_11_gram6_left_eq : splitChild? row30336Orientation.signs box30336_11_gram0_right 0 0 7 8 (115052523533644) false = box30336_11_gram6_left := by decide +kernel

private def box30336_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_11_gram0_right 0 0 7 8 (115052523533644) true).map Grid.toRows)
private def box30336_11_gram6_right : Option (Grid 12) := box30336_11_gram6_rightRows.map Grid.ofRows
private theorem box30336_11_gram6_right_eq : splitChild? row30336Orientation.signs box30336_11_gram0_right 0 0 7 8 (115052523533644) true = box30336_11_gram6_right := by decide +kernel

private theorem box30336_11_gram7_run : box30336_11_gram6_left.bind (run row30336Orientation.signs 0 0x0) = box30336_11_gram6_left :=
  run_from_zero row30336Orientation.signs 0 box30336_11_gram6_left

private def box30336_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_11_gram6_left 0 0 4 7 (-70274246969372) false).map Grid.toRows)
private def box30336_11_gram7_left : Option (Grid 12) := box30336_11_gram7_leftRows.map Grid.ofRows
private theorem box30336_11_gram7_left_eq : splitChild? row30336Orientation.signs box30336_11_gram6_left 0 0 4 7 (-70274246969372) false = box30336_11_gram7_left := by decide +kernel

private def box30336_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_11_gram6_left 0 0 4 7 (-70274246969372) true).map Grid.toRows)
private def box30336_11_gram7_right : Option (Grid 12) := box30336_11_gram7_rightRows.map Grid.ofRows
private theorem box30336_11_gram7_right_eq : splitChild? row30336Orientation.signs box30336_11_gram6_left 0 0 4 7 (-70274246969372) true = box30336_11_gram7_right := by decide +kernel

private def box30336_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_11_gram7_left.bind (run row30336Orientation.signs 6 0xa19771a4a1b471b4ba94a974))).map Grid.toRows)
private def box30336_11_gram8_run0 : Option (Grid 12) := box30336_11_gram8_run0Rows.map Grid.ofRows
private theorem box30336_11_gram8_run0_eq : (box30336_11_gram7_left.bind (run row30336Orientation.signs 6 0xa19771a4a1b471b4ba94a974)) = box30336_11_gram8_run0 := by decide +kernel

private theorem box30336_11_gram8_run : box30336_11_gram7_left.bind (run row30336Orientation.signs 6 0xa19771a4a1b471b4ba94a974) = box30336_11_gram8_run0 :=
  box30336_11_gram8_run0_eq

private def box30336_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_11_gram8_run0 0 0 7 8 (70274246969371) false).map Grid.toRows)
private def box30336_11_gram8_left : Option (Grid 12) := box30336_11_gram8_leftRows.map Grid.ofRows
private theorem box30336_11_gram8_left_eq : splitChild? row30336Orientation.signs box30336_11_gram8_run0 0 0 7 8 (70274246969371) false = box30336_11_gram8_left := by decide +kernel

private def box30336_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_11_gram8_run0 0 0 7 8 (70274246969371) true).map Grid.toRows)
private def box30336_11_gram8_right : Option (Grid 12) := box30336_11_gram8_rightRows.map Grid.ofRows
private theorem box30336_11_gram8_right_eq : splitChild? row30336Orientation.signs box30336_11_gram8_run0 0 0 7 8 (70274246969371) true = box30336_11_gram8_right := by decide +kernel

private def box30336_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_11_gram8_left.bind (run row30336Orientation.signs 5 0xb38787b3b38787b3b387))).map Grid.toRows)
private def box30336_11_gram9_run0 : Option (Grid 12) := box30336_11_gram9_run0Rows.map Grid.ofRows
private theorem box30336_11_gram9_run0_eq : (box30336_11_gram8_left.bind (run row30336Orientation.signs 5 0xb38787b3b38787b3b387)) = box30336_11_gram9_run0 := by decide +kernel

private theorem box30336_11_gram9_run : box30336_11_gram8_left.bind (run row30336Orientation.signs 5 0xb38787b3b38787b3b387) = box30336_11_gram9_run0 :=
  box30336_11_gram9_run0_eq

def box30336_11_gram9 : Tree 12 := .close 5 0xb38787b3b38787b3b387
private theorem box30336_11_gram9_checked : box30336_11_gram9.checkToFrom row30336Orientation.signs (fun _ => false) box30336_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box30336_11_gram9_run (by decide +kernel)

private def box30336_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_11_gram8_right.bind (run row30336Orientation.signs 1 0x6487))).map Grid.toRows)
private def box30336_11_gram10_run0 : Option (Grid 12) := box30336_11_gram10_run0Rows.map Grid.ofRows
private theorem box30336_11_gram10_run0_eq : (box30336_11_gram8_right.bind (run row30336Orientation.signs 1 0x6487)) = box30336_11_gram10_run0 := by decide +kernel

private theorem box30336_11_gram10_run : box30336_11_gram8_right.bind (run row30336Orientation.signs 1 0x6487) = box30336_11_gram10_run0 :=
  box30336_11_gram10_run0_eq

private def box30336_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_11_gram10_run0 0 0 4 7 (-92663385251509) false).map Grid.toRows)
private def box30336_11_gram10_left : Option (Grid 12) := box30336_11_gram10_leftRows.map Grid.ofRows
private theorem box30336_11_gram10_left_eq : splitChild? row30336Orientation.signs box30336_11_gram10_run0 0 0 4 7 (-92663385251509) false = box30336_11_gram10_left := by decide +kernel

private def box30336_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_11_gram10_run0 0 0 4 7 (-92663385251509) true).map Grid.toRows)
private def box30336_11_gram10_right : Option (Grid 12) := box30336_11_gram10_rightRows.map Grid.ofRows
private theorem box30336_11_gram10_right_eq : splitChild? row30336Orientation.signs box30336_11_gram10_run0 0 0 4 7 (-92663385251509) true = box30336_11_gram10_right := by decide +kernel

private def box30336_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_11_gram10_left.bind (run row30336Orientation.signs 11 0xba7471b4ba94b471b971a197648771b491a471a4a974))).map Grid.toRows)
private def box30336_11_gram11_run0 : Option (Grid 12) := box30336_11_gram11_run0Rows.map Grid.ofRows
private theorem box30336_11_gram11_run0_eq : (box30336_11_gram10_left.bind (run row30336Orientation.signs 11 0xba7471b4ba94b471b971a197648771b491a471a4a974)) = box30336_11_gram11_run0 := by decide +kernel

private theorem box30336_11_gram11_run : box30336_11_gram10_left.bind (run row30336Orientation.signs 11 0xba7471b4ba94b471b971a197648771b491a471a4a974) = box30336_11_gram11_run0 :=
  box30336_11_gram11_run0_eq

private def box30336_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_11_gram11_run0 0 0 7 8 (92663385251507) false).map Grid.toRows)
private def box30336_11_gram11_left : Option (Grid 12) := box30336_11_gram11_leftRows.map Grid.ofRows
private theorem box30336_11_gram11_left_eq : splitChild? row30336Orientation.signs box30336_11_gram11_run0 0 0 7 8 (92663385251507) false = box30336_11_gram11_left := by decide +kernel

private def box30336_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_11_gram11_run0 0 0 7 8 (92663385251507) true).map Grid.toRows)
private def box30336_11_gram11_right : Option (Grid 12) := box30336_11_gram11_rightRows.map Grid.ofRows
private theorem box30336_11_gram11_right_eq : splitChild? row30336Orientation.signs box30336_11_gram11_run0 0 0 7 8 (92663385251507) true = box30336_11_gram11_right := by decide +kernel

private def box30336_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_11_gram11_left.bind (run row30336Orientation.signs 4 0xa3b7ba87a687b387))).map Grid.toRows)
private def box30336_11_gram12_run0 : Option (Grid 12) := box30336_11_gram12_run0Rows.map Grid.ofRows
private theorem box30336_11_gram12_run0_eq : (box30336_11_gram11_left.bind (run row30336Orientation.signs 4 0xa3b7ba87a687b387)) = box30336_11_gram12_run0 := by decide +kernel

private theorem box30336_11_gram12_run : box30336_11_gram11_left.bind (run row30336Orientation.signs 4 0xa3b7ba87a687b387) = box30336_11_gram12_run0 :=
  box30336_11_gram12_run0_eq

private def box30336_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_11_gram12_run0 0 0 4 7 (-103857954392577) false).map Grid.toRows)
private def box30336_11_gram12_left : Option (Grid 12) := box30336_11_gram12_leftRows.map Grid.ofRows
private theorem box30336_11_gram12_left_eq : splitChild? row30336Orientation.signs box30336_11_gram12_run0 0 0 4 7 (-103857954392577) false = box30336_11_gram12_left := by decide +kernel

private def box30336_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_11_gram12_run0 0 0 4 7 (-103857954392577) true).map Grid.toRows)
private def box30336_11_gram12_right : Option (Grid 12) := box30336_11_gram12_rightRows.map Grid.ofRows
private theorem box30336_11_gram12_right_eq : splitChild? row30336Orientation.signs box30336_11_gram12_run0 0 0 4 7 (-103857954392577) true = box30336_11_gram12_right := by decide +kernel

private def box30336_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_11_gram12_left.bind (run row30336Orientation.signs 32 0x321031b732a62196a2b5ba94a6946184b1746172769172917281b4719271b2517251213072a821a8a3b781b731b7b9a7a1976487618782a632a6b1a575b491b471b491a471a4ba94a6946184ba74a9748174b471))).map Grid.toRows)
private def box30336_11_gram13_run0 : Option (Grid 12) := box30336_11_gram13_run0Rows.map Grid.ofRows
private theorem box30336_11_gram13_run0_eq : (box30336_11_gram12_left.bind (run row30336Orientation.signs 32 0x321031b732a62196a2b5ba94a6946184b1746172769172917281b4719271b2517251213072a821a8a3b781b731b7b9a7a1976487618782a632a6b1a575b491b471b491a471a4ba94a6946184ba74a9748174b471)) = box30336_11_gram13_run0 := by decide +kernel

private def box30336_11_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_11_gram13_run0.bind (run row30336Orientation.signs 10 0x321031b732a62196a2b5ba94a6946184b1746172))).map Grid.toRows)
private def box30336_11_gram13_run32 : Option (Grid 12) := box30336_11_gram13_run32Rows.map Grid.ofRows
private theorem box30336_11_gram13_run32_eq : (box30336_11_gram13_run0.bind (run row30336Orientation.signs 10 0x321031b732a62196a2b5ba94a6946184b1746172)) = box30336_11_gram13_run32 := by decide +kernel

private theorem box30336_11_gram13_run : box30336_11_gram12_left.bind (run row30336Orientation.signs 42 0x321031b732a62196a2b5ba94a6946184b1746172769172917281b4719271b2517251213072a821a8a3b781b731b7b9a7a1976487618782a632a6b1a575b491b471b491a471a4ba94a6946184ba74a9748174b471) = box30336_11_gram13_run32 :=
  run_from_eq row30336Orientation.signs 32 10 0x321031b732a62196a2b5ba94a6946184b1746172769172917281b4719271b2517251213072a821a8a3b781b731b7b9a7a1976487618782a632a6b1a575b491b471b491a471a4ba94a6946184ba74a9748174b471 box30336_11_gram13_run0_eq (box30336_11_gram13_run32_eq)

def box30336_11_gram13 : Tree 12 := .close 42 0x321031b732a62196a2b5ba94a6946184b1746172769172917281b4719271b2517251213072a821a8a3b781b731b7b9a7a1976487618782a632a6b1a575b491b471b491a471a4ba94a6946184ba74a9748174b471
private theorem box30336_11_gram13_checked : box30336_11_gram13.checkToFrom row30336Orientation.signs (fun _ => false) box30336_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box30336_11_gram13_run (by decide +kernel)

private def box30336_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_11_gram12_right.bind (run row30336Orientation.signs 32 0xa174b1a575b471b4ba947691b4715471b1a575b491b45471b9a76187429675b4ba946184ba748174b47192a881b7b9a798a7ba8782a691a471a4a694a974a8749874))).map Grid.toRows)
private def box30336_11_gram14_run0 : Option (Grid 12) := box30336_11_gram14_run0Rows.map Grid.ofRows
private theorem box30336_11_gram14_run0_eq : (box30336_11_gram12_right.bind (run row30336Orientation.signs 32 0xa174b1a575b471b4ba947691b4715471b1a575b491b45471b9a76187429675b4ba946184ba748174b47192a881b7b9a798a7ba8782a691a471a4a694a974a8749874)) = box30336_11_gram14_run0 := by decide +kernel

private def box30336_11_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_11_gram14_run0.bind (run row30336Orientation.signs 1 0xa174))).map Grid.toRows)
private def box30336_11_gram14_run32 : Option (Grid 12) := box30336_11_gram14_run32Rows.map Grid.ofRows
private theorem box30336_11_gram14_run32_eq : (box30336_11_gram14_run0.bind (run row30336Orientation.signs 1 0xa174)) = box30336_11_gram14_run32 := by decide +kernel

private theorem box30336_11_gram14_run : box30336_11_gram12_right.bind (run row30336Orientation.signs 33 0xa174b1a575b471b4ba947691b4715471b1a575b491b45471b9a76187429675b4ba946184ba748174b47192a881b7b9a798a7ba8782a691a471a4a694a974a8749874) = box30336_11_gram14_run32 :=
  run_from_eq row30336Orientation.signs 32 1 0xa174b1a575b471b4ba947691b4715471b1a575b491b45471b9a76187429675b4ba946184ba748174b47192a881b7b9a798a7ba8782a691a471a4a694a974a8749874 box30336_11_gram14_run0_eq (box30336_11_gram14_run32_eq)

private def box30336_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_11_gram14_run32 0 0 7 8 (81468816110439) false).map Grid.toRows)
private def box30336_11_gram14_left : Option (Grid 12) := box30336_11_gram14_leftRows.map Grid.ofRows
private theorem box30336_11_gram14_left_eq : splitChild? row30336Orientation.signs box30336_11_gram14_run32 0 0 7 8 (81468816110439) false = box30336_11_gram14_left := by decide +kernel

private def box30336_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_11_gram14_run32 0 0 7 8 (81468816110439) true).map Grid.toRows)
private def box30336_11_gram14_right : Option (Grid 12) := box30336_11_gram14_rightRows.map Grid.ofRows
private theorem box30336_11_gram14_right_eq : splitChild? row30336Orientation.signs box30336_11_gram14_run32 0 0 7 8 (81468816110439) true = box30336_11_gram14_right := by decide +kernel

private def box30336_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_11_gram14_left.bind (run row30336Orientation.signs 26 0x76427632729142717261725176212130321063a872a832a821a864986198a3b731b7ba87a6876187829675b4a894987481745471))).map Grid.toRows)
private def box30336_11_gram15_run0 : Option (Grid 12) := box30336_11_gram15_run0Rows.map Grid.ofRows
private theorem box30336_11_gram15_run0_eq : (box30336_11_gram14_left.bind (run row30336Orientation.signs 26 0x76427632729142717261725176212130321063a872a832a821a864986198a3b731b7ba87a6876187829675b4a894987481745471)) = box30336_11_gram15_run0 := by decide +kernel

private theorem box30336_11_gram15_run : box30336_11_gram14_left.bind (run row30336Orientation.signs 26 0x76427632729142717261725176212130321063a872a832a821a864986198a3b731b7ba87a6876187829675b4a894987481745471) = box30336_11_gram15_run0 :=
  box30336_11_gram15_run0_eq

def box30336_11_gram15 : Tree 12 := .close 26 0x76427632729142717261725176212130321063a872a832a821a864986198a3b731b7ba87a6876187829675b4a894987481745471
private theorem box30336_11_gram15_checked : box30336_11_gram15.checkToFrom row30336Orientation.signs (fun _ => false) box30336_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box30336_11_gram15_run (by decide +kernel)

private def box30336_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_11_gram14_right.bind (run row30336Orientation.signs 32 0x312032a831b782a621969286a2b5b1a5a894a6946184987482a381a2617276919271b25172512130321072a832a821a8a3b781b731b798a7ba87a6876487b387618782a675b46184a87481745471))).map Grid.toRows)
private def box30336_11_gram16_run0 : Option (Grid 12) := box30336_11_gram16_run0Rows.map Grid.ofRows
private theorem box30336_11_gram16_run0_eq : (box30336_11_gram14_right.bind (run row30336Orientation.signs 32 0x312032a831b782a621969286a2b5b1a5a894a6946184987482a381a2617276919271b25172512130321072a832a821a8a3b781b731b798a7ba87a6876487b387618782a675b46184a87481745471)) = box30336_11_gram16_run0 := by decide +kernel

private def box30336_11_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_11_gram16_run0.bind (run row30336Orientation.signs 7 0x312032a831b782a621969286a2b5))).map Grid.toRows)
private def box30336_11_gram16_run32 : Option (Grid 12) := box30336_11_gram16_run32Rows.map Grid.ofRows
private theorem box30336_11_gram16_run32_eq : (box30336_11_gram16_run0.bind (run row30336Orientation.signs 7 0x312032a831b782a621969286a2b5)) = box30336_11_gram16_run32 := by decide +kernel

private theorem box30336_11_gram16_run : box30336_11_gram14_right.bind (run row30336Orientation.signs 39 0x312032a831b782a621969286a2b5b1a5a894a6946184987482a381a2617276919271b25172512130321072a832a821a8a3b781b731b798a7ba87a6876487b387618782a675b46184a87481745471) = box30336_11_gram16_run32 :=
  run_from_eq row30336Orientation.signs 32 7 0x312032a831b782a621969286a2b5b1a5a894a6946184987482a381a2617276919271b25172512130321072a832a821a8a3b781b731b798a7ba87a6876487b387618782a675b46184a87481745471 box30336_11_gram16_run0_eq (box30336_11_gram16_run32_eq)

def box30336_11_gram16 : Tree 12 := .close 39 0x312032a831b782a621969286a2b5b1a5a894a6946184987482a381a2617276919271b25172512130321072a832a821a8a3b781b731b798a7ba87a6876487b387618782a675b46184a87481745471
private theorem box30336_11_gram16_checked : box30336_11_gram16.checkToFrom row30336Orientation.signs (fun _ => false) box30336_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box30336_11_gram16_run (by decide +kernel)

def box30336_11_gram14 : Tree 12 := .split 33 0xa174b1a575b471b4ba947691b4715471b1a575b491b45471b9a76187429675b4ba946184ba748174b47192a881b7b9a798a7ba8782a691a471a4a694a974a8749874 7 8 (81468816110439) box30336_11_gram15 box30336_11_gram16
private theorem box30336_11_gram14_checked : box30336_11_gram14.checkToFrom row30336Orientation.signs (fun _ => false) box30336_11_gram12_right = true :=
  Tree.checkToFrom_split_eq box30336_11_gram14_run box30336_11_gram14_left_eq box30336_11_gram14_right_eq box30336_11_gram15_checked box30336_11_gram16_checked

def box30336_11_gram12 : Tree 12 := .split 4 0xa3b7ba87a687b387 4 7 (-103857954392577) box30336_11_gram13 box30336_11_gram14
private theorem box30336_11_gram12_checked : box30336_11_gram12.checkToFrom row30336Orientation.signs (fun _ => false) box30336_11_gram11_left = true :=
  Tree.checkToFrom_split_eq box30336_11_gram12_run box30336_11_gram12_left_eq box30336_11_gram12_right_eq box30336_11_gram13_checked box30336_11_gram14_checked

private def box30336_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_11_gram11_right.bind (run row30336Orientation.signs 32 0x217621a57283a2632130321072a632a621767263a632321063b8a3b772862176b6917691b67172a831b782a6b1a5a694618481b7b9a7ba87a6876487b3878174))).map Grid.toRows)
private def box30336_11_gram17_run0 : Option (Grid 12) := box30336_11_gram17_run0Rows.map Grid.ofRows
private theorem box30336_11_gram17_run0_eq : (box30336_11_gram11_right.bind (run row30336Orientation.signs 32 0x217621a57283a2632130321072a632a621767263a632321063b8a3b772862176b6917691b67172a831b782a6b1a5a694618481b7b9a7ba87a6876487b3878174)) = box30336_11_gram17_run0 := by decide +kernel

private theorem box30336_11_gram17_run : box30336_11_gram11_right.bind (run row30336Orientation.signs 32 0x217621a57283a2632130321072a632a621767263a632321063b8a3b772862176b6917691b67172a831b782a6b1a5a694618481b7b9a7ba87a6876487b3878174) = box30336_11_gram17_run0 :=
  box30336_11_gram17_run0_eq

def box30336_11_gram17 : Tree 12 := .close 32 0x217621a57283a2632130321072a632a621767263a632321063b8a3b772862176b6917691b67172a831b782a6b1a5a694618481b7b9a7ba87a6876487b3878174
private theorem box30336_11_gram17_checked : box30336_11_gram17.checkToFrom row30336Orientation.signs (fun _ => false) box30336_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box30336_11_gram17_run (by decide +kernel)

def box30336_11_gram11 : Tree 12 := .split 11 0xba7471b4ba94b471b971a197648771b491a471a4a974 7 8 (92663385251507) box30336_11_gram12 box30336_11_gram17
private theorem box30336_11_gram11_checked : box30336_11_gram11.checkToFrom row30336Orientation.signs (fun _ => false) box30336_11_gram10_left = true :=
  Tree.checkToFrom_split_eq box30336_11_gram11_run box30336_11_gram11_left_eq box30336_11_gram11_right_eq box30336_11_gram12_checked box30336_11_gram17_checked

private def box30336_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_11_gram10_right.bind (run row30336Orientation.signs 2 0x71a4a974))).map Grid.toRows)
private def box30336_11_gram18_run0 : Option (Grid 12) := box30336_11_gram18_run0Rows.map Grid.ofRows
private theorem box30336_11_gram18_run0_eq : (box30336_11_gram10_right.bind (run row30336Orientation.signs 2 0x71a4a974)) = box30336_11_gram18_run0 := by decide +kernel

private theorem box30336_11_gram18_run : box30336_11_gram10_right.bind (run row30336Orientation.signs 2 0x71a4a974) = box30336_11_gram18_run0 :=
  box30336_11_gram18_run0_eq

private def box30336_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_11_gram18_run0 0 0 7 8 (92663385251507) false).map Grid.toRows)
private def box30336_11_gram18_left : Option (Grid 12) := box30336_11_gram18_leftRows.map Grid.ofRows
private theorem box30336_11_gram18_left_eq : splitChild? row30336Orientation.signs box30336_11_gram18_run0 0 0 7 8 (92663385251507) false = box30336_11_gram18_left := by decide +kernel

private def box30336_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_11_gram18_run0 0 0 7 8 (92663385251507) true).map Grid.toRows)
private def box30336_11_gram18_right : Option (Grid 12) := box30336_11_gram18_rightRows.map Grid.ofRows
private theorem box30336_11_gram18_right_eq : splitChild? row30336Orientation.signs box30336_11_gram18_run0 0 0 7 8 (92663385251507) true = box30336_11_gram18_right := by decide +kernel

private def box30336_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_11_gram18_left.bind (run row30336Orientation.signs 3 0xba94a687b387))).map Grid.toRows)
private def box30336_11_gram19_run0 : Option (Grid 12) := box30336_11_gram19_run0Rows.map Grid.ofRows
private theorem box30336_11_gram19_run0_eq : (box30336_11_gram18_left.bind (run row30336Orientation.signs 3 0xba94a687b387)) = box30336_11_gram19_run0 := by decide +kernel

private theorem box30336_11_gram19_run : box30336_11_gram18_left.bind (run row30336Orientation.signs 3 0xba94a687b387) = box30336_11_gram19_run0 :=
  box30336_11_gram19_run0_eq

private def box30336_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_11_gram19_run0 0 0 4 7 (-81468816110441) false).map Grid.toRows)
private def box30336_11_gram19_left : Option (Grid 12) := box30336_11_gram19_leftRows.map Grid.ofRows
private theorem box30336_11_gram19_left_eq : splitChild? row30336Orientation.signs box30336_11_gram19_run0 0 0 4 7 (-81468816110441) false = box30336_11_gram19_left := by decide +kernel

private def box30336_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_11_gram19_run0 0 0 4 7 (-81468816110441) true).map Grid.toRows)
private def box30336_11_gram19_right : Option (Grid 12) := box30336_11_gram19_rightRows.map Grid.ofRows
private theorem box30336_11_gram19_right_eq : splitChild? row30336Orientation.signs box30336_11_gram19_run0 0 0 4 7 (-81468816110441) true = box30336_11_gram19_right := by decide +kernel

private def box30336_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_11_gram19_left.bind (run row30336Orientation.signs 15 0x92a882a671b4a894a6949874a17498a7b487648771b491a471a4a974a874))).map Grid.toRows)
private def box30336_11_gram20_run0 : Option (Grid 12) := box30336_11_gram20_run0Rows.map Grid.ofRows
private theorem box30336_11_gram20_run0_eq : (box30336_11_gram19_left.bind (run row30336Orientation.signs 15 0x92a882a671b4a894a6949874a17498a7b487648771b491a471a4a974a874)) = box30336_11_gram20_run0 := by decide +kernel

private theorem box30336_11_gram20_run : box30336_11_gram19_left.bind (run row30336Orientation.signs 15 0x92a882a671b4a894a6949874a17498a7b487648771b491a471a4a974a874) = box30336_11_gram20_run0 :=
  box30336_11_gram20_run0_eq

private def box30336_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_11_gram20_run0 0 0 7 8 (81468816110439) false).map Grid.toRows)
private def box30336_11_gram20_left : Option (Grid 12) := box30336_11_gram20_leftRows.map Grid.ofRows
private theorem box30336_11_gram20_left_eq : splitChild? row30336Orientation.signs box30336_11_gram20_run0 0 0 7 8 (81468816110439) false = box30336_11_gram20_left := by decide +kernel

private def box30336_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_11_gram20_run0 0 0 7 8 (81468816110439) true).map Grid.toRows)
private def box30336_11_gram20_right : Option (Grid 12) := box30336_11_gram20_rightRows.map Grid.ofRows
private theorem box30336_11_gram20_right_eq : splitChild? row30336Orientation.signs box30336_11_gram20_run0 0 0 7 8 (81468816110439) true = box30336_11_gram20_right := by decide +kernel

private def box30336_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_11_gram20_left.bind (run row30336Orientation.signs 24 0x321021b932a831b7b28782969286b1a592a382a32130321072a832a821a8a3b731b7b9a7ba8793878296a89498748174))).map Grid.toRows)
private def box30336_11_gram21_run0 : Option (Grid 12) := box30336_11_gram21_run0Rows.map Grid.ofRows
private theorem box30336_11_gram21_run0_eq : (box30336_11_gram20_left.bind (run row30336Orientation.signs 24 0x321021b932a831b7b28782969286b1a592a382a32130321072a832a821a8a3b731b7b9a7ba8793878296a89498748174)) = box30336_11_gram21_run0 := by decide +kernel

private theorem box30336_11_gram21_run : box30336_11_gram20_left.bind (run row30336Orientation.signs 24 0x321021b932a831b7b28782969286b1a592a382a32130321072a832a821a8a3b731b7b9a7ba8793878296a89498748174) = box30336_11_gram21_run0 :=
  box30336_11_gram21_run0_eq

def box30336_11_gram21 : Tree 12 := .close 24 0x321021b932a831b7b28782969286b1a592a382a32130321072a832a821a8a3b731b7b9a7ba8793878296a89498748174
private theorem box30336_11_gram21_checked : box30336_11_gram21.checkToFrom row30336Orientation.signs (fun _ => false) box30336_11_gram20_left = true :=
  Tree.checkToFrom_close_eq box30336_11_gram21_run (by decide +kernel)

private def box30336_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_11_gram20_right.bind (run row30336Orientation.signs 32 0x71627691729121306120312032a860a8829692866184817482a380a360329271a05150212130321072a832a821a831b78296b1a571b492a8a3b7ba87b487b38782a6a87498748174))).map Grid.toRows)
private def box30336_11_gram22_run0 : Option (Grid 12) := box30336_11_gram22_run0Rows.map Grid.ofRows
private theorem box30336_11_gram22_run0_eq : (box30336_11_gram20_right.bind (run row30336Orientation.signs 32 0x71627691729121306120312032a860a8829692866184817482a380a360329271a05150212130321072a832a821a831b78296b1a571b492a8a3b7ba87b487b38782a6a87498748174)) = box30336_11_gram22_run0 := by decide +kernel

private def box30336_11_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_11_gram22_run0.bind (run row30336Orientation.signs 4 0x7162769172912130))).map Grid.toRows)
private def box30336_11_gram22_run32 : Option (Grid 12) := box30336_11_gram22_run32Rows.map Grid.ofRows
private theorem box30336_11_gram22_run32_eq : (box30336_11_gram22_run0.bind (run row30336Orientation.signs 4 0x7162769172912130)) = box30336_11_gram22_run32 := by decide +kernel

private theorem box30336_11_gram22_run : box30336_11_gram20_right.bind (run row30336Orientation.signs 36 0x71627691729121306120312032a860a8829692866184817482a380a360329271a05150212130321072a832a821a831b78296b1a571b492a8a3b7ba87b487b38782a6a87498748174) = box30336_11_gram22_run32 :=
  run_from_eq row30336Orientation.signs 32 4 0x71627691729121306120312032a860a8829692866184817482a380a360329271a05150212130321072a832a821a831b78296b1a571b492a8a3b7ba87b487b38782a6a87498748174 box30336_11_gram22_run0_eq (box30336_11_gram22_run32_eq)

def box30336_11_gram22 : Tree 12 := .close 36 0x71627691729121306120312032a860a8829692866184817482a380a360329271a05150212130321072a832a821a831b78296b1a571b492a8a3b7ba87b487b38782a6a87498748174
private theorem box30336_11_gram22_checked : box30336_11_gram22.checkToFrom row30336Orientation.signs (fun _ => false) box30336_11_gram20_right = true :=
  Tree.checkToFrom_close_eq box30336_11_gram22_run (by decide +kernel)

def box30336_11_gram20 : Tree 12 := .split 15 0x92a882a671b4a894a6949874a17498a7b487648771b491a471a4a974a874 7 8 (81468816110439) box30336_11_gram21 box30336_11_gram22
private theorem box30336_11_gram20_checked : box30336_11_gram20.checkToFrom row30336Orientation.signs (fun _ => false) box30336_11_gram19_left = true :=
  Tree.checkToFrom_split_eq box30336_11_gram20_run box30336_11_gram20_left_eq box30336_11_gram20_right_eq box30336_11_gram21_checked box30336_11_gram22_checked

private def box30336_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_11_gram19_right.bind (run row30336Orientation.signs 17 0x92a882a6a694a1746498b1a571b4a894987482a3a3b798a7ba87b48771a4a974a874))).map Grid.toRows)
private def box30336_11_gram23_run0 : Option (Grid 12) := box30336_11_gram23_run0Rows.map Grid.ofRows
private theorem box30336_11_gram23_run0_eq : (box30336_11_gram19_right.bind (run row30336Orientation.signs 17 0x92a882a6a694a1746498b1a571b4a894987482a3a3b798a7ba87b48771a4a974a874)) = box30336_11_gram23_run0 := by decide +kernel

private theorem box30336_11_gram23_run : box30336_11_gram19_right.bind (run row30336Orientation.signs 17 0x92a882a6a694a1746498b1a571b4a894987482a3a3b798a7ba87b48771a4a974a874) = box30336_11_gram23_run0 :=
  box30336_11_gram23_run0_eq

private def box30336_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_11_gram23_run0 0 0 7 8 (81468816110439) false).map Grid.toRows)
private def box30336_11_gram23_left : Option (Grid 12) := box30336_11_gram23_leftRows.map Grid.ofRows
private theorem box30336_11_gram23_left_eq : splitChild? row30336Orientation.signs box30336_11_gram23_run0 0 0 7 8 (81468816110439) false = box30336_11_gram23_left := by decide +kernel

private def box30336_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_11_gram23_run0 0 0 7 8 (81468816110439) true).map Grid.toRows)
private def box30336_11_gram23_right : Option (Grid 12) := box30336_11_gram23_rightRows.map Grid.ofRows
private theorem box30336_11_gram23_right_eq : splitChild? row30336Orientation.signs box30336_11_gram23_run0 0 0 7 8 (81468816110439) true = box30336_11_gram23_right := by decide +kernel

private def box30336_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_11_gram23_left.bind (run row30336Orientation.signs 22 0x932121303120321032a821a831b782969286b1a592a382a3321021a8a3b731b7ba8793878296a89498748174))).map Grid.toRows)
private def box30336_11_gram24_run0 : Option (Grid 12) := box30336_11_gram24_run0Rows.map Grid.ofRows
private theorem box30336_11_gram24_run0_eq : (box30336_11_gram23_left.bind (run row30336Orientation.signs 22 0x932121303120321032a821a831b782969286b1a592a382a3321021a8a3b731b7ba8793878296a89498748174)) = box30336_11_gram24_run0 := by decide +kernel

private theorem box30336_11_gram24_run : box30336_11_gram23_left.bind (run row30336Orientation.signs 22 0x932121303120321032a821a831b782969286b1a592a382a3321021a8a3b731b7ba8793878296a89498748174) = box30336_11_gram24_run0 :=
  box30336_11_gram24_run0_eq

def box30336_11_gram24 : Tree 12 := .close 22 0x932121303120321032a821a831b782969286b1a592a382a3321021a8a3b731b7ba8793878296a89498748174
private theorem box30336_11_gram24_checked : box30336_11_gram24.checkToFrom row30336Orientation.signs (fun _ => false) box30336_11_gram23_left = true :=
  Tree.checkToFrom_close_eq box30336_11_gram24_run (by decide +kernel)

private def box30336_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_11_gram23_right.bind (run row30336Orientation.signs 32 0x714271327291329142712130312072a832a8219882964296928692a382a3321032a821a831b782a6b1a571b4a6946498a3b7ba87b487b3879387a87498748174))).map Grid.toRows)
private def box30336_11_gram25_run0 : Option (Grid 12) := box30336_11_gram25_run0Rows.map Grid.ofRows
private theorem box30336_11_gram25_run0_eq : (box30336_11_gram23_right.bind (run row30336Orientation.signs 32 0x714271327291329142712130312072a832a8219882964296928692a382a3321032a821a831b782a6b1a571b4a6946498a3b7ba87b487b3879387a87498748174)) = box30336_11_gram25_run0 := by decide +kernel

private theorem box30336_11_gram25_run : box30336_11_gram23_right.bind (run row30336Orientation.signs 32 0x714271327291329142712130312072a832a8219882964296928692a382a3321032a821a831b782a6b1a571b4a6946498a3b7ba87b487b3879387a87498748174) = box30336_11_gram25_run0 :=
  box30336_11_gram25_run0_eq

def box30336_11_gram25 : Tree 12 := .close 32 0x714271327291329142712130312072a832a8219882964296928692a382a3321032a821a831b782a6b1a571b4a6946498a3b7ba87b487b3879387a87498748174
private theorem box30336_11_gram25_checked : box30336_11_gram25.checkToFrom row30336Orientation.signs (fun _ => false) box30336_11_gram23_right = true :=
  Tree.checkToFrom_close_eq box30336_11_gram25_run (by decide +kernel)

def box30336_11_gram23 : Tree 12 := .split 17 0x92a882a6a694a1746498b1a571b4a894987482a3a3b798a7ba87b48771a4a974a874 7 8 (81468816110439) box30336_11_gram24 box30336_11_gram25
private theorem box30336_11_gram23_checked : box30336_11_gram23.checkToFrom row30336Orientation.signs (fun _ => false) box30336_11_gram19_right = true :=
  Tree.checkToFrom_split_eq box30336_11_gram23_run box30336_11_gram23_left_eq box30336_11_gram23_right_eq box30336_11_gram24_checked box30336_11_gram25_checked

def box30336_11_gram19 : Tree 12 := .split 3 0xba94a687b387 4 7 (-81468816110441) box30336_11_gram20 box30336_11_gram23
private theorem box30336_11_gram19_checked : box30336_11_gram19.checkToFrom row30336Orientation.signs (fun _ => false) box30336_11_gram18_left = true :=
  Tree.checkToFrom_split_eq box30336_11_gram19_run box30336_11_gram19_left_eq box30336_11_gram19_right_eq box30336_11_gram20_checked box30336_11_gram23_checked

private def box30336_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_11_gram18_right.bind (run row30336Orientation.signs 2 0xa6946487))).map Grid.toRows)
private def box30336_11_gram26_run0 : Option (Grid 12) := box30336_11_gram26_run0Rows.map Grid.ofRows
private theorem box30336_11_gram26_run0_eq : (box30336_11_gram18_right.bind (run row30336Orientation.signs 2 0xa6946487)) = box30336_11_gram26_run0 := by decide +kernel

private theorem box30336_11_gram26_run : box30336_11_gram18_right.bind (run row30336Orientation.signs 2 0xa6946487) = box30336_11_gram26_run0 :=
  box30336_11_gram26_run0_eq

private def box30336_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_11_gram26_run0 0 0 4 7 (-81468816110441) false).map Grid.toRows)
private def box30336_11_gram26_left : Option (Grid 12) := box30336_11_gram26_leftRows.map Grid.ofRows
private theorem box30336_11_gram26_left_eq : splitChild? row30336Orientation.signs box30336_11_gram26_run0 0 0 4 7 (-81468816110441) false = box30336_11_gram26_left := by decide +kernel

private def box30336_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_11_gram26_run0 0 0 4 7 (-81468816110441) true).map Grid.toRows)
private def box30336_11_gram26_right : Option (Grid 12) := box30336_11_gram26_rightRows.map Grid.ofRows
private theorem box30336_11_gram26_right_eq : splitChild? row30336Orientation.signs box30336_11_gram26_run0 0 0 4 7 (-81468816110441) true = box30336_11_gram26_right := by decide +kernel

private def box30336_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_11_gram26_left.bind (run row30336Orientation.signs 20 0x82a6b1a571b4a69476946184ba74a17481746174b47172a8648771b491a471a4ba9476946184a974))).map Grid.toRows)
private def box30336_11_gram27_run0 : Option (Grid 12) := box30336_11_gram27_run0Rows.map Grid.ofRows
private theorem box30336_11_gram27_run0_eq : (box30336_11_gram26_left.bind (run row30336Orientation.signs 20 0x82a6b1a571b4a69476946184ba74a17481746174b47172a8648771b491a471a4ba9476946184a974)) = box30336_11_gram27_run0 := by decide +kernel

private theorem box30336_11_gram27_run : box30336_11_gram26_left.bind (run row30336Orientation.signs 20 0x82a6b1a571b4a69476946184ba74a17481746174b47172a8648771b491a471a4ba9476946184a974) = box30336_11_gram27_run0 :=
  box30336_11_gram27_run0_eq

private def box30336_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_11_gram27_run0 0 0 7 8 (103857954392575) false).map Grid.toRows)
private def box30336_11_gram27_left : Option (Grid 12) := box30336_11_gram27_leftRows.map Grid.ofRows
private theorem box30336_11_gram27_left_eq : splitChild? row30336Orientation.signs box30336_11_gram27_run0 0 0 7 8 (103857954392575) false = box30336_11_gram27_left := by decide +kernel

private def box30336_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_11_gram27_run0 0 0 7 8 (103857954392575) true).map Grid.toRows)
private def box30336_11_gram27_right : Option (Grid 12) := box30336_11_gram27_rightRows.map Grid.ofRows
private theorem box30336_11_gram27_right_eq : splitChild? row30336Orientation.signs box30336_11_gram27_run0 0 0 7 8 (103857954392575) true = box30336_11_gram27_right := by decide +kernel

private def box30336_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_11_gram27_left.bind (run row30336Orientation.signs 32 0x21a521747283a26342712130321063b8b6a782a672a632a64286217682a3728372636172a632b6912130321063b872a882a632a62176a174617482a372a3a632b6912130321063b872a8a3b731b7b9a7b6a782a62176b1a591b471b4ba7472a8ba87a687b487b387))).map Grid.toRows)
private def box30336_11_gram28_run0 : Option (Grid 12) := box30336_11_gram28_run0Rows.map Grid.ofRows
private theorem box30336_11_gram28_run0_eq : (box30336_11_gram27_left.bind (run row30336Orientation.signs 32 0x21a521747283a26342712130321063b8b6a782a672a632a64286217682a3728372636172a632b6912130321063b872a882a632a62176a174617482a372a3a632b6912130321063b872a8a3b731b7b9a7b6a782a62176b1a591b471b4ba7472a8ba87a687b487b387)) = box30336_11_gram28_run0 := by decide +kernel

private def box30336_11_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_11_gram28_run0.bind (run row30336Orientation.signs 20 0x21a521747283a26342712130321063b8b6a782a672a632a64286217682a3728372636172a632b691))).map Grid.toRows)
private def box30336_11_gram28_run32 : Option (Grid 12) := box30336_11_gram28_run32Rows.map Grid.ofRows
private theorem box30336_11_gram28_run32_eq : (box30336_11_gram28_run0.bind (run row30336Orientation.signs 20 0x21a521747283a26342712130321063b8b6a782a672a632a64286217682a3728372636172a632b691)) = box30336_11_gram28_run32 := by decide +kernel

private theorem box30336_11_gram28_run : box30336_11_gram27_left.bind (run row30336Orientation.signs 52 0x21a521747283a26342712130321063b8b6a782a672a632a64286217682a3728372636172a632b6912130321063b872a882a632a62176a174617482a372a3a632b6912130321063b872a8a3b731b7b9a7b6a782a62176b1a591b471b4ba7472a8ba87a687b487b387) = box30336_11_gram28_run32 :=
  run_from_eq row30336Orientation.signs 32 20 0x21a521747283a26342712130321063b8b6a782a672a632a64286217682a3728372636172a632b6912130321063b872a882a632a62176a174617482a372a3a632b6912130321063b872a8a3b731b7b9a7b6a782a62176b1a591b471b4ba7472a8ba87a687b487b387 box30336_11_gram28_run0_eq (box30336_11_gram28_run32_eq)

def box30336_11_gram28 : Tree 12 := .close 52 0x21a521747283a26342712130321063b8b6a782a672a632a64286217682a3728372636172a632b6912130321063b872a882a632a62176a174617482a372a3a632b6912130321063b872a8a3b731b7b9a7b6a782a62176b1a591b471b4ba7472a8ba87a687b487b387
private theorem box30336_11_gram28_checked : box30336_11_gram28.checkToFrom row30336Orientation.signs (fun _ => false) box30336_11_gram27_left = true :=
  Tree.checkToFrom_close_eq box30336_11_gram28_run (by decide +kernel)

private def box30336_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_11_gram27_right.bind (run row30336Orientation.signs 32 0x432121303120321031b732a6437642762176b1a5a69476946184617442a372632130321063b8a3b743b731b7b6a7ba87a6876487b387728642762176768461848174))).map Grid.toRows)
private def box30336_11_gram29_run0 : Option (Grid 12) := box30336_11_gram29_run0Rows.map Grid.ofRows
private theorem box30336_11_gram29_run0_eq : (box30336_11_gram27_right.bind (run row30336Orientation.signs 32 0x432121303120321031b732a6437642762176b1a5a69476946184617442a372632130321063b8a3b743b731b7b6a7ba87a6876487b387728642762176768461848174)) = box30336_11_gram29_run0 := by decide +kernel

private def box30336_11_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_11_gram29_run0.bind (run row30336Orientation.signs 1 0x4321))).map Grid.toRows)
private def box30336_11_gram29_run32 : Option (Grid 12) := box30336_11_gram29_run32Rows.map Grid.ofRows
private theorem box30336_11_gram29_run32_eq : (box30336_11_gram29_run0.bind (run row30336Orientation.signs 1 0x4321)) = box30336_11_gram29_run32 := by decide +kernel

private theorem box30336_11_gram29_run : box30336_11_gram27_right.bind (run row30336Orientation.signs 33 0x432121303120321031b732a6437642762176b1a5a69476946184617442a372632130321063b8a3b743b731b7b6a7ba87a6876487b387728642762176768461848174) = box30336_11_gram29_run32 :=
  run_from_eq row30336Orientation.signs 32 1 0x432121303120321031b732a6437642762176b1a5a69476946184617442a372632130321063b8a3b743b731b7b6a7ba87a6876487b387728642762176768461848174 box30336_11_gram29_run0_eq (box30336_11_gram29_run32_eq)

def box30336_11_gram29 : Tree 12 := .close 33 0x432121303120321031b732a6437642762176b1a5a69476946184617442a372632130321063b8a3b743b731b7b6a7ba87a6876487b387728642762176768461848174
private theorem box30336_11_gram29_checked : box30336_11_gram29.checkToFrom row30336Orientation.signs (fun _ => false) box30336_11_gram27_right = true :=
  Tree.checkToFrom_close_eq box30336_11_gram29_run (by decide +kernel)

def box30336_11_gram27 : Tree 12 := .split 20 0x82a6b1a571b4a69476946184ba74a17481746174b47172a8648771b491a471a4ba9476946184a974 7 8 (103857954392575) box30336_11_gram28 box30336_11_gram29
private theorem box30336_11_gram27_checked : box30336_11_gram27.checkToFrom row30336Orientation.signs (fun _ => false) box30336_11_gram26_left = true :=
  Tree.checkToFrom_split_eq box30336_11_gram27_run box30336_11_gram27_left_eq box30336_11_gram27_right_eq box30336_11_gram28_checked box30336_11_gram29_checked

private def box30336_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_11_gram26_right.bind (run row30336Orientation.signs 4 0x71a4ba946184a174))).map Grid.toRows)
private def box30336_11_gram30_run0 : Option (Grid 12) := box30336_11_gram30_run0Rows.map Grid.ofRows
private theorem box30336_11_gram30_run0_eq : (box30336_11_gram26_right.bind (run row30336Orientation.signs 4 0x71a4ba946184a174)) = box30336_11_gram30_run0 := by decide +kernel

private theorem box30336_11_gram30_run : box30336_11_gram26_right.bind (run row30336Orientation.signs 4 0x71a4ba946184a174) = box30336_11_gram30_run0 :=
  box30336_11_gram30_run0_eq

private def box30336_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_11_gram30_run0 0 0 7 8 (103857954392575) false).map Grid.toRows)
private def box30336_11_gram30_left : Option (Grid 12) := box30336_11_gram30_leftRows.map Grid.ofRows
private theorem box30336_11_gram30_left_eq : splitChild? row30336Orientation.signs box30336_11_gram30_run0 0 0 7 8 (103857954392575) false = box30336_11_gram30_left := by decide +kernel

private def box30336_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_11_gram30_run0 0 0 7 8 (103857954392575) true).map Grid.toRows)
private def box30336_11_gram30_right : Option (Grid 12) := box30336_11_gram30_rightRows.map Grid.ofRows
private theorem box30336_11_gram30_right_eq : splitChild? row30336Orientation.signs box30336_11_gram30_run0 0 0 7 8 (103857954392575) true = box30336_11_gram30_right := by decide +kernel

private def box30336_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_11_gram30_left.bind (run row30336Orientation.signs 32 0x432121303120321032a882a64286a2b5217482a3b2914271321042962196928692a382a3617232a06120617460a3a0636032a05150212130321072a832a831b79387438782a6b1a591b471b4987476a863a821a8a3b793b7b9a798a7ba87a687b487b38782a6a8748174))).map Grid.toRows)
private def box30336_11_gram31_run0 : Option (Grid 12) := box30336_11_gram31_run0Rows.map Grid.ofRows
private theorem box30336_11_gram31_run0_eq : (box30336_11_gram30_left.bind (run row30336Orientation.signs 32 0x432121303120321032a882a64286a2b5217482a3b2914271321042962196928692a382a3617232a06120617460a3a0636032a05150212130321072a832a831b79387438782a6b1a591b471b4987476a863a821a8a3b793b7b9a798a7ba87a687b487b38782a6a8748174)) = box30336_11_gram31_run0 := by decide +kernel

private def box30336_11_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_11_gram31_run0.bind (run row30336Orientation.signs 21 0x432121303120321032a882a64286a2b5217482a3b2914271321042962196928692a382a3617232a06120))).map Grid.toRows)
private def box30336_11_gram31_run32 : Option (Grid 12) := box30336_11_gram31_run32Rows.map Grid.ofRows
private theorem box30336_11_gram31_run32_eq : (box30336_11_gram31_run0.bind (run row30336Orientation.signs 21 0x432121303120321032a882a64286a2b5217482a3b2914271321042962196928692a382a3617232a06120)) = box30336_11_gram31_run32 := by decide +kernel

private theorem box30336_11_gram31_run : box30336_11_gram30_left.bind (run row30336Orientation.signs 53 0x432121303120321032a882a64286a2b5217482a3b2914271321042962196928692a382a3617232a06120617460a3a0636032a05150212130321072a832a831b79387438782a6b1a591b471b4987476a863a821a8a3b793b7b9a798a7ba87a687b487b38782a6a8748174) = box30336_11_gram31_run32 :=
  run_from_eq row30336Orientation.signs 32 21 0x432121303120321032a882a64286a2b5217482a3b2914271321042962196928692a382a3617232a06120617460a3a0636032a05150212130321072a832a831b79387438782a6b1a591b471b4987476a863a821a8a3b793b7b9a798a7ba87a687b487b38782a6a8748174 box30336_11_gram31_run0_eq (box30336_11_gram31_run32_eq)

def box30336_11_gram31 : Tree 12 := .close 53 0x432121303120321032a882a64286a2b5217482a3b2914271321042962196928692a382a3617232a06120617460a3a0636032a05150212130321072a832a831b79387438782a6b1a591b471b4987476a863a821a8a3b793b7b9a798a7ba87a687b487b38782a6a8748174
private theorem box30336_11_gram31_checked : box30336_11_gram31.checkToFrom row30336Orientation.signs (fun _ => false) box30336_11_gram30_left = true :=
  Tree.checkToFrom_close_eq box30336_11_gram31_run (by decide +kernel)

private def box30336_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_11_gram30_right.bind (run row30336Orientation.signs 32 0x60323261632132a021306120312063b832a6a2b521a5b2a360a3a2632163a0636052a632b691a051502132a02130612063b832a62176b6a365a360a37263a0636032a05150212130321063b832a62176a1746174b6a3213063b872a8a3b753b731b7b9a7b6a782a6b1a571b4a6947694ba7475a8ba87a687b4876487b387))).map Grid.toRows)
private def box30336_11_gram32_run0 : Option (Grid 12) := box30336_11_gram32_run0Rows.map Grid.ofRows
private theorem box30336_11_gram32_run0_eq : (box30336_11_gram30_right.bind (run row30336Orientation.signs 32 0x60323261632132a021306120312063b832a6a2b521a5b2a360a3a2632163a0636052a632b691a051502132a02130612063b832a62176b6a365a360a37263a0636032a05150212130321063b832a62176a1746174b6a3213063b872a8a3b753b731b7b9a7b6a782a6b1a571b4a6947694ba7475a8ba87a687b4876487b387)) = box30336_11_gram32_run0 := by decide +kernel

private def box30336_11_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_11_gram32_run0.bind (run row30336Orientation.signs 31 0x60323261632132a021306120312063b832a6a2b521a5b2a360a3a2632163a0636052a632b691a051502132a02130612063b832a62176b6a365a360a37263))).map Grid.toRows)
private def box30336_11_gram32_run32 : Option (Grid 12) := box30336_11_gram32_run32Rows.map Grid.ofRows
private theorem box30336_11_gram32_run32_eq : (box30336_11_gram32_run0.bind (run row30336Orientation.signs 31 0x60323261632132a021306120312063b832a6a2b521a5b2a360a3a2632163a0636052a632b691a051502132a02130612063b832a62176b6a365a360a37263)) = box30336_11_gram32_run32 := by decide +kernel

private theorem box30336_11_gram32_run : box30336_11_gram30_right.bind (run row30336Orientation.signs 63 0x60323261632132a021306120312063b832a6a2b521a5b2a360a3a2632163a0636052a632b691a051502132a02130612063b832a62176b6a365a360a37263a0636032a05150212130321063b832a62176a1746174b6a3213063b872a8a3b753b731b7b9a7b6a782a6b1a571b4a6947694ba7475a8ba87a687b4876487b387) = box30336_11_gram32_run32 :=
  run_from_eq row30336Orientation.signs 32 31 0x60323261632132a021306120312063b832a6a2b521a5b2a360a3a2632163a0636052a632b691a051502132a02130612063b832a62176b6a365a360a37263a0636032a05150212130321063b832a62176a1746174b6a3213063b872a8a3b753b731b7b9a7b6a782a6b1a571b4a6947694ba7475a8ba87a687b4876487b387 box30336_11_gram32_run0_eq (box30336_11_gram32_run32_eq)

def box30336_11_gram32 : Tree 12 := .close 63 0x60323261632132a021306120312063b832a6a2b521a5b2a360a3a2632163a0636052a632b691a051502132a02130612063b832a62176b6a365a360a37263a0636032a05150212130321063b832a62176a1746174b6a3213063b872a8a3b753b731b7b9a7b6a782a6b1a571b4a6947694ba7475a8ba87a687b4876487b387
private theorem box30336_11_gram32_checked : box30336_11_gram32.checkToFrom row30336Orientation.signs (fun _ => false) box30336_11_gram30_right = true :=
  Tree.checkToFrom_close_eq box30336_11_gram32_run (by decide +kernel)

def box30336_11_gram30 : Tree 12 := .split 4 0x71a4ba946184a174 7 8 (103857954392575) box30336_11_gram31 box30336_11_gram32
private theorem box30336_11_gram30_checked : box30336_11_gram30.checkToFrom row30336Orientation.signs (fun _ => false) box30336_11_gram26_right = true :=
  Tree.checkToFrom_split_eq box30336_11_gram30_run box30336_11_gram30_left_eq box30336_11_gram30_right_eq box30336_11_gram31_checked box30336_11_gram32_checked

def box30336_11_gram26 : Tree 12 := .split 2 0xa6946487 4 7 (-81468816110441) box30336_11_gram27 box30336_11_gram30
private theorem box30336_11_gram26_checked : box30336_11_gram26.checkToFrom row30336Orientation.signs (fun _ => false) box30336_11_gram18_right = true :=
  Tree.checkToFrom_split_eq box30336_11_gram26_run box30336_11_gram26_left_eq box30336_11_gram26_right_eq box30336_11_gram27_checked box30336_11_gram30_checked

def box30336_11_gram18 : Tree 12 := .split 2 0x71a4a974 7 8 (92663385251507) box30336_11_gram19 box30336_11_gram26
private theorem box30336_11_gram18_checked : box30336_11_gram18.checkToFrom row30336Orientation.signs (fun _ => false) box30336_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box30336_11_gram18_run box30336_11_gram18_left_eq box30336_11_gram18_right_eq box30336_11_gram19_checked box30336_11_gram26_checked

def box30336_11_gram10 : Tree 12 := .split 1 0x6487 4 7 (-92663385251509) box30336_11_gram11 box30336_11_gram18
private theorem box30336_11_gram10_checked : box30336_11_gram10.checkToFrom row30336Orientation.signs (fun _ => false) box30336_11_gram8_right = true :=
  Tree.checkToFrom_split_eq box30336_11_gram10_run box30336_11_gram10_left_eq box30336_11_gram10_right_eq box30336_11_gram11_checked box30336_11_gram18_checked

def box30336_11_gram8 : Tree 12 := .split 6 0xa19771a4a1b471b4ba94a974 7 8 (70274246969371) box30336_11_gram9 box30336_11_gram10
private theorem box30336_11_gram8_checked : box30336_11_gram8.checkToFrom row30336Orientation.signs (fun _ => false) box30336_11_gram7_left = true :=
  Tree.checkToFrom_split_eq box30336_11_gram8_run box30336_11_gram8_left_eq box30336_11_gram8_right_eq box30336_11_gram9_checked box30336_11_gram10_checked

private def box30336_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_11_gram7_right.bind (run row30336Orientation.signs 5 0xa97474a9a97474a9a974))).map Grid.toRows)
private def box30336_11_gram33_run0 : Option (Grid 12) := box30336_11_gram33_run0Rows.map Grid.ofRows
private theorem box30336_11_gram33_run0_eq : (box30336_11_gram7_right.bind (run row30336Orientation.signs 5 0xa97474a9a97474a9a974)) = box30336_11_gram33_run0 := by decide +kernel

private theorem box30336_11_gram33_run : box30336_11_gram7_right.bind (run row30336Orientation.signs 5 0xa97474a9a97474a9a974) = box30336_11_gram33_run0 :=
  box30336_11_gram33_run0_eq

def box30336_11_gram33 : Tree 12 := .close 5 0xa97474a9a97474a9a974
private theorem box30336_11_gram33_checked : box30336_11_gram33.checkToFrom row30336Orientation.signs (fun _ => false) box30336_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box30336_11_gram33_run (by decide +kernel)

def box30336_11_gram7 : Tree 12 := .split 0 0x0 4 7 (-70274246969372) box30336_11_gram8 box30336_11_gram33
private theorem box30336_11_gram7_checked : box30336_11_gram7.checkToFrom row30336Orientation.signs (fun _ => false) box30336_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box30336_11_gram7_run box30336_11_gram7_left_eq box30336_11_gram7_right_eq box30336_11_gram8_checked box30336_11_gram33_checked

private def box30336_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_11_gram6_right.bind (run row30336Orientation.signs 4 0xa198819498b7a687))).map Grid.toRows)
private def box30336_11_gram34_run0 : Option (Grid 12) := box30336_11_gram34_run0Rows.map Grid.ofRows
private theorem box30336_11_gram34_run0_eq : (box30336_11_gram6_right.bind (run row30336Orientation.signs 4 0xa198819498b7a687)) = box30336_11_gram34_run0 := by decide +kernel

private theorem box30336_11_gram34_run : box30336_11_gram6_right.bind (run row30336Orientation.signs 4 0xa198819498b7a687) = box30336_11_gram34_run0 :=
  box30336_11_gram34_run0_eq

private def box30336_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_11_gram34_run0 0 0 4 7 (-70274246969372) false).map Grid.toRows)
private def box30336_11_gram34_left : Option (Grid 12) := box30336_11_gram34_leftRows.map Grid.ofRows
private theorem box30336_11_gram34_left_eq : splitChild? row30336Orientation.signs box30336_11_gram34_run0 0 0 4 7 (-70274246969372) false = box30336_11_gram34_left := by decide +kernel

private def box30336_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_11_gram34_run0 0 0 4 7 (-70274246969372) true).map Grid.toRows)
private def box30336_11_gram34_right : Option (Grid 12) := box30336_11_gram34_rightRows.map Grid.ofRows
private theorem box30336_11_gram34_right_eq : splitChild? row30336Orientation.signs box30336_11_gram34_run0 0 0 4 7 (-70274246969372) true = box30336_11_gram34_right := by decide +kernel

private def box30336_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_11_gram34_left.bind (run row30336Orientation.signs 15 0x76a872a872a67286a87676a8a197b38787a682a671a4a694648771b4a974))).map Grid.toRows)
private def box30336_11_gram35_run0 : Option (Grid 12) := box30336_11_gram35_run0Rows.map Grid.ofRows
private theorem box30336_11_gram35_run0_eq : (box30336_11_gram34_left.bind (run row30336Orientation.signs 15 0x76a872a872a67286a87676a8a197b38787a682a671a4a694648771b4a974)) = box30336_11_gram35_run0 := by decide +kernel

private theorem box30336_11_gram35_run : box30336_11_gram34_left.bind (run row30336Orientation.signs 15 0x76a872a872a67286a87676a8a197b38787a682a671a4a694648771b4a974) = box30336_11_gram35_run0 :=
  box30336_11_gram35_run0_eq

private def box30336_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_11_gram35_run0 0 0 4 7 (-92663385251509) false).map Grid.toRows)
private def box30336_11_gram35_left : Option (Grid 12) := box30336_11_gram35_leftRows.map Grid.ofRows
private theorem box30336_11_gram35_left_eq : splitChild? row30336Orientation.signs box30336_11_gram35_run0 0 0 4 7 (-92663385251509) false = box30336_11_gram35_left := by decide +kernel

private def box30336_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_11_gram35_run0 0 0 4 7 (-92663385251509) true).map Grid.toRows)
private def box30336_11_gram35_right : Option (Grid 12) := box30336_11_gram35_rightRows.map Grid.ofRows
private theorem box30336_11_gram35_right_eq : splitChild? row30336Orientation.signs box30336_11_gram35_run0 0 0 4 7 (-92663385251509) true = box30336_11_gram35_right := by decide +kernel

private def box30336_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_11_gram35_left.bind (run row30336Orientation.signs 1 0x8074))).map Grid.toRows)
private def box30336_11_gram36_run0 : Option (Grid 12) := box30336_11_gram36_run0Rows.map Grid.ofRows
private theorem box30336_11_gram36_run0_eq : (box30336_11_gram35_left.bind (run row30336Orientation.signs 1 0x8074)) = box30336_11_gram36_run0 := by decide +kernel

private theorem box30336_11_gram36_run : box30336_11_gram35_left.bind (run row30336Orientation.signs 1 0x8074) = box30336_11_gram36_run0 :=
  box30336_11_gram36_run0_eq

def box30336_11_gram36 : Tree 12 := .close 1 0x8074
private theorem box30336_11_gram36_checked : box30336_11_gram36.checkToFrom row30336Orientation.signs (fun _ => false) box30336_11_gram35_left = true :=
  Tree.checkToFrom_close_eq box30336_11_gram36_run (by decide +kernel)

private def box30336_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_11_gram35_right.bind (run row30336Orientation.signs 12 0x873232102176728382737263321063a831b7217671a46174))).map Grid.toRows)
private def box30336_11_gram37_run0 : Option (Grid 12) := box30336_11_gram37_run0Rows.map Grid.ofRows
private theorem box30336_11_gram37_run0_eq : (box30336_11_gram35_right.bind (run row30336Orientation.signs 12 0x873232102176728382737263321063a831b7217671a46174)) = box30336_11_gram37_run0 := by decide +kernel

private theorem box30336_11_gram37_run : box30336_11_gram35_right.bind (run row30336Orientation.signs 12 0x873232102176728382737263321063a831b7217671a46174) = box30336_11_gram37_run0 :=
  box30336_11_gram37_run0_eq

def box30336_11_gram37 : Tree 12 := .close 12 0x873232102176728382737263321063a831b7217671a46174
private theorem box30336_11_gram37_checked : box30336_11_gram37.checkToFrom row30336Orientation.signs (fun _ => false) box30336_11_gram35_right = true :=
  Tree.checkToFrom_close_eq box30336_11_gram37_run (by decide +kernel)

def box30336_11_gram35 : Tree 12 := .split 15 0x76a872a872a67286a87676a8a197b38787a682a671a4a694648771b4a974 4 7 (-92663385251509) box30336_11_gram36 box30336_11_gram37
private theorem box30336_11_gram35_checked : box30336_11_gram35.checkToFrom row30336Orientation.signs (fun _ => false) box30336_11_gram34_left = true :=
  Tree.checkToFrom_split_eq box30336_11_gram35_run box30336_11_gram35_left_eq box30336_11_gram35_right_eq box30336_11_gram36_checked box30336_11_gram37_checked

private def box30336_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_11_gram34_right.bind (run row30336Orientation.signs 5 0xa97474a9a97474a9a974))).map Grid.toRows)
private def box30336_11_gram38_run0 : Option (Grid 12) := box30336_11_gram38_run0Rows.map Grid.ofRows
private theorem box30336_11_gram38_run0_eq : (box30336_11_gram34_right.bind (run row30336Orientation.signs 5 0xa97474a9a97474a9a974)) = box30336_11_gram38_run0 := by decide +kernel

private theorem box30336_11_gram38_run : box30336_11_gram34_right.bind (run row30336Orientation.signs 5 0xa97474a9a97474a9a974) = box30336_11_gram38_run0 :=
  box30336_11_gram38_run0_eq

def box30336_11_gram38 : Tree 12 := .close 5 0xa97474a9a97474a9a974
private theorem box30336_11_gram38_checked : box30336_11_gram38.checkToFrom row30336Orientation.signs (fun _ => false) box30336_11_gram34_right = true :=
  Tree.checkToFrom_close_eq box30336_11_gram38_run (by decide +kernel)

def box30336_11_gram34 : Tree 12 := .split 4 0xa198819498b7a687 4 7 (-70274246969372) box30336_11_gram35 box30336_11_gram38
private theorem box30336_11_gram34_checked : box30336_11_gram34.checkToFrom row30336Orientation.signs (fun _ => false) box30336_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box30336_11_gram34_run box30336_11_gram34_left_eq box30336_11_gram34_right_eq box30336_11_gram35_checked box30336_11_gram38_checked

def box30336_11_gram6 : Tree 12 := .split 0 0x0 7 8 (115052523533644) box30336_11_gram7 box30336_11_gram34
private theorem box30336_11_gram6_checked : box30336_11_gram6.checkToFrom row30336Orientation.signs (fun _ => false) box30336_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box30336_11_gram6_run box30336_11_gram6_left_eq box30336_11_gram6_right_eq box30336_11_gram7_checked box30336_11_gram34_checked

def box30336_11_gram0 : Tree 12 := .split 4 0x91b481b482a37263 4 7 (-115052523533645) box30336_11_gram1 box30336_11_gram6
private theorem box30336_11_gram0_checked : box30336_11_gram0.checkToFrom row30336Orientation.signs (fun _ => false) box30336_11_start = true :=
  Tree.checkToFrom_split_eq box30336_11_gram0_run box30336_11_gram0_left_eq box30336_11_gram0_right_eq box30336_11_gram1_checked box30336_11_gram6_checked

def box30336_11 : CoherenceTree 12 := .box box30336_11_gram0

theorem box30336_11_checked : box30336_11.withAngles row30336Pattern row30336Orientation.signs row30336Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30336Pattern) (s := row30336Orientation.signs) (cuts := row30336Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box30336_11_gram0)
    box30336_11_start_eq box30336_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
