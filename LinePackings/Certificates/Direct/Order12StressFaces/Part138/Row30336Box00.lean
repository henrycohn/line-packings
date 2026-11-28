module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30336 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30336_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30336Pattern row30336Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box30336_0_start : Option (Grid 12) := box30336_0_startRows.map Grid.ofRows
private theorem box30336_0_start_eq : (some (angleStart row30336Pattern row30336Cuts (203787883138514, 204157319045446))) = box30336_0_start := by decide +kernel

private def box30336_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_0_start.bind (run row30336Orientation.signs 4 0x3260603282a37263))).map Grid.toRows)
private def box30336_0_gram0_run0 : Option (Grid 12) := box30336_0_gram0_run0Rows.map Grid.ofRows
private theorem box30336_0_gram0_run0_eq : (box30336_0_start.bind (run row30336Orientation.signs 4 0x3260603282a37263)) = box30336_0_gram0_run0 := by decide +kernel

private theorem box30336_0_gram0_run : box30336_0_start.bind (run row30336Orientation.signs 4 0x3260603282a37263) = box30336_0_gram0_run0 :=
  box30336_0_gram0_run0_eq

private def box30336_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_0_gram0_run0 0 0 4 7 (-108883598559678) false).map Grid.toRows)
private def box30336_0_gram0_left : Option (Grid 12) := box30336_0_gram0_leftRows.map Grid.ofRows
private theorem box30336_0_gram0_left_eq : splitChild? row30336Orientation.signs box30336_0_gram0_run0 0 0 4 7 (-108883598559678) false = box30336_0_gram0_left := by decide +kernel

private def box30336_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_0_gram0_run0 0 0 4 7 (-108883598559678) true).map Grid.toRows)
private def box30336_0_gram0_right : Option (Grid 12) := box30336_0_gram0_rightRows.map Grid.ofRows
private theorem box30336_0_gram0_right_eq : splitChild? row30336Orientation.signs box30336_0_gram0_run0 0 0 4 7 (-108883598559678) true = box30336_0_gram0_right := by decide +kernel

private def box30336_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_0_gram0_left.bind (run row30336Orientation.signs 3 0x71b487a4b374))).map Grid.toRows)
private def box30336_0_gram1_run0 : Option (Grid 12) := box30336_0_gram1_run0Rows.map Grid.ofRows
private theorem box30336_0_gram1_run0_eq : (box30336_0_gram0_left.bind (run row30336Orientation.signs 3 0x71b487a4b374)) = box30336_0_gram1_run0 := by decide +kernel

private theorem box30336_0_gram1_run : box30336_0_gram0_left.bind (run row30336Orientation.signs 3 0x71b487a4b374) = box30336_0_gram1_run0 :=
  box30336_0_gram1_run0_eq

private def box30336_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_0_gram1_run0 0 0 7 8 (82219221017798) false).map Grid.toRows)
private def box30336_0_gram1_left : Option (Grid 12) := box30336_0_gram1_leftRows.map Grid.ofRows
private theorem box30336_0_gram1_left_eq : splitChild? row30336Orientation.signs box30336_0_gram1_run0 0 0 7 8 (82219221017798) false = box30336_0_gram1_left := by decide +kernel

private def box30336_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_0_gram1_run0 0 0 7 8 (82219221017798) true).map Grid.toRows)
private def box30336_0_gram1_right : Option (Grid 12) := box30336_0_gram1_rightRows.map Grid.ofRows
private theorem box30336_0_gram1_right_eq : splitChild? row30336Orientation.signs box30336_0_gram1_run0 0 0 7 8 (82219221017798) true = box30336_0_gram1_right := by decide +kernel

private def box30336_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_0_gram1_left.bind (run row30336Orientation.signs 5 0xa1b771a4a1b4ba83b387))).map Grid.toRows)
private def box30336_0_gram2_run0 : Option (Grid 12) := box30336_0_gram2_run0Rows.map Grid.ofRows
private theorem box30336_0_gram2_run0_eq : (box30336_0_gram1_left.bind (run row30336Orientation.signs 5 0xa1b771a4a1b4ba83b387)) = box30336_0_gram2_run0 := by decide +kernel

private theorem box30336_0_gram2_run : box30336_0_gram1_left.bind (run row30336Orientation.signs 5 0xa1b771a4a1b4ba83b387) = box30336_0_gram2_run0 :=
  box30336_0_gram2_run0_eq

private def box30336_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_0_gram2_run0 0 0 7 8 (47914549545854) false).map Grid.toRows)
private def box30336_0_gram2_left : Option (Grid 12) := box30336_0_gram2_leftRows.map Grid.ofRows
private theorem box30336_0_gram2_left_eq : splitChild? row30336Orientation.signs box30336_0_gram2_run0 0 0 7 8 (47914549545854) false = box30336_0_gram2_left := by decide +kernel

private def box30336_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_0_gram2_run0 0 0 7 8 (47914549545854) true).map Grid.toRows)
private def box30336_0_gram2_right : Option (Grid 12) := box30336_0_gram2_rightRows.map Grid.ofRows
private theorem box30336_0_gram2_right_eq : splitChild? row30336Orientation.signs box30336_0_gram2_run0 0 0 7 8 (47914549545854) true = box30336_0_gram2_right := by decide +kernel

private def box30336_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_0_gram2_left.bind (run row30336Orientation.signs 1 0xb873))).map Grid.toRows)
private def box30336_0_gram3_run0 : Option (Grid 12) := box30336_0_gram3_run0Rows.map Grid.ofRows
private theorem box30336_0_gram3_run0_eq : (box30336_0_gram2_left.bind (run row30336Orientation.signs 1 0xb873)) = box30336_0_gram3_run0 := by decide +kernel

private theorem box30336_0_gram3_run : box30336_0_gram2_left.bind (run row30336Orientation.signs 1 0xb873) = box30336_0_gram3_run0 :=
  box30336_0_gram3_run0_eq

def box30336_0_gram3 : Tree 12 := .close 1 0xb873
private theorem box30336_0_gram3_checked : box30336_0_gram3.checkToFrom row30336Orientation.signs (fun _ => false) box30336_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box30336_0_gram3_run (by decide +kernel)

private def box30336_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_0_gram2_right.bind (run row30336Orientation.signs 15 0x75b471a474b171a474b171a474b171a474b171a474b1a1b7a687648771a4))).map Grid.toRows)
private def box30336_0_gram4_run0 : Option (Grid 12) := box30336_0_gram4_run0Rows.map Grid.ofRows
private theorem box30336_0_gram4_run0_eq : (box30336_0_gram2_right.bind (run row30336Orientation.signs 15 0x75b471a474b171a474b171a474b171a474b171a474b1a1b7a687648771a4)) = box30336_0_gram4_run0 := by decide +kernel

private theorem box30336_0_gram4_run : box30336_0_gram2_right.bind (run row30336Orientation.signs 15 0x75b471a474b171a474b171a474b171a474b171a474b1a1b7a687648771a4) = box30336_0_gram4_run0 :=
  box30336_0_gram4_run0_eq

private def box30336_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_0_gram4_run0 0 0 4 7 (-136337666398571) false).map Grid.toRows)
private def box30336_0_gram4_left : Option (Grid 12) := box30336_0_gram4_leftRows.map Grid.ofRows
private theorem box30336_0_gram4_left_eq : splitChild? row30336Orientation.signs box30336_0_gram4_run0 0 0 4 7 (-136337666398571) false = box30336_0_gram4_left := by decide +kernel

private def box30336_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_0_gram4_run0 0 0 4 7 (-136337666398571) true).map Grid.toRows)
private def box30336_0_gram4_right : Option (Grid 12) := box30336_0_gram4_rightRows.map Grid.ofRows
private theorem box30336_0_gram4_right_eq : splitChild? row30336Orientation.signs box30336_0_gram4_run0 0 0 4 7 (-136337666398571) true = box30336_0_gram4_right := by decide +kernel

private def box30336_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_0_gram4_left.bind (run row30336Orientation.signs 20 0x8732827172617251213081b731b7618732a675b471b471a4a69476946184a974817474b1b4715471))).map Grid.toRows)
private def box30336_0_gram5_run0 : Option (Grid 12) := box30336_0_gram5_run0Rows.map Grid.ofRows
private theorem box30336_0_gram5_run0_eq : (box30336_0_gram4_left.bind (run row30336Orientation.signs 20 0x8732827172617251213081b731b7618732a675b471b471a4a69476946184a974817474b1b4715471)) = box30336_0_gram5_run0 := by decide +kernel

private theorem box30336_0_gram5_run : box30336_0_gram4_left.bind (run row30336Orientation.signs 20 0x8732827172617251213081b731b7618732a675b471b471a4a69476946184a974817474b1b4715471) = box30336_0_gram5_run0 :=
  box30336_0_gram5_run0_eq

def box30336_0_gram5 : Tree 12 := .close 20 0x8732827172617251213081b731b7618732a675b471b471a4a69476946184a974817474b1b4715471
private theorem box30336_0_gram5_checked : box30336_0_gram5.checkToFrom row30336Orientation.signs (fun _ => false) box30336_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box30336_0_gram5_run (by decide +kernel)

private def box30336_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_0_gram4_right.bind (run row30336Orientation.signs 26 0x219661848172617292b172b17691b29172919271725161302130312081b731b732a691a471a4a69476946184a974a17481746032))).map Grid.toRows)
private def box30336_0_gram6_run0 : Option (Grid 12) := box30336_0_gram6_run0Rows.map Grid.ofRows
private theorem box30336_0_gram6_run0_eq : (box30336_0_gram4_right.bind (run row30336Orientation.signs 26 0x219661848172617292b172b17691b29172919271725161302130312081b731b732a691a471a4a69476946184a974a17481746032)) = box30336_0_gram6_run0 := by decide +kernel

private theorem box30336_0_gram6_run : box30336_0_gram4_right.bind (run row30336Orientation.signs 26 0x219661848172617292b172b17691b29172919271725161302130312081b731b732a691a471a4a69476946184a974a17481746032) = box30336_0_gram6_run0 :=
  box30336_0_gram6_run0_eq

def box30336_0_gram6 : Tree 12 := .close 26 0x219661848172617292b172b17691b29172919271725161302130312081b731b732a691a471a4a69476946184a974a17481746032
private theorem box30336_0_gram6_checked : box30336_0_gram6.checkToFrom row30336Orientation.signs (fun _ => false) box30336_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box30336_0_gram6_run (by decide +kernel)

def box30336_0_gram4 : Tree 12 := .split 15 0x75b471a474b171a474b171a474b171a474b171a474b1a1b7a687648771a4 4 7 (-136337666398571) box30336_0_gram5 box30336_0_gram6
private theorem box30336_0_gram4_checked : box30336_0_gram4.checkToFrom row30336Orientation.signs (fun _ => false) box30336_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box30336_0_gram4_run box30336_0_gram4_left_eq box30336_0_gram4_right_eq box30336_0_gram5_checked box30336_0_gram6_checked

def box30336_0_gram2 : Tree 12 := .split 5 0xa1b771a4a1b4ba83b387 7 8 (47914549545854) box30336_0_gram3 box30336_0_gram4
private theorem box30336_0_gram2_checked : box30336_0_gram2.checkToFrom row30336Orientation.signs (fun _ => false) box30336_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box30336_0_gram2_run box30336_0_gram2_left_eq box30336_0_gram2_right_eq box30336_0_gram3_checked box30336_0_gram4_checked

private def box30336_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_0_gram1_right.bind (run row30336Orientation.signs 2 0xa6876487))).map Grid.toRows)
private def box30336_0_gram7_run0 : Option (Grid 12) := box30336_0_gram7_run0Rows.map Grid.ofRows
private theorem box30336_0_gram7_run0_eq : (box30336_0_gram1_right.bind (run row30336Orientation.signs 2 0xa6876487)) = box30336_0_gram7_run0 := by decide +kernel

private theorem box30336_0_gram7_run : box30336_0_gram1_right.bind (run row30336Orientation.signs 2 0xa6876487) = box30336_0_gram7_run0 :=
  box30336_0_gram7_run0_eq

private def box30336_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_0_gram7_run0 0 0 4 7 (-146132750975482) false).map Grid.toRows)
private def box30336_0_gram7_left : Option (Grid 12) := box30336_0_gram7_leftRows.map Grid.ofRows
private theorem box30336_0_gram7_left_eq : splitChild? row30336Orientation.signs box30336_0_gram7_run0 0 0 4 7 (-146132750975482) false = box30336_0_gram7_left := by decide +kernel

private def box30336_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_0_gram7_run0 0 0 4 7 (-146132750975482) true).map Grid.toRows)
private def box30336_0_gram7_right : Option (Grid 12) := box30336_0_gram7_rightRows.map Grid.ofRows
private theorem box30336_0_gram7_right_eq : splitChild? row30336Orientation.signs box30336_0_gram7_run0 0 0 4 7 (-146132750975482) true = box30336_0_gram7_right := by decide +kernel

private def box30336_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_0_gram7_left.bind (run row30336Orientation.signs 1 0x8074))).map Grid.toRows)
private def box30336_0_gram8_run0 : Option (Grid 12) := box30336_0_gram8_run0Rows.map Grid.ofRows
private theorem box30336_0_gram8_run0_eq : (box30336_0_gram7_left.bind (run row30336Orientation.signs 1 0x8074)) = box30336_0_gram8_run0 := by decide +kernel

private theorem box30336_0_gram8_run : box30336_0_gram7_left.bind (run row30336Orientation.signs 1 0x8074) = box30336_0_gram8_run0 :=
  box30336_0_gram8_run0_eq

def box30336_0_gram8 : Tree 12 := .close 1 0x8074
private theorem box30336_0_gram8_checked : box30336_0_gram8.checkToFrom row30336Orientation.signs (fun _ => false) box30336_0_gram7_left = true :=
  Tree.checkToFrom_close_eq box30336_0_gram8_run (by decide +kernel)

private def box30336_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_0_gram7_right.bind (run row30336Orientation.signs 22 0xb14242b142a1b241a24121303120a1b731b732a64296b1a571a4ba91a1b992a882a698a4ba94a694a9749874))).map Grid.toRows)
private def box30336_0_gram9_run0 : Option (Grid 12) := box30336_0_gram9_run0Rows.map Grid.ofRows
private theorem box30336_0_gram9_run0_eq : (box30336_0_gram7_right.bind (run row30336Orientation.signs 22 0xb14242b142a1b241a24121303120a1b731b732a64296b1a571a4ba91a1b992a882a698a4ba94a694a9749874)) = box30336_0_gram9_run0 := by decide +kernel

private theorem box30336_0_gram9_run : box30336_0_gram7_right.bind (run row30336Orientation.signs 22 0xb14242b142a1b241a24121303120a1b731b732a64296b1a571a4ba91a1b992a882a698a4ba94a694a9749874) = box30336_0_gram9_run0 :=
  box30336_0_gram9_run0_eq

def box30336_0_gram9 : Tree 12 := .close 22 0xb14242b142a1b241a24121303120a1b731b732a64296b1a571a4ba91a1b992a882a698a4ba94a694a9749874
private theorem box30336_0_gram9_checked : box30336_0_gram9.checkToFrom row30336Orientation.signs (fun _ => false) box30336_0_gram7_right = true :=
  Tree.checkToFrom_close_eq box30336_0_gram9_run (by decide +kernel)

def box30336_0_gram7 : Tree 12 := .split 2 0xa6876487 4 7 (-146132750975482) box30336_0_gram8 box30336_0_gram9
private theorem box30336_0_gram7_checked : box30336_0_gram7.checkToFrom row30336Orientation.signs (fun _ => false) box30336_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box30336_0_gram7_run box30336_0_gram7_left_eq box30336_0_gram7_right_eq box30336_0_gram8_checked box30336_0_gram9_checked

def box30336_0_gram1 : Tree 12 := .split 3 0x71b487a4b374 7 8 (82219221017798) box30336_0_gram2 box30336_0_gram7
private theorem box30336_0_gram1_checked : box30336_0_gram1.checkToFrom row30336Orientation.signs (fun _ => false) box30336_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box30336_0_gram1_run box30336_0_gram1_left_eq box30336_0_gram1_right_eq box30336_0_gram2_checked box30336_0_gram7_checked

private theorem box30336_0_gram10_run : box30336_0_gram0_right.bind (run row30336Orientation.signs 0 0x0) = box30336_0_gram0_right :=
  run_from_zero row30336Orientation.signs 0 box30336_0_gram0_right

private def box30336_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_0_gram0_right 0 0 7 8 (108883598559678) false).map Grid.toRows)
private def box30336_0_gram10_left : Option (Grid 12) := box30336_0_gram10_leftRows.map Grid.ofRows
private theorem box30336_0_gram10_left_eq : splitChild? row30336Orientation.signs box30336_0_gram0_right 0 0 7 8 (108883598559678) false = box30336_0_gram10_left := by decide +kernel

private def box30336_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_0_gram0_right 0 0 7 8 (108883598559678) true).map Grid.toRows)
private def box30336_0_gram10_right : Option (Grid 12) := box30336_0_gram10_rightRows.map Grid.ofRows
private theorem box30336_0_gram10_right_eq : splitChild? row30336Orientation.signs box30336_0_gram0_right 0 0 7 8 (108883598559678) true = box30336_0_gram10_right := by decide +kernel

private def box30336_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_0_gram10_left.bind (run row30336Orientation.signs 1 0xb387))).map Grid.toRows)
private def box30336_0_gram11_run0 : Option (Grid 12) := box30336_0_gram11_run0Rows.map Grid.ofRows
private theorem box30336_0_gram11_run0_eq : (box30336_0_gram10_left.bind (run row30336Orientation.signs 1 0xb387)) = box30336_0_gram11_run0 := by decide +kernel

private theorem box30336_0_gram11_run : box30336_0_gram10_left.bind (run row30336Orientation.signs 1 0xb387) = box30336_0_gram11_run0 :=
  box30336_0_gram11_run0_eq

private def box30336_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_0_gram11_run0 0 0 4 7 (-61246738316794) false).map Grid.toRows)
private def box30336_0_gram11_left : Option (Grid 12) := box30336_0_gram11_leftRows.map Grid.ofRows
private theorem box30336_0_gram11_left_eq : splitChild? row30336Orientation.signs box30336_0_gram11_run0 0 0 4 7 (-61246738316794) false = box30336_0_gram11_left := by decide +kernel

private def box30336_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_0_gram11_run0 0 0 4 7 (-61246738316794) true).map Grid.toRows)
private def box30336_0_gram11_right : Option (Grid 12) := box30336_0_gram11_rightRows.map Grid.ofRows
private theorem box30336_0_gram11_right_eq : splitChild? row30336Orientation.signs box30336_0_gram11_run0 0 0 4 7 (-61246738316794) true = box30336_0_gram11_right := by decide +kernel

private def box30336_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_0_gram11_left.bind (run row30336Orientation.signs 4 0xa1b471b4ba94a974))).map Grid.toRows)
private def box30336_0_gram12_run0 : Option (Grid 12) := box30336_0_gram12_run0Rows.map Grid.ofRows
private theorem box30336_0_gram12_run0_eq : (box30336_0_gram11_left.bind (run row30336Orientation.signs 4 0xa1b471b4ba94a974)) = box30336_0_gram12_run0 := by decide +kernel

private theorem box30336_0_gram12_run : box30336_0_gram11_left.bind (run row30336Orientation.signs 4 0xa1b471b4ba94a974) = box30336_0_gram12_run0 :=
  box30336_0_gram12_run0_eq

private def box30336_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_0_gram12_run0 0 0 7 8 (61246738316794) false).map Grid.toRows)
private def box30336_0_gram12_left : Option (Grid 12) := box30336_0_gram12_leftRows.map Grid.ofRows
private theorem box30336_0_gram12_left_eq : splitChild? row30336Orientation.signs box30336_0_gram12_run0 0 0 7 8 (61246738316794) false = box30336_0_gram12_left := by decide +kernel

private def box30336_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_0_gram12_run0 0 0 7 8 (61246738316794) true).map Grid.toRows)
private def box30336_0_gram12_right : Option (Grid 12) := box30336_0_gram12_rightRows.map Grid.ofRows
private theorem box30336_0_gram12_right_eq : splitChild? row30336Orientation.signs box30336_0_gram12_run0 0 0 7 8 (61246738316794) true = box30336_0_gram12_right := by decide +kernel

private def box30336_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_0_gram12_left.bind (run row30336Orientation.signs 32 0x932121303120321031b921b932a8b9a7ba879387b2878296a89487b392b1b251213031b972a832a8a3b798a7ba87b3879387b2878296b1a5a89487b392a372a8a3b7a1b7b9a798a7ba87b3879387829671a4a894987487b392a3b387938787b398a7b387))).map Grid.toRows)
private def box30336_0_gram13_run0 : Option (Grid 12) := box30336_0_gram13_run0Rows.map Grid.ofRows
private theorem box30336_0_gram13_run0_eq : (box30336_0_gram12_left.bind (run row30336Orientation.signs 32 0x932121303120321031b921b932a8b9a7ba879387b2878296a89487b392b1b251213031b972a832a8a3b798a7ba87b3879387b2878296b1a5a89487b392a372a8a3b7a1b7b9a798a7ba87b3879387829671a4a894987487b392a3b387938787b398a7b387)) = box30336_0_gram13_run0 := by decide +kernel

private def box30336_0_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_0_gram13_run0.bind (run row30336Orientation.signs 18 0x932121303120321031b921b932a8b9a7ba879387b2878296a89487b392b1b251213031b9))).map Grid.toRows)
private def box30336_0_gram13_run32 : Option (Grid 12) := box30336_0_gram13_run32Rows.map Grid.ofRows
private theorem box30336_0_gram13_run32_eq : (box30336_0_gram13_run0.bind (run row30336Orientation.signs 18 0x932121303120321031b921b932a8b9a7ba879387b2878296a89487b392b1b251213031b9)) = box30336_0_gram13_run32 := by decide +kernel

private theorem box30336_0_gram13_run : box30336_0_gram12_left.bind (run row30336Orientation.signs 50 0x932121303120321031b921b932a8b9a7ba879387b2878296a89487b392b1b251213031b972a832a8a3b798a7ba87b3879387b2878296b1a5a89487b392a372a8a3b7a1b7b9a798a7ba87b3879387829671a4a894987487b392a3b387938787b398a7b387) = box30336_0_gram13_run32 :=
  run_from_eq row30336Orientation.signs 32 18 0x932121303120321031b921b932a8b9a7ba879387b2878296a89487b392b1b251213031b972a832a8a3b798a7ba87b3879387b2878296b1a5a89487b392a372a8a3b7a1b7b9a798a7ba87b3879387829671a4a894987487b392a3b387938787b398a7b387 box30336_0_gram13_run0_eq (box30336_0_gram13_run32_eq)

def box30336_0_gram13 : Tree 12 := .close 50 0x932121303120321031b921b932a8b9a7ba879387b2878296a89487b392b1b251213031b972a832a8a3b798a7ba87b3879387b2878296b1a5a89487b392a372a8a3b7a1b7b9a798a7ba87b3879387829671a4a894987487b392a3b387938787b398a7b387
private theorem box30336_0_gram13_checked : box30336_0_gram13.checkToFrom row30336Orientation.signs (fun _ => false) box30336_0_gram12_left = true :=
  Tree.checkToFrom_close_eq box30336_0_gram13_run (by decide +kernel)

private def box30336_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_0_gram12_right.bind (run row30336Orientation.signs 2 0xa6876487))).map Grid.toRows)
private def box30336_0_gram14_run0 : Option (Grid 12) := box30336_0_gram14_run0Rows.map Grid.ofRows
private theorem box30336_0_gram14_run0_eq : (box30336_0_gram12_right.bind (run row30336Orientation.signs 2 0xa6876487)) = box30336_0_gram14_run0 := by decide +kernel

private theorem box30336_0_gram14_run : box30336_0_gram12_right.bind (run row30336Orientation.signs 2 0xa6876487) = box30336_0_gram14_run0 :=
  box30336_0_gram14_run0_eq

private def box30336_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_0_gram14_run0 0 0 4 7 (-85065168438236) false).map Grid.toRows)
private def box30336_0_gram14_left : Option (Grid 12) := box30336_0_gram14_leftRows.map Grid.ofRows
private theorem box30336_0_gram14_left_eq : splitChild? row30336Orientation.signs box30336_0_gram14_run0 0 0 4 7 (-85065168438236) false = box30336_0_gram14_left := by decide +kernel

private def box30336_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_0_gram14_run0 0 0 4 7 (-85065168438236) true).map Grid.toRows)
private def box30336_0_gram14_right : Option (Grid 12) := box30336_0_gram14_rightRows.map Grid.ofRows
private theorem box30336_0_gram14_right_eq : splitChild? row30336Orientation.signs box30336_0_gram14_run0 0 0 4 7 (-85065168438236) true = box30336_0_gram14_right := by decide +kernel

private def box30336_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_0_gram14_left.bind (run row30336Orientation.signs 26 0x806363a280a260a232a0a230632082a682a380a360a3a06360a2a0515021213031b732a671a4a694a174a197648771b471a4a974))).map Grid.toRows)
private def box30336_0_gram15_run0 : Option (Grid 12) := box30336_0_gram15_run0Rows.map Grid.ofRows
private theorem box30336_0_gram15_run0_eq : (box30336_0_gram14_left.bind (run row30336Orientation.signs 26 0x806363a280a260a232a0a230632082a682a380a360a3a06360a2a0515021213031b732a671a4a694a174a197648771b471a4a974)) = box30336_0_gram15_run0 := by decide +kernel

private theorem box30336_0_gram15_run : box30336_0_gram14_left.bind (run row30336Orientation.signs 26 0x806363a280a260a232a0a230632082a682a380a360a3a06360a2a0515021213031b732a671a4a694a174a197648771b471a4a974) = box30336_0_gram15_run0 :=
  box30336_0_gram15_run0_eq

def box30336_0_gram15 : Tree 12 := .close 26 0x806363a280a260a232a0a230632082a682a380a360a3a06360a2a0515021213031b732a671a4a694a174a197648771b471a4a974
private theorem box30336_0_gram15_checked : box30336_0_gram15.checkToFrom row30336Orientation.signs (fun _ => false) box30336_0_gram14_left = true :=
  Tree.checkToFrom_close_eq box30336_0_gram15_run (by decide +kernel)

private def box30336_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_0_gram14_right.bind (run row30336Orientation.signs 9 0xa19771a4a19771a4a19771a4a19771a4a974))).map Grid.toRows)
private def box30336_0_gram16_run0 : Option (Grid 12) := box30336_0_gram16_run0Rows.map Grid.ofRows
private theorem box30336_0_gram16_run0_eq : (box30336_0_gram14_right.bind (run row30336Orientation.signs 9 0xa19771a4a19771a4a19771a4a19771a4a974)) = box30336_0_gram16_run0 := by decide +kernel

private theorem box30336_0_gram16_run : box30336_0_gram14_right.bind (run row30336Orientation.signs 9 0xa19771a4a19771a4a19771a4a19771a4a974) = box30336_0_gram16_run0 :=
  box30336_0_gram16_run0_eq

private def box30336_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_0_gram16_run0 0 0 7 8 (85065168438236) false).map Grid.toRows)
private def box30336_0_gram16_left : Option (Grid 12) := box30336_0_gram16_leftRows.map Grid.ofRows
private theorem box30336_0_gram16_left_eq : splitChild? row30336Orientation.signs box30336_0_gram16_run0 0 0 7 8 (85065168438236) false = box30336_0_gram16_left := by decide +kernel

private def box30336_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_0_gram16_run0 0 0 7 8 (85065168438236) true).map Grid.toRows)
private def box30336_0_gram16_right : Option (Grid 12) := box30336_0_gram16_rightRows.map Grid.ofRows
private theorem box30336_0_gram16_right_eq : splitChild? row30336Orientation.signs box30336_0_gram16_run0 0 0 7 8 (85065168438236) true = box30336_0_gram16_right := by decide +kernel

private def box30336_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_0_gram16_left.bind (run row30336Orientation.signs 32 0x316261323291613021303120321032a821a882966184318481a2a182603292b1b251213032a8b2878296817492a331b972a832a8829671a4938492a3a19793874387928671b4a894987443b798a7b487b387))).map Grid.toRows)
private def box30336_0_gram17_run0 : Option (Grid 12) := box30336_0_gram17_run0Rows.map Grid.ofRows
private theorem box30336_0_gram17_run0_eq : (box30336_0_gram16_left.bind (run row30336Orientation.signs 32 0x316261323291613021303120321032a821a882966184318481a2a182603292b1b251213032a8b2878296817492a331b972a832a8829671a4938492a3a19793874387928671b4a894987443b798a7b487b387)) = box30336_0_gram17_run0 := by decide +kernel

private def box30336_0_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_0_gram17_run0.bind (run row30336Orientation.signs 9 0x316261323291613021303120321032a821a8))).map Grid.toRows)
private def box30336_0_gram17_run32 : Option (Grid 12) := box30336_0_gram17_run32Rows.map Grid.ofRows
private theorem box30336_0_gram17_run32_eq : (box30336_0_gram17_run0.bind (run row30336Orientation.signs 9 0x316261323291613021303120321032a821a8)) = box30336_0_gram17_run32 := by decide +kernel

private theorem box30336_0_gram17_run : box30336_0_gram16_left.bind (run row30336Orientation.signs 41 0x316261323291613021303120321032a821a882966184318481a2a182603292b1b251213032a8b2878296817492a331b972a832a8829671a4938492a3a19793874387928671b4a894987443b798a7b487b387) = box30336_0_gram17_run32 :=
  run_from_eq row30336Orientation.signs 32 9 0x316261323291613021303120321032a821a882966184318481a2a182603292b1b251213032a8b2878296817492a331b972a832a8829671a4938492a3a19793874387928671b4a894987443b798a7b487b387 box30336_0_gram17_run0_eq (box30336_0_gram17_run32_eq)

def box30336_0_gram17 : Tree 12 := .close 41 0x316261323291613021303120321032a821a882966184318481a2a182603292b1b251213032a8b2878296817492a331b972a832a8829671a4938492a3a19793874387928671b4a894987443b798a7b487b387
private theorem box30336_0_gram17_checked : box30336_0_gram17.checkToFrom row30336Orientation.signs (fun _ => false) box30336_0_gram16_left = true :=
  Tree.checkToFrom_close_eq box30336_0_gram17_run (by decide +kernel)

private def box30336_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_0_gram16_right.bind (run row30336Orientation.signs 32 0x1076617460a37083716380a260a26132a03276916471a05132a0a13021306120312063b832a831b782a6219671a4617460a3a163a0636052a63292b1b6917691b291a051502132606130213063b832a831b782a6219671a465a360a3a1636052a63292b1b6915021326061302130532063b832a882a6617465a36052a632b6917691b2515021326021305320612063b832a882a6617465a360a36052a632b691769132605320612063b8617465a360a36052b691769132605320612063b8617465a360a36052b6917691612063b8617465a36032b6917691326053206120618460a381a26032a0515021213032a882a682a376a853b732a6a69475a8a3b731b7ba87a6876487b387a874))).map Grid.toRows)
private def box30336_0_gram18_run0 : Option (Grid 12) := box30336_0_gram18_run0Rows.map Grid.ofRows
private theorem box30336_0_gram18_run0_eq : (box30336_0_gram16_right.bind (run row30336Orientation.signs 32 0x1076617460a37083716380a260a26132a03276916471a05132a0a13021306120312063b832a831b782a6219671a4617460a3a163a0636052a63292b1b6917691b291a051502132606130213063b832a831b782a6219671a465a360a3a1636052a63292b1b6915021326061302130532063b832a882a6617465a36052a632b6917691b2515021326021305320612063b832a882a6617465a360a36052a632b691769132605320612063b8617465a360a36052b691769132605320612063b8617465a360a36052b6917691612063b8617465a36032b6917691326053206120618460a381a26032a0515021213032a882a682a376a853b732a6a69475a8a3b731b7ba87a6876487b387a874)) = box30336_0_gram18_run0 := by decide +kernel

private def box30336_0_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_0_gram18_run0.bind (run row30336Orientation.signs 32 0x1076617460a37083716380a260a26132a03276916471a05132a0a13021306120312063b832a831b782a6219671a4617460a3a163a0636052a63292b1b6917691b291a051502132606130213063b832a831b782a6219671a465a360a3a1636052a63292b1b6915021326061302130532063b832a882a6617465a36052a632b6917691b2515021326021305320612063b832a882a6617465a360a36052a632b691769132605320612063b8617465a360a36052b691769132605320612063b8617465a360a36052b6917691))).map Grid.toRows)
private def box30336_0_gram18_run32 : Option (Grid 12) := box30336_0_gram18_run32Rows.map Grid.ofRows
private theorem box30336_0_gram18_run32_eq : (box30336_0_gram18_run0.bind (run row30336Orientation.signs 32 0x1076617460a37083716380a260a26132a03276916471a05132a0a13021306120312063b832a831b782a6219671a4617460a3a163a0636052a63292b1b6917691b291a051502132606130213063b832a831b782a6219671a465a360a3a1636052a63292b1b6915021326061302130532063b832a882a6617465a36052a632b6917691b2515021326021305320612063b832a882a6617465a360a36052a632b691769132605320612063b8617465a360a36052b691769132605320612063b8617465a360a36052b6917691)) = box30336_0_gram18_run32 := by decide +kernel

private def box30336_0_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_0_gram18_run32.bind (run row30336Orientation.signs 32 0x1076617460a37083716380a260a26132a03276916471a05132a0a13021306120312063b832a831b782a6219671a4617460a3a163a0636052a63292b1b6917691b291a051502132606130213063b832a831b782a6219671a465a360a3a1636052a63292b1b6915021326061302130532063b832a882a6617465a36052a632b6917691b251502132602130))).map Grid.toRows)
private def box30336_0_gram18_run64 : Option (Grid 12) := box30336_0_gram18_run64Rows.map Grid.ofRows
private theorem box30336_0_gram18_run64_eq : (box30336_0_gram18_run32.bind (run row30336Orientation.signs 32 0x1076617460a37083716380a260a26132a03276916471a05132a0a13021306120312063b832a831b782a6219671a4617460a3a163a0636052a63292b1b6917691b291a051502132606130213063b832a831b782a6219671a465a360a3a1636052a63292b1b6915021326061302130532063b832a882a6617465a36052a632b6917691b251502132602130)) = box30336_0_gram18_run64 := by decide +kernel

private def box30336_0_gram18_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_0_gram18_run64.bind (run row30336Orientation.signs 32 0x1076617460a37083716380a260a26132a03276916471a05132a0a13021306120312063b832a831b782a6219671a4617460a3a163a0636052a63292b1b6917691b291a051502132606130))).map Grid.toRows)
private def box30336_0_gram18_run96 : Option (Grid 12) := box30336_0_gram18_run96Rows.map Grid.ofRows
private theorem box30336_0_gram18_run96_eq : (box30336_0_gram18_run64.bind (run row30336Orientation.signs 32 0x1076617460a37083716380a260a26132a03276916471a05132a0a13021306120312063b832a831b782a6219671a4617460a3a163a0636052a63292b1b6917691b291a051502132606130)) = box30336_0_gram18_run96 := by decide +kernel

private def box30336_0_gram18_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_0_gram18_run96.bind (run row30336Orientation.signs 5 0x1076617460a370837163))).map Grid.toRows)
private def box30336_0_gram18_run128 : Option (Grid 12) := box30336_0_gram18_run128Rows.map Grid.ofRows
private theorem box30336_0_gram18_run128_eq : (box30336_0_gram18_run96.bind (run row30336Orientation.signs 5 0x1076617460a370837163)) = box30336_0_gram18_run128 := by decide +kernel

private theorem box30336_0_gram18_run : box30336_0_gram16_right.bind (run row30336Orientation.signs 133 0x1076617460a37083716380a260a26132a03276916471a05132a0a13021306120312063b832a831b782a6219671a4617460a3a163a0636052a63292b1b6917691b291a051502132606130213063b832a831b782a6219671a465a360a3a1636052a63292b1b6915021326061302130532063b832a882a6617465a36052a632b6917691b2515021326021305320612063b832a882a6617465a360a36052a632b691769132605320612063b8617465a360a36052b691769132605320612063b8617465a360a36052b6917691612063b8617465a36032b6917691326053206120618460a381a26032a0515021213032a882a682a376a853b732a6a69475a8a3b731b7ba87a6876487b387a874) = box30336_0_gram18_run128 :=
  run_from_eq row30336Orientation.signs 32 101 0x1076617460a37083716380a260a26132a03276916471a05132a0a13021306120312063b832a831b782a6219671a4617460a3a163a0636052a63292b1b6917691b291a051502132606130213063b832a831b782a6219671a465a360a3a1636052a63292b1b6915021326061302130532063b832a882a6617465a36052a632b6917691b2515021326021305320612063b832a882a6617465a360a36052a632b691769132605320612063b8617465a360a36052b691769132605320612063b8617465a360a36052b6917691612063b8617465a36032b6917691326053206120618460a381a26032a0515021213032a882a682a376a853b732a6a69475a8a3b731b7ba87a6876487b387a874 box30336_0_gram18_run0_eq (run_from_eq row30336Orientation.signs 32 69 0x1076617460a37083716380a260a26132a03276916471a05132a0a13021306120312063b832a831b782a6219671a4617460a3a163a0636052a63292b1b6917691b291a051502132606130213063b832a831b782a6219671a465a360a3a1636052a63292b1b6915021326061302130532063b832a882a6617465a36052a632b6917691b2515021326021305320612063b832a882a6617465a360a36052a632b691769132605320612063b8617465a360a36052b691769132605320612063b8617465a360a36052b6917691 box30336_0_gram18_run32_eq (run_from_eq row30336Orientation.signs 32 37 0x1076617460a37083716380a260a26132a03276916471a05132a0a13021306120312063b832a831b782a6219671a4617460a3a163a0636052a63292b1b6917691b291a051502132606130213063b832a831b782a6219671a465a360a3a1636052a63292b1b6915021326061302130532063b832a882a6617465a36052a632b6917691b251502132602130 box30336_0_gram18_run64_eq (run_from_eq row30336Orientation.signs 32 5 0x1076617460a37083716380a260a26132a03276916471a05132a0a13021306120312063b832a831b782a6219671a4617460a3a163a0636052a63292b1b6917691b291a051502132606130 box30336_0_gram18_run96_eq (box30336_0_gram18_run128_eq))))

def box30336_0_gram18 : Tree 12 := .close 133 0x1076617460a37083716380a260a26132a03276916471a05132a0a13021306120312063b832a831b782a6219671a4617460a3a163a0636052a63292b1b6917691b291a051502132606130213063b832a831b782a6219671a465a360a3a1636052a63292b1b6915021326061302130532063b832a882a6617465a36052a632b6917691b2515021326021305320612063b832a882a6617465a360a36052a632b691769132605320612063b8617465a360a36052b691769132605320612063b8617465a360a36052b6917691612063b8617465a36032b6917691326053206120618460a381a26032a0515021213032a882a682a376a853b732a6a69475a8a3b731b7ba87a6876487b387a874
private theorem box30336_0_gram18_checked : box30336_0_gram18.checkToFrom row30336Orientation.signs (fun _ => false) box30336_0_gram16_right = true :=
  Tree.checkToFrom_close_eq box30336_0_gram18_run (by decide +kernel)

def box30336_0_gram16 : Tree 12 := .split 9 0xa19771a4a19771a4a19771a4a19771a4a974 7 8 (85065168438236) box30336_0_gram17 box30336_0_gram18
private theorem box30336_0_gram16_checked : box30336_0_gram16.checkToFrom row30336Orientation.signs (fun _ => false) box30336_0_gram14_right = true :=
  Tree.checkToFrom_split_eq box30336_0_gram16_run box30336_0_gram16_left_eq box30336_0_gram16_right_eq box30336_0_gram17_checked box30336_0_gram18_checked

def box30336_0_gram14 : Tree 12 := .split 2 0xa6876487 4 7 (-85065168438236) box30336_0_gram15 box30336_0_gram16
private theorem box30336_0_gram14_checked : box30336_0_gram14.checkToFrom row30336Orientation.signs (fun _ => false) box30336_0_gram12_right = true :=
  Tree.checkToFrom_split_eq box30336_0_gram14_run box30336_0_gram14_left_eq box30336_0_gram14_right_eq box30336_0_gram15_checked box30336_0_gram16_checked

def box30336_0_gram12 : Tree 12 := .split 4 0xa1b471b4ba94a974 7 8 (61246738316794) box30336_0_gram13 box30336_0_gram14
private theorem box30336_0_gram12_checked : box30336_0_gram12.checkToFrom row30336Orientation.signs (fun _ => false) box30336_0_gram11_left = true :=
  Tree.checkToFrom_split_eq box30336_0_gram12_run box30336_0_gram12_left_eq box30336_0_gram12_right_eq box30336_0_gram13_checked box30336_0_gram14_checked

private def box30336_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_0_gram11_right.bind (run row30336Orientation.signs 13 0x74a9a97474a943b7a97474a9a97474a9a97474a9ba947194a974))).map Grid.toRows)
private def box30336_0_gram19_run0 : Option (Grid 12) := box30336_0_gram19_run0Rows.map Grid.ofRows
private theorem box30336_0_gram19_run0_eq : (box30336_0_gram11_right.bind (run row30336Orientation.signs 13 0x74a9a97474a943b7a97474a9a97474a9a97474a9ba947194a974)) = box30336_0_gram19_run0 := by decide +kernel

private theorem box30336_0_gram19_run : box30336_0_gram11_right.bind (run row30336Orientation.signs 13 0x74a9a97474a943b7a97474a9a97474a9a97474a9ba947194a974) = box30336_0_gram19_run0 :=
  box30336_0_gram19_run0_eq

private def box30336_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_0_gram19_run0 0 0 7 8 (61246738316794) false).map Grid.toRows)
private def box30336_0_gram19_left : Option (Grid 12) := box30336_0_gram19_leftRows.map Grid.ofRows
private theorem box30336_0_gram19_left_eq : splitChild? row30336Orientation.signs box30336_0_gram19_run0 0 0 7 8 (61246738316794) false = box30336_0_gram19_left := by decide +kernel

private def box30336_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_0_gram19_run0 0 0 7 8 (61246738316794) true).map Grid.toRows)
private def box30336_0_gram19_right : Option (Grid 12) := box30336_0_gram19_rightRows.map Grid.ofRows
private theorem box30336_0_gram19_right_eq : splitChild? row30336Orientation.signs box30336_0_gram19_run0 0 0 7 8 (61246738316794) true = box30336_0_gram19_right := by decide +kernel

private def box30336_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_0_gram19_left.bind (run row30336Orientation.signs 16 0x321031b832a821a882969874817487b392a393a8a3b798a7b38771b4ba74a874))).map Grid.toRows)
private def box30336_0_gram20_run0 : Option (Grid 12) := box30336_0_gram20_run0Rows.map Grid.ofRows
private theorem box30336_0_gram20_run0_eq : (box30336_0_gram19_left.bind (run row30336Orientation.signs 16 0x321031b832a821a882969874817487b392a393a8a3b798a7b38771b4ba74a874)) = box30336_0_gram20_run0 := by decide +kernel

private theorem box30336_0_gram20_run : box30336_0_gram19_left.bind (run row30336Orientation.signs 16 0x321031b832a821a882969874817487b392a393a8a3b798a7b38771b4ba74a874) = box30336_0_gram20_run0 :=
  box30336_0_gram20_run0_eq

def box30336_0_gram20 : Tree 12 := .close 16 0x321031b832a821a882969874817487b392a393a8a3b798a7b38771b4ba74a874
private theorem box30336_0_gram20_checked : box30336_0_gram20.checkToFrom row30336Orientation.signs (fun _ => false) box30336_0_gram19_left = true :=
  Tree.checkToFrom_close_eq box30336_0_gram20_run (by decide +kernel)

private def box30336_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_0_gram19_right.bind (run row30336Orientation.signs 32 0x32919371932121303120321031b993a832a821a8a3b7b9a782969286b1a5a894ba749874817492a374a993a832a8a3b7a197829671b4a894ba74a974987492a374a9a3b798a7b387ba74a974a8749374))).map Grid.toRows)
private def box30336_0_gram21_run0 : Option (Grid 12) := box30336_0_gram21_run0Rows.map Grid.ofRows
private theorem box30336_0_gram21_run0_eq : (box30336_0_gram19_right.bind (run row30336Orientation.signs 32 0x32919371932121303120321031b993a832a821a8a3b7b9a782969286b1a5a894ba749874817492a374a993a832a8a3b7a197829671b4a894ba74a974987492a374a9a3b798a7b387ba74a974a8749374)) = box30336_0_gram21_run0 := by decide +kernel

private def box30336_0_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_0_gram21_run0.bind (run row30336Orientation.signs 8 0x32919371932121303120321031b993a8))).map Grid.toRows)
private def box30336_0_gram21_run32 : Option (Grid 12) := box30336_0_gram21_run32Rows.map Grid.ofRows
private theorem box30336_0_gram21_run32_eq : (box30336_0_gram21_run0.bind (run row30336Orientation.signs 8 0x32919371932121303120321031b993a8)) = box30336_0_gram21_run32 := by decide +kernel

private theorem box30336_0_gram21_run : box30336_0_gram19_right.bind (run row30336Orientation.signs 40 0x32919371932121303120321031b993a832a821a8a3b7b9a782969286b1a5a894ba749874817492a374a993a832a8a3b7a197829671b4a894ba74a974987492a374a9a3b798a7b387ba74a974a8749374) = box30336_0_gram21_run32 :=
  run_from_eq row30336Orientation.signs 32 8 0x32919371932121303120321031b993a832a821a8a3b7b9a782969286b1a5a894ba749874817492a374a993a832a8a3b7a197829671b4a894ba74a974987492a374a9a3b798a7b387ba74a974a8749374 box30336_0_gram21_run0_eq (box30336_0_gram21_run32_eq)

def box30336_0_gram21 : Tree 12 := .close 40 0x32919371932121303120321031b993a832a821a8a3b7b9a782969286b1a5a894ba749874817492a374a993a832a8a3b7a197829671b4a894ba74a974987492a374a9a3b798a7b387ba74a974a8749374
private theorem box30336_0_gram21_checked : box30336_0_gram21.checkToFrom row30336Orientation.signs (fun _ => false) box30336_0_gram19_right = true :=
  Tree.checkToFrom_close_eq box30336_0_gram21_run (by decide +kernel)

def box30336_0_gram19 : Tree 12 := .split 13 0x74a9a97474a943b7a97474a9a97474a9a97474a9ba947194a974 7 8 (61246738316794) box30336_0_gram20 box30336_0_gram21
private theorem box30336_0_gram19_checked : box30336_0_gram19.checkToFrom row30336Orientation.signs (fun _ => false) box30336_0_gram11_right = true :=
  Tree.checkToFrom_split_eq box30336_0_gram19_run box30336_0_gram19_left_eq box30336_0_gram19_right_eq box30336_0_gram20_checked box30336_0_gram21_checked

def box30336_0_gram11 : Tree 12 := .split 1 0xb387 4 7 (-61246738316794) box30336_0_gram12 box30336_0_gram19
private theorem box30336_0_gram11_checked : box30336_0_gram11.checkToFrom row30336Orientation.signs (fun _ => false) box30336_0_gram10_left = true :=
  Tree.checkToFrom_split_eq box30336_0_gram11_run box30336_0_gram11_left_eq box30336_0_gram11_right_eq box30336_0_gram12_checked box30336_0_gram19_checked

private def box30336_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_0_gram10_right.bind (run row30336Orientation.signs 1 0x75a8))).map Grid.toRows)
private def box30336_0_gram22_run0 : Option (Grid 12) := box30336_0_gram22_run0Rows.map Grid.ofRows
private theorem box30336_0_gram22_run0_eq : (box30336_0_gram10_right.bind (run row30336Orientation.signs 1 0x75a8)) = box30336_0_gram22_run0 := by decide +kernel

private theorem box30336_0_gram22_run : box30336_0_gram10_right.bind (run row30336Orientation.signs 1 0x75a8) = box30336_0_gram22_run0 :=
  box30336_0_gram22_run0_eq

private def box30336_0_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_0_gram22_run0 0 0 4 7 (-61246738316794) false).map Grid.toRows)
private def box30336_0_gram22_left : Option (Grid 12) := box30336_0_gram22_leftRows.map Grid.ofRows
private theorem box30336_0_gram22_left_eq : splitChild? row30336Orientation.signs box30336_0_gram22_run0 0 0 4 7 (-61246738316794) false = box30336_0_gram22_left := by decide +kernel

private def box30336_0_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_0_gram22_run0 0 0 4 7 (-61246738316794) true).map Grid.toRows)
private def box30336_0_gram22_right : Option (Grid 12) := box30336_0_gram22_rightRows.map Grid.ofRows
private theorem box30336_0_gram22_right_eq : splitChild? row30336Orientation.signs box30336_0_gram22_run0 0 0 4 7 (-61246738316794) true = box30336_0_gram22_right := by decide +kernel

private def box30336_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_0_gram22_left.bind (run row30336Orientation.signs 9 0x71a4a19771a4a6946487a1b471b4ba94a974))).map Grid.toRows)
private def box30336_0_gram23_run0 : Option (Grid 12) := box30336_0_gram23_run0Rows.map Grid.ofRows
private theorem box30336_0_gram23_run0_eq : (box30336_0_gram22_left.bind (run row30336Orientation.signs 9 0x71a4a19771a4a6946487a1b471b4ba94a974)) = box30336_0_gram23_run0 := by decide +kernel

private theorem box30336_0_gram23_run : box30336_0_gram22_left.bind (run row30336Orientation.signs 9 0x71a4a19771a4a6946487a1b471b4ba94a974) = box30336_0_gram23_run0 :=
  box30336_0_gram23_run0_eq

private def box30336_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_0_gram23_run0 0 0 7 8 (143181375590557) false).map Grid.toRows)
private def box30336_0_gram23_left : Option (Grid 12) := box30336_0_gram23_leftRows.map Grid.ofRows
private theorem box30336_0_gram23_left_eq : splitChild? row30336Orientation.signs box30336_0_gram23_run0 0 0 7 8 (143181375590557) false = box30336_0_gram23_left := by decide +kernel

private def box30336_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_0_gram23_run0 0 0 7 8 (143181375590557) true).map Grid.toRows)
private def box30336_0_gram23_right : Option (Grid 12) := box30336_0_gram23_rightRows.map Grid.ofRows
private theorem box30336_0_gram23_right_eq : splitChild? row30336Orientation.signs box30336_0_gram23_run0 0 0 7 8 (143181375590557) true = box30336_0_gram23_right := by decide +kernel

private def box30336_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_0_gram23_left.bind (run row30336Orientation.signs 11 0x326060325021213032a882a676a853b731b7a687b387))).map Grid.toRows)
private def box30336_0_gram24_run0 : Option (Grid 12) := box30336_0_gram24_run0Rows.map Grid.ofRows
private theorem box30336_0_gram24_run0_eq : (box30336_0_gram23_left.bind (run row30336Orientation.signs 11 0x326060325021213032a882a676a853b731b7a687b387)) = box30336_0_gram24_run0 := by decide +kernel

private theorem box30336_0_gram24_run : box30336_0_gram23_left.bind (run row30336Orientation.signs 11 0x326060325021213032a882a676a853b731b7a687b387) = box30336_0_gram24_run0 :=
  box30336_0_gram24_run0_eq

private def box30336_0_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_0_gram24_run0 0 0 4 7 (-85065168438236) false).map Grid.toRows)
private def box30336_0_gram24_left : Option (Grid 12) := box30336_0_gram24_leftRows.map Grid.ofRows
private theorem box30336_0_gram24_left_eq : splitChild? row30336Orientation.signs box30336_0_gram24_run0 0 0 4 7 (-85065168438236) false = box30336_0_gram24_left := by decide +kernel

private def box30336_0_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_0_gram24_run0 0 0 4 7 (-85065168438236) true).map Grid.toRows)
private def box30336_0_gram24_right : Option (Grid 12) := box30336_0_gram24_rightRows.map Grid.ofRows
private theorem box30336_0_gram24_right_eq : splitChild? row30336Orientation.signs box30336_0_gram24_run0 0 0 4 7 (-85065168438236) true = box30336_0_gram24_right := by decide +kernel

private def box30336_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_0_gram24_left.bind (run row30336Orientation.signs 22 0x10767694618460a3708381a280a260a2a0515021213032a8a3b731b7a197648782a671b471a4a694ba74a974))).map Grid.toRows)
private def box30336_0_gram25_run0 : Option (Grid 12) := box30336_0_gram25_run0Rows.map Grid.ofRows
private theorem box30336_0_gram25_run0_eq : (box30336_0_gram24_left.bind (run row30336Orientation.signs 22 0x10767694618460a3708381a280a260a2a0515021213032a8a3b731b7a197648782a671b471a4a694ba74a974)) = box30336_0_gram25_run0 := by decide +kernel

private theorem box30336_0_gram25_run : box30336_0_gram24_left.bind (run row30336Orientation.signs 22 0x10767694618460a3708381a280a260a2a0515021213032a8a3b731b7a197648782a671b471a4a694ba74a974) = box30336_0_gram25_run0 :=
  box30336_0_gram25_run0_eq

def box30336_0_gram25 : Tree 12 := .close 22 0x10767694618460a3708381a280a260a2a0515021213032a8a3b731b7a197648782a671b471a4a694ba74a974
private theorem box30336_0_gram25_checked : box30336_0_gram25.checkToFrom row30336Orientation.signs (fun _ => false) box30336_0_gram24_left = true :=
  Tree.checkToFrom_close_eq box30336_0_gram25_run (by decide +kernel)

private def box30336_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_0_gram24_right.bind (run row30336Orientation.signs 31 0x761060a770a66174708380a260a2a632a03232a0a0636052a0515021213032a8a3b731b7a19771a46184ba7465a381a2532032a8a3b7a19771a4ba94a974))).map Grid.toRows)
private def box30336_0_gram26_run0 : Option (Grid 12) := box30336_0_gram26_run0Rows.map Grid.ofRows
private theorem box30336_0_gram26_run0_eq : (box30336_0_gram24_right.bind (run row30336Orientation.signs 31 0x761060a770a66174708380a260a2a632a03232a0a0636052a0515021213032a8a3b731b7a19771a46184ba7465a381a2532032a8a3b7a19771a4ba94a974)) = box30336_0_gram26_run0 := by decide +kernel

private theorem box30336_0_gram26_run : box30336_0_gram24_right.bind (run row30336Orientation.signs 31 0x761060a770a66174708380a260a2a632a03232a0a0636052a0515021213032a8a3b731b7a19771a46184ba7465a381a2532032a8a3b7a19771a4ba94a974) = box30336_0_gram26_run0 :=
  box30336_0_gram26_run0_eq

def box30336_0_gram26 : Tree 12 := .close 31 0x761060a770a66174708380a260a2a632a03232a0a0636052a0515021213032a8a3b731b7a19771a46184ba7465a381a2532032a8a3b7a19771a4ba94a974
private theorem box30336_0_gram26_checked : box30336_0_gram26.checkToFrom row30336Orientation.signs (fun _ => false) box30336_0_gram24_right = true :=
  Tree.checkToFrom_close_eq box30336_0_gram26_run (by decide +kernel)

def box30336_0_gram24 : Tree 12 := .split 11 0x326060325021213032a882a676a853b731b7a687b387 4 7 (-85065168438236) box30336_0_gram25 box30336_0_gram26
private theorem box30336_0_gram24_checked : box30336_0_gram24.checkToFrom row30336Orientation.signs (fun _ => false) box30336_0_gram23_left = true :=
  Tree.checkToFrom_split_eq box30336_0_gram24_run box30336_0_gram24_left_eq box30336_0_gram24_right_eq box30336_0_gram25_checked box30336_0_gram26_checked

private def box30336_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_0_gram23_right.bind (run row30336Orientation.signs 1 0x6487))).map Grid.toRows)
private def box30336_0_gram27_run0 : Option (Grid 12) := box30336_0_gram27_run0Rows.map Grid.ofRows
private theorem box30336_0_gram27_run0_eq : (box30336_0_gram23_right.bind (run row30336Orientation.signs 1 0x6487)) = box30336_0_gram27_run0 := by decide +kernel

private theorem box30336_0_gram27_run : box30336_0_gram23_right.bind (run row30336Orientation.signs 1 0x6487) = box30336_0_gram27_run0 :=
  box30336_0_gram27_run0_eq

def box30336_0_gram27 : Tree 12 := .close 1 0x6487
private theorem box30336_0_gram27_checked : box30336_0_gram27.checkToFrom row30336Orientation.signs (fun _ => false) box30336_0_gram23_right = true :=
  Tree.checkToFrom_close_eq box30336_0_gram27_run (by decide +kernel)

def box30336_0_gram23 : Tree 12 := .split 9 0x71a4a19771a4a6946487a1b471b4ba94a974 7 8 (143181375590557) box30336_0_gram24 box30336_0_gram27
private theorem box30336_0_gram23_checked : box30336_0_gram23.checkToFrom row30336Orientation.signs (fun _ => false) box30336_0_gram22_left = true :=
  Tree.checkToFrom_split_eq box30336_0_gram23_run box30336_0_gram23_left_eq box30336_0_gram23_right_eq box30336_0_gram24_checked box30336_0_gram27_checked

private def box30336_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_0_gram22_right.bind (run row30336Orientation.signs 19 0x74a9a97474a96498a97474a9a974987474a9a97474a9a97474a9a974817474a9ba947194a974))).map Grid.toRows)
private def box30336_0_gram28_run0 : Option (Grid 12) := box30336_0_gram28_run0Rows.map Grid.ofRows
private theorem box30336_0_gram28_run0_eq : (box30336_0_gram22_right.bind (run row30336Orientation.signs 19 0x74a9a97474a96498a97474a9a974987474a9a97474a9a97474a9a974817474a9ba947194a974)) = box30336_0_gram28_run0 := by decide +kernel

private theorem box30336_0_gram28_run : box30336_0_gram22_right.bind (run row30336Orientation.signs 19 0x74a9a97474a96498a97474a9a974987474a9a97474a9a97474a9a974817474a9ba947194a974) = box30336_0_gram28_run0 :=
  box30336_0_gram28_run0_eq

private def box30336_0_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_0_gram28_run0 0 0 7 8 (143384480513388) false).map Grid.toRows)
private def box30336_0_gram28_left : Option (Grid 12) := box30336_0_gram28_leftRows.map Grid.ofRows
private theorem box30336_0_gram28_left_eq : splitChild? row30336Orientation.signs box30336_0_gram28_run0 0 0 7 8 (143384480513388) false = box30336_0_gram28_left := by decide +kernel

private def box30336_0_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_0_gram28_run0 0 0 7 8 (143384480513388) true).map Grid.toRows)
private def box30336_0_gram28_right : Option (Grid 12) := box30336_0_gram28_rightRows.map Grid.ofRows
private theorem box30336_0_gram28_right_eq : splitChild? row30336Orientation.signs box30336_0_gram28_run0 0 0 7 8 (143384480513388) true = box30336_0_gram28_right := by decide +kernel

private def box30336_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_0_gram28_left.bind (run row30336Orientation.signs 32 0x63212130632061203120321032a860a831b782a62196a2b5b1a56184617480a381a2603292b1b291a0515021213032a8a3b731b7b9a7a197b38782a671b4a69476946184ba74))).map Grid.toRows)
private def box30336_0_gram29_run0 : Option (Grid 12) := box30336_0_gram29_run0Rows.map Grid.ofRows
private theorem box30336_0_gram29_run0_eq : (box30336_0_gram28_left.bind (run row30336Orientation.signs 32 0x63212130632061203120321032a860a831b782a62196a2b5b1a56184617480a381a2603292b1b291a0515021213032a8a3b731b7b9a7a197b38782a671b4a69476946184ba74)) = box30336_0_gram29_run0 := by decide +kernel

private def box30336_0_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_0_gram29_run0.bind (run row30336Orientation.signs 3 0x632121306320))).map Grid.toRows)
private def box30336_0_gram29_run32 : Option (Grid 12) := box30336_0_gram29_run32Rows.map Grid.ofRows
private theorem box30336_0_gram29_run32_eq : (box30336_0_gram29_run0.bind (run row30336Orientation.signs 3 0x632121306320)) = box30336_0_gram29_run32 := by decide +kernel

private theorem box30336_0_gram29_run : box30336_0_gram28_left.bind (run row30336Orientation.signs 35 0x63212130632061203120321032a860a831b782a62196a2b5b1a56184617480a381a2603292b1b291a0515021213032a8a3b731b7b9a7a197b38782a671b4a69476946184ba74) = box30336_0_gram29_run32 :=
  run_from_eq row30336Orientation.signs 32 3 0x63212130632061203120321032a860a831b782a62196a2b5b1a56184617480a381a2603292b1b291a0515021213032a8a3b731b7b9a7a197b38782a671b4a69476946184ba74 box30336_0_gram29_run0_eq (box30336_0_gram29_run32_eq)

def box30336_0_gram29 : Tree 12 := .close 35 0x63212130632061203120321032a860a831b782a62196a2b5b1a56184617480a381a2603292b1b291a0515021213032a8a3b731b7b9a7a197b38782a671b4a69476946184ba74
private theorem box30336_0_gram29_checked : box30336_0_gram29.checkToFrom row30336Orientation.signs (fun _ => false) box30336_0_gram28_left = true :=
  Tree.checkToFrom_close_eq box30336_0_gram29_run (by decide +kernel)

private def box30336_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_0_gram28_right.bind (run row30336Orientation.signs 2 0x94767684))).map Grid.toRows)
private def box30336_0_gram30_run0 : Option (Grid 12) := box30336_0_gram30_run0Rows.map Grid.ofRows
private theorem box30336_0_gram30_run0_eq : (box30336_0_gram28_right.bind (run row30336Orientation.signs 2 0x94767684)) = box30336_0_gram30_run0 := by decide +kernel

private theorem box30336_0_gram30_run : box30336_0_gram28_right.bind (run row30336Orientation.signs 2 0x94767684) = box30336_0_gram30_run0 :=
  box30336_0_gram30_run0_eq

def box30336_0_gram30 : Tree 12 := .close 2 0x94767684
private theorem box30336_0_gram30_checked : box30336_0_gram30.checkToFrom row30336Orientation.signs (fun _ => false) box30336_0_gram28_right = true :=
  Tree.checkToFrom_close_eq box30336_0_gram30_run (by decide +kernel)

def box30336_0_gram28 : Tree 12 := .split 19 0x74a9a97474a96498a97474a9a974987474a9a97474a9a97474a9a974817474a9ba947194a974 7 8 (143384480513388) box30336_0_gram29 box30336_0_gram30
private theorem box30336_0_gram28_checked : box30336_0_gram28.checkToFrom row30336Orientation.signs (fun _ => false) box30336_0_gram22_right = true :=
  Tree.checkToFrom_split_eq box30336_0_gram28_run box30336_0_gram28_left_eq box30336_0_gram28_right_eq box30336_0_gram29_checked box30336_0_gram30_checked

def box30336_0_gram22 : Tree 12 := .split 1 0x75a8 4 7 (-61246738316794) box30336_0_gram23 box30336_0_gram28
private theorem box30336_0_gram22_checked : box30336_0_gram22.checkToFrom row30336Orientation.signs (fun _ => false) box30336_0_gram10_right = true :=
  Tree.checkToFrom_split_eq box30336_0_gram22_run box30336_0_gram22_left_eq box30336_0_gram22_right_eq box30336_0_gram23_checked box30336_0_gram28_checked

def box30336_0_gram10 : Tree 12 := .split 0 0x0 7 8 (108883598559678) box30336_0_gram11 box30336_0_gram22
private theorem box30336_0_gram10_checked : box30336_0_gram10.checkToFrom row30336Orientation.signs (fun _ => false) box30336_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box30336_0_gram10_run box30336_0_gram10_left_eq box30336_0_gram10_right_eq box30336_0_gram11_checked box30336_0_gram22_checked

def box30336_0_gram0 : Tree 12 := .split 4 0x3260603282a37263 4 7 (-108883598559678) box30336_0_gram1 box30336_0_gram10
private theorem box30336_0_gram0_checked : box30336_0_gram0.checkToFrom row30336Orientation.signs (fun _ => false) box30336_0_start = true :=
  Tree.checkToFrom_split_eq box30336_0_gram0_run box30336_0_gram0_left_eq box30336_0_gram0_right_eq box30336_0_gram1_checked box30336_0_gram10_checked

def box30336_0 : CoherenceTree 12 := .box box30336_0_gram0

theorem box30336_0_checked : box30336_0.withAngles row30336Pattern row30336Orientation.signs row30336Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30336Pattern) (s := row30336Orientation.signs) (cuts := row30336Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box30336_0_gram0)
    box30336_0_start_eq box30336_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
