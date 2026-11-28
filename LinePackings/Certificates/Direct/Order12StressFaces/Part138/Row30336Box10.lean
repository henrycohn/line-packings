module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30336 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30336_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30336Pattern row30336Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box30336_10_start : Option (Grid 12) := box30336_10_startRows.map Grid.ofRows
private theorem box30336_10_start_eq : (some (angleStart row30336Pattern row30336Cuts (207482242207841, 207851678114774))) = box30336_10_start := by decide +kernel

private def box30336_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_10_start.bind (run row30336Orientation.signs 3 0x53a882a37263))).map Grid.toRows)
private def box30336_10_gram0_run0 : Option (Grid 12) := box30336_10_gram0_run0Rows.map Grid.ofRows
private theorem box30336_10_gram0_run0_eq : (box30336_10_start.bind (run row30336Orientation.signs 3 0x53a882a37263)) = box30336_10_gram0_run0 := by decide +kernel

private theorem box30336_10_gram0_run : box30336_10_start.bind (run row30336Orientation.signs 3 0x53a882a37263) = box30336_10_gram0_run0 :=
  box30336_10_gram0_run0_eq

private def box30336_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_10_gram0_run0 0 0 4 7 (-114965182942013) false).map Grid.toRows)
private def box30336_10_gram0_left : Option (Grid 12) := box30336_10_gram0_leftRows.map Grid.ofRows
private theorem box30336_10_gram0_left_eq : splitChild? row30336Orientation.signs box30336_10_gram0_run0 0 0 4 7 (-114965182942013) false = box30336_10_gram0_left := by decide +kernel

private def box30336_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_10_gram0_run0 0 0 4 7 (-114965182942013) true).map Grid.toRows)
private def box30336_10_gram0_right : Option (Grid 12) := box30336_10_gram0_rightRows.map Grid.ofRows
private theorem box30336_10_gram0_right_eq : splitChild? row30336Orientation.signs box30336_10_gram0_run0 0 0 4 7 (-114965182942013) true = box30336_10_gram0_right := by decide +kernel

private def box30336_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_10_gram0_left.bind (run row30336Orientation.signs 4 0x75b471b487a4b374))).map Grid.toRows)
private def box30336_10_gram1_run0 : Option (Grid 12) := box30336_10_gram1_run0Rows.map Grid.ofRows
private theorem box30336_10_gram1_run0_eq : (box30336_10_gram0_left.bind (run row30336Orientation.signs 4 0x75b471b487a4b374)) = box30336_10_gram1_run0 := by decide +kernel

private theorem box30336_10_gram1_run : box30336_10_gram0_left.bind (run row30336Orientation.signs 4 0x75b471b487a4b374) = box30336_10_gram1_run0 :=
  box30336_10_gram1_run0_eq

private def box30336_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_10_gram1_run0 0 0 7 8 (81916699738507) false).map Grid.toRows)
private def box30336_10_gram1_left : Option (Grid 12) := box30336_10_gram1_leftRows.map Grid.ofRows
private theorem box30336_10_gram1_left_eq : splitChild? row30336Orientation.signs box30336_10_gram1_run0 0 0 7 8 (81916699738507) false = box30336_10_gram1_left := by decide +kernel

private def box30336_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_10_gram1_run0 0 0 7 8 (81916699738507) true).map Grid.toRows)
private def box30336_10_gram1_right : Option (Grid 12) := box30336_10_gram1_rightRows.map Grid.ofRows
private theorem box30336_10_gram1_right_eq : splitChild? row30336Orientation.signs box30336_10_gram1_run0 0 0 7 8 (81916699738507) true = box30336_10_gram1_right := by decide +kernel

private def box30336_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_10_gram1_left.bind (run row30336Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box30336_10_gram2_run0 : Option (Grid 12) := box30336_10_gram2_run0Rows.map Grid.ofRows
private theorem box30336_10_gram2_run0_eq : (box30336_10_gram1_left.bind (run row30336Orientation.signs 1 0xa1b4)) = box30336_10_gram2_run0 := by decide +kernel

private theorem box30336_10_gram2_run : box30336_10_gram1_left.bind (run row30336Orientation.signs 1 0xa1b4) = box30336_10_gram2_run0 :=
  box30336_10_gram2_run0_eq

private def box30336_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_10_gram2_run0 0 0 4 7 (-160244914980894) false).map Grid.toRows)
private def box30336_10_gram2_left : Option (Grid 12) := box30336_10_gram2_leftRows.map Grid.ofRows
private theorem box30336_10_gram2_left_eq : splitChild? row30336Orientation.signs box30336_10_gram2_run0 0 0 4 7 (-160244914980894) false = box30336_10_gram2_left := by decide +kernel

private def box30336_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_10_gram2_run0 0 0 4 7 (-160244914980894) true).map Grid.toRows)
private def box30336_10_gram2_right : Option (Grid 12) := box30336_10_gram2_rightRows.map Grid.ofRows
private theorem box30336_10_gram2_right_eq : splitChild? row30336Orientation.signs box30336_10_gram2_run0 0 0 4 7 (-160244914980894) true = box30336_10_gram2_right := by decide +kernel

private def box30336_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_10_gram2_left.bind (run row30336Orientation.signs 1 0xb374))).map Grid.toRows)
private def box30336_10_gram3_run0 : Option (Grid 12) := box30336_10_gram3_run0Rows.map Grid.ofRows
private theorem box30336_10_gram3_run0_eq : (box30336_10_gram2_left.bind (run row30336Orientation.signs 1 0xb374)) = box30336_10_gram3_run0 := by decide +kernel

private theorem box30336_10_gram3_run : box30336_10_gram2_left.bind (run row30336Orientation.signs 1 0xb374) = box30336_10_gram3_run0 :=
  box30336_10_gram3_run0_eq

def box30336_10_gram3 : Tree 12 := .close 1 0xb374
private theorem box30336_10_gram3_checked : box30336_10_gram3.checkToFrom row30336Orientation.signs (fun _ => false) box30336_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box30336_10_gram3_run (by decide +kernel)

private def box30336_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_10_gram2_right.bind (run row30336Orientation.signs 19 0x74a575b475a4547154a775b475a471a474b1547154a775b471a474b1547171a4a19771a4a974))).map Grid.toRows)
private def box30336_10_gram4_run0 : Option (Grid 12) := box30336_10_gram4_run0Rows.map Grid.ofRows
private theorem box30336_10_gram4_run0_eq : (box30336_10_gram2_right.bind (run row30336Orientation.signs 19 0x74a575b475a4547154a775b475a471a474b1547154a775b471a474b1547171a4a19771a4a974)) = box30336_10_gram4_run0 := by decide +kernel

private theorem box30336_10_gram4_run : box30336_10_gram2_right.bind (run row30336Orientation.signs 19 0x74a575b475a4547154a775b475a471a474b1547154a775b471a474b1547171a4a19771a4a974) = box30336_10_gram4_run0 :=
  box30336_10_gram4_run0_eq

def box30336_10_gram4 : Tree 12 := .close 19 0x74a575b475a4547154a775b475a471a474b1547154a775b471a474b1547171a4a19771a4a974
private theorem box30336_10_gram4_checked : box30336_10_gram4.checkToFrom row30336Orientation.signs (fun _ => false) box30336_10_gram2_right = true :=
  Tree.checkToFrom_close_eq box30336_10_gram4_run (by decide +kernel)

def box30336_10_gram2 : Tree 12 := .split 1 0xa1b4 4 7 (-160244914980894) box30336_10_gram3 box30336_10_gram4
private theorem box30336_10_gram2_checked : box30336_10_gram2.checkToFrom row30336Orientation.signs (fun _ => false) box30336_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box30336_10_gram2_run box30336_10_gram2_left_eq box30336_10_gram2_right_eq box30336_10_gram3_checked box30336_10_gram4_checked

private def box30336_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_10_gram1_right.bind (run row30336Orientation.signs 32 0x432121303120321031b732a64296217672a471a4a6946184a974b1747283726374b17691321063b892a831b7438782a632a64296219687b491b481b471b491a471a4b694a6946184a974b174a174817474b1b971b671b47192a882a681b471a4a6946184a9749874817474b1a19771a4a19771a4a198986474a8a987a6876487))).map Grid.toRows)
private def box30336_10_gram5_run0 : Option (Grid 12) := box30336_10_gram5_run0Rows.map Grid.ofRows
private theorem box30336_10_gram5_run0_eq : (box30336_10_gram1_right.bind (run row30336Orientation.signs 32 0x432121303120321031b732a64296217672a471a4a6946184a974b1747283726374b17691321063b892a831b7438782a632a64296219687b491b481b471b491a471a4b694a6946184a974b174a174817474b1b971b671b47192a882a681b471a4a6946184a9749874817474b1a19771a4a19771a4a198986474a8a987a6876487)) = box30336_10_gram5_run0 := by decide +kernel

private def box30336_10_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_10_gram5_run0.bind (run row30336Orientation.signs 32 0x432121303120321031b732a64296217672a471a4a6946184a974b1747283726374b17691321063b892a831b7438782a632a64296219687b491b481b471b491a4))).map Grid.toRows)
private def box30336_10_gram5_run32 : Option (Grid 12) := box30336_10_gram5_run32Rows.map Grid.ofRows
private theorem box30336_10_gram5_run32_eq : (box30336_10_gram5_run0.bind (run row30336Orientation.signs 32 0x432121303120321031b732a64296217672a471a4a6946184a974b1747283726374b17691321063b892a831b7438782a632a64296219687b491b481b471b491a4)) = box30336_10_gram5_run32 := by decide +kernel

private theorem box30336_10_gram5_run : box30336_10_gram1_right.bind (run row30336Orientation.signs 64 0x432121303120321031b732a64296217672a471a4a6946184a974b1747283726374b17691321063b892a831b7438782a632a64296219687b491b481b471b491a471a4b694a6946184a974b174a174817474b1b971b671b47192a882a681b471a4a6946184a9749874817474b1a19771a4a19771a4a198986474a8a987a6876487) = box30336_10_gram5_run32 :=
  run_from_eq row30336Orientation.signs 32 32 0x432121303120321031b732a64296217672a471a4a6946184a974b1747283726374b17691321063b892a831b7438782a632a64296219687b491b481b471b491a471a4b694a6946184a974b174a174817474b1b971b671b47192a882a681b471a4a6946184a9749874817474b1a19771a4a19771a4a198986474a8a987a6876487 box30336_10_gram5_run0_eq (box30336_10_gram5_run32_eq)

def box30336_10_gram5 : Tree 12 := .close 64 0x432121303120321031b732a64296217672a471a4a6946184a974b1747283726374b17691321063b892a831b7438782a632a64296219687b491b481b471b491a471a4b694a6946184a974b174a174817474b1b971b671b47192a882a681b471a4a6946184a9749874817474b1a19771a4a19771a4a198986474a8a987a6876487
private theorem box30336_10_gram5_checked : box30336_10_gram5.checkToFrom row30336Orientation.signs (fun _ => false) box30336_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box30336_10_gram5_run (by decide +kernel)

def box30336_10_gram1 : Tree 12 := .split 4 0x75b471b487a4b374 7 8 (81916699738507) box30336_10_gram2 box30336_10_gram5
private theorem box30336_10_gram1_checked : box30336_10_gram1.checkToFrom row30336Orientation.signs (fun _ => false) box30336_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box30336_10_gram1_run box30336_10_gram1_left_eq box30336_10_gram1_right_eq box30336_10_gram2_checked box30336_10_gram5_checked

private def box30336_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_10_gram0_right.bind (run row30336Orientation.signs 2 0x7194a974))).map Grid.toRows)
private def box30336_10_gram6_run0 : Option (Grid 12) := box30336_10_gram6_run0Rows.map Grid.ofRows
private theorem box30336_10_gram6_run0_eq : (box30336_10_gram0_right.bind (run row30336Orientation.signs 2 0x7194a974)) = box30336_10_gram6_run0 := by decide +kernel

private theorem box30336_10_gram6_run : box30336_10_gram0_right.bind (run row30336Orientation.signs 2 0x7194a974) = box30336_10_gram6_run0 :=
  box30336_10_gram6_run0_eq

private def box30336_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_10_gram6_run0 0 0 7 8 (114965182942012) false).map Grid.toRows)
private def box30336_10_gram6_left : Option (Grid 12) := box30336_10_gram6_leftRows.map Grid.ofRows
private theorem box30336_10_gram6_left_eq : splitChild? row30336Orientation.signs box30336_10_gram6_run0 0 0 7 8 (114965182942012) false = box30336_10_gram6_left := by decide +kernel

private def box30336_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_10_gram6_run0 0 0 7 8 (114965182942012) true).map Grid.toRows)
private def box30336_10_gram6_right : Option (Grid 12) := box30336_10_gram6_rightRows.map Grid.ofRows
private theorem box30336_10_gram6_right_eq : splitChild? row30336Orientation.signs box30336_10_gram6_run0 0 0 7 8 (114965182942012) true = box30336_10_gram6_right := by decide +kernel

private theorem box30336_10_gram7_run : box30336_10_gram6_left.bind (run row30336Orientation.signs 0 0x0) = box30336_10_gram6_left :=
  run_from_zero row30336Orientation.signs 0 box30336_10_gram6_left

private def box30336_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_10_gram6_left 0 0 4 7 (-69685450903132) false).map Grid.toRows)
private def box30336_10_gram7_left : Option (Grid 12) := box30336_10_gram7_leftRows.map Grid.ofRows
private theorem box30336_10_gram7_left_eq : splitChild? row30336Orientation.signs box30336_10_gram6_left 0 0 4 7 (-69685450903132) false = box30336_10_gram7_left := by decide +kernel

private def box30336_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_10_gram6_left 0 0 4 7 (-69685450903132) true).map Grid.toRows)
private def box30336_10_gram7_right : Option (Grid 12) := box30336_10_gram7_rightRows.map Grid.ofRows
private theorem box30336_10_gram7_right_eq : splitChild? row30336Orientation.signs box30336_10_gram6_left 0 0 4 7 (-69685450903132) true = box30336_10_gram7_right := by decide +kernel

private def box30336_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_10_gram7_left.bind (run row30336Orientation.signs 2 0xa19771b4))).map Grid.toRows)
private def box30336_10_gram8_run0 : Option (Grid 12) := box30336_10_gram8_run0Rows.map Grid.ofRows
private theorem box30336_10_gram8_run0_eq : (box30336_10_gram7_left.bind (run row30336Orientation.signs 2 0xa19771b4)) = box30336_10_gram8_run0 := by decide +kernel

private theorem box30336_10_gram8_run : box30336_10_gram7_left.bind (run row30336Orientation.signs 2 0xa19771b4) = box30336_10_gram8_run0 :=
  box30336_10_gram8_run0_eq

private def box30336_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_10_gram8_run0 0 0 7 8 (69685450903131) false).map Grid.toRows)
private def box30336_10_gram8_left : Option (Grid 12) := box30336_10_gram8_leftRows.map Grid.ofRows
private theorem box30336_10_gram8_left_eq : splitChild? row30336Orientation.signs box30336_10_gram8_run0 0 0 7 8 (69685450903131) false = box30336_10_gram8_left := by decide +kernel

private def box30336_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_10_gram8_run0 0 0 7 8 (69685450903131) true).map Grid.toRows)
private def box30336_10_gram8_right : Option (Grid 12) := box30336_10_gram8_rightRows.map Grid.ofRows
private theorem box30336_10_gram8_right_eq : splitChild? row30336Orientation.signs box30336_10_gram8_run0 0 0 7 8 (69685450903131) true = box30336_10_gram8_right := by decide +kernel

private def box30336_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_10_gram8_left.bind (run row30336Orientation.signs 7 0xb38787b3b38787b3b38787b3b387))).map Grid.toRows)
private def box30336_10_gram9_run0 : Option (Grid 12) := box30336_10_gram9_run0Rows.map Grid.ofRows
private theorem box30336_10_gram9_run0_eq : (box30336_10_gram8_left.bind (run row30336Orientation.signs 7 0xb38787b3b38787b3b38787b3b387)) = box30336_10_gram9_run0 := by decide +kernel

private theorem box30336_10_gram9_run : box30336_10_gram8_left.bind (run row30336Orientation.signs 7 0xb38787b3b38787b3b38787b3b387) = box30336_10_gram9_run0 :=
  box30336_10_gram9_run0_eq

def box30336_10_gram9 : Tree 12 := .close 7 0xb38787b3b38787b3b38787b3b387
private theorem box30336_10_gram9_checked : box30336_10_gram9.checkToFrom row30336Orientation.signs (fun _ => false) box30336_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box30336_10_gram9_run (by decide +kernel)

private theorem box30336_10_gram10_run : box30336_10_gram8_right.bind (run row30336Orientation.signs 0 0x0) = box30336_10_gram8_right :=
  run_from_zero row30336Orientation.signs 0 box30336_10_gram8_right

private def box30336_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_10_gram8_right 0 0 4 7 (-92325316922573) false).map Grid.toRows)
private def box30336_10_gram10_left : Option (Grid 12) := box30336_10_gram10_leftRows.map Grid.ofRows
private theorem box30336_10_gram10_left_eq : splitChild? row30336Orientation.signs box30336_10_gram8_right 0 0 4 7 (-92325316922573) false = box30336_10_gram10_left := by decide +kernel

private def box30336_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_10_gram8_right 0 0 4 7 (-92325316922573) true).map Grid.toRows)
private def box30336_10_gram10_right : Option (Grid 12) := box30336_10_gram10_rightRows.map Grid.ofRows
private theorem box30336_10_gram10_right_eq : splitChild? row30336Orientation.signs box30336_10_gram8_right 0 0 4 7 (-92325316922573) true = box30336_10_gram10_right := by decide +kernel

private def box30336_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_10_gram10_left.bind (run row30336Orientation.signs 14 0xba74a17491b471b4ba94a694b971b471648771b491a471a4a9749874))).map Grid.toRows)
private def box30336_10_gram11_run0 : Option (Grid 12) := box30336_10_gram11_run0Rows.map Grid.ofRows
private theorem box30336_10_gram11_run0_eq : (box30336_10_gram10_left.bind (run row30336Orientation.signs 14 0xba74a17491b471b4ba94a694b971b471648771b491a471a4a9749874)) = box30336_10_gram11_run0 := by decide +kernel

private theorem box30336_10_gram11_run : box30336_10_gram10_left.bind (run row30336Orientation.signs 14 0xba74a17491b471b4ba94a694b971b471648771b491a471a4a9749874) = box30336_10_gram11_run0 :=
  box30336_10_gram11_run0_eq

private def box30336_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_10_gram11_run0 0 0 7 8 (92325316922571) false).map Grid.toRows)
private def box30336_10_gram11_left : Option (Grid 12) := box30336_10_gram11_leftRows.map Grid.ofRows
private theorem box30336_10_gram11_left_eq : splitChild? row30336Orientation.signs box30336_10_gram11_run0 0 0 7 8 (92325316922571) false = box30336_10_gram11_left := by decide +kernel

private def box30336_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_10_gram11_run0 0 0 7 8 (92325316922571) true).map Grid.toRows)
private def box30336_10_gram11_right : Option (Grid 12) := box30336_10_gram11_rightRows.map Grid.ofRows
private theorem box30336_10_gram11_right_eq : splitChild? row30336Orientation.signs box30336_10_gram11_run0 0 0 7 8 (92325316922571) true = box30336_10_gram11_right := by decide +kernel

private def box30336_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_10_gram11_left.bind (run row30336Orientation.signs 10 0x429692a882a6b1a5a3b781b7b9a7ba87a687b387))).map Grid.toRows)
private def box30336_10_gram12_run0 : Option (Grid 12) := box30336_10_gram12_run0Rows.map Grid.ofRows
private theorem box30336_10_gram12_run0_eq : (box30336_10_gram11_left.bind (run row30336Orientation.signs 10 0x429692a882a6b1a5a3b781b7b9a7ba87a687b387)) = box30336_10_gram12_run0 := by decide +kernel

private theorem box30336_10_gram12_run : box30336_10_gram11_left.bind (run row30336Orientation.signs 10 0x429692a882a6b1a5a3b781b7b9a7ba87a687b387) = box30336_10_gram12_run0 :=
  box30336_10_gram12_run0_eq

private def box30336_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_10_gram12_run0 0 0 4 7 (-103645249932293) false).map Grid.toRows)
private def box30336_10_gram12_left : Option (Grid 12) := box30336_10_gram12_leftRows.map Grid.ofRows
private theorem box30336_10_gram12_left_eq : splitChild? row30336Orientation.signs box30336_10_gram12_run0 0 0 4 7 (-103645249932293) false = box30336_10_gram12_left := by decide +kernel

private def box30336_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_10_gram12_run0 0 0 4 7 (-103645249932293) true).map Grid.toRows)
private def box30336_10_gram12_right : Option (Grid 12) := box30336_10_gram12_rightRows.map Grid.ofRows
private theorem box30336_10_gram12_right_eq : splitChild? row30336Orientation.signs box30336_10_gram12_run0 0 0 4 7 (-103645249932293) true = box30336_10_gram12_right := by decide +kernel

private def box30336_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_10_gram12_left.bind (run row30336Orientation.signs 32 0x217661847283647281726172769172917281427172512130321042b992a872a821a881b731b7a197618782a632a6b1a575b491b471b491a471a4ba94a6946184ba74a9748174b471))).map Grid.toRows)
private def box30336_10_gram13_run0 : Option (Grid 12) := box30336_10_gram13_run0Rows.map Grid.ofRows
private theorem box30336_10_gram13_run0_eq : (box30336_10_gram12_left.bind (run row30336Orientation.signs 32 0x217661847283647281726172769172917281427172512130321042b992a872a821a881b731b7a197618782a632a6b1a575b491b471b491a471a4ba94a6946184ba74a9748174b471)) = box30336_10_gram13_run0 := by decide +kernel

private def box30336_10_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_10_gram13_run0.bind (run row30336Orientation.signs 4 0x2176618472836472))).map Grid.toRows)
private def box30336_10_gram13_run32 : Option (Grid 12) := box30336_10_gram13_run32Rows.map Grid.ofRows
private theorem box30336_10_gram13_run32_eq : (box30336_10_gram13_run0.bind (run row30336Orientation.signs 4 0x2176618472836472)) = box30336_10_gram13_run32 := by decide +kernel

private theorem box30336_10_gram13_run : box30336_10_gram12_left.bind (run row30336Orientation.signs 36 0x217661847283647281726172769172917281427172512130321042b992a872a821a881b731b7a197618782a632a6b1a575b491b471b491a471a4ba94a6946184ba74a9748174b471) = box30336_10_gram13_run32 :=
  run_from_eq row30336Orientation.signs 32 4 0x217661847283647281726172769172917281427172512130321042b992a872a821a881b731b7a197618782a632a6b1a575b491b471b491a471a4ba94a6946184ba74a9748174b471 box30336_10_gram13_run0_eq (box30336_10_gram13_run32_eq)

def box30336_10_gram13 : Tree 12 := .close 36 0x217661847283647281726172769172917281427172512130321042b992a872a821a881b731b7a197618782a632a6b1a575b491b471b491a471a4ba94a6946184ba74a9748174b471
private theorem box30336_10_gram13_checked : box30336_10_gram13.checkToFrom row30336Orientation.signs (fun _ => false) box30336_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box30336_10_gram13_run (by decide +kernel)

private def box30336_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_10_gram12_right.bind (run row30336Orientation.signs 32 0x21a5a263321063b8b6a7217672636172a632b691769172512130321063b872a832a8a3b731b7b9a782a62176b1a575b491b471b4ba94a1746172a632b6917691b671b471547132a06174617276917251a05150212130612032a821a8a3b781b731b7b9a7b1a575b491b471b4ba94a174617460a27691b4715471a0515021213032a821a8a3b781b731b7b9a76187b1a575b471b4ba94817461746032b471547172a8b9a7ba8782a691a471a4a69476946184a974a874a174))).map Grid.toRows)
private def box30336_10_gram14_run0 : Option (Grid 12) := box30336_10_gram14_run0Rows.map Grid.ofRows
private theorem box30336_10_gram14_run0_eq : (box30336_10_gram12_right.bind (run row30336Orientation.signs 32 0x21a5a263321063b8b6a7217672636172a632b691769172512130321063b872a832a8a3b731b7b9a782a62176b1a575b491b471b4ba94a1746172a632b6917691b671b471547132a06174617276917251a05150212130612032a821a8a3b781b731b7b9a7b1a575b491b471b4ba94a174617460a27691b4715471a0515021213032a821a8a3b781b731b7b9a76187b1a575b471b4ba94817461746032b471547172a8b9a7ba8782a691a471a4a69476946184a974a874a174)) = box30336_10_gram14_run0 := by decide +kernel

private def box30336_10_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_10_gram14_run0.bind (run row30336Orientation.signs 32 0x21a5a263321063b8b6a7217672636172a632b691769172512130321063b872a832a8a3b731b7b9a782a62176b1a575b491b471b4ba94a1746172a632b6917691b671b471547132a06174617276917251a05150212130612032a821a8a3b781b731b7b9a7b1a575b491b471b4ba94a174617460a27691b471))).map Grid.toRows)
private def box30336_10_gram14_run32 : Option (Grid 12) := box30336_10_gram14_run32Rows.map Grid.ofRows
private theorem box30336_10_gram14_run32_eq : (box30336_10_gram14_run0.bind (run row30336Orientation.signs 32 0x21a5a263321063b8b6a7217672636172a632b691769172512130321063b872a832a8a3b731b7b9a782a62176b1a575b491b471b4ba94a1746172a632b6917691b671b471547132a06174617276917251a05150212130612032a821a8a3b781b731b7b9a7b1a575b491b471b4ba94a174617460a27691b471)) = box30336_10_gram14_run32 := by decide +kernel

private def box30336_10_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_10_gram14_run32.bind (run row30336Orientation.signs 28 0x21a5a263321063b8b6a7217672636172a632b691769172512130321063b872a832a8a3b731b7b9a782a62176b1a575b491b471b4ba94a174))).map Grid.toRows)
private def box30336_10_gram14_run64 : Option (Grid 12) := box30336_10_gram14_run64Rows.map Grid.ofRows
private theorem box30336_10_gram14_run64_eq : (box30336_10_gram14_run32.bind (run row30336Orientation.signs 28 0x21a5a263321063b8b6a7217672636172a632b691769172512130321063b872a832a8a3b731b7b9a782a62176b1a575b491b471b4ba94a174)) = box30336_10_gram14_run64 := by decide +kernel

private theorem box30336_10_gram14_run : box30336_10_gram12_right.bind (run row30336Orientation.signs 92 0x21a5a263321063b8b6a7217672636172a632b691769172512130321063b872a832a8a3b731b7b9a782a62176b1a575b491b471b4ba94a1746172a632b6917691b671b471547132a06174617276917251a05150212130612032a821a8a3b781b731b7b9a7b1a575b491b471b4ba94a174617460a27691b4715471a0515021213032a821a8a3b781b731b7b9a76187b1a575b471b4ba94817461746032b471547172a8b9a7ba8782a691a471a4a69476946184a974a874a174) = box30336_10_gram14_run64 :=
  run_from_eq row30336Orientation.signs 32 60 0x21a5a263321063b8b6a7217672636172a632b691769172512130321063b872a832a8a3b731b7b9a782a62176b1a575b491b471b4ba94a1746172a632b6917691b671b471547132a06174617276917251a05150212130612032a821a8a3b781b731b7b9a7b1a575b491b471b4ba94a174617460a27691b4715471a0515021213032a821a8a3b781b731b7b9a76187b1a575b471b4ba94817461746032b471547172a8b9a7ba8782a691a471a4a69476946184a974a874a174 box30336_10_gram14_run0_eq (run_from_eq row30336Orientation.signs 32 28 0x21a5a263321063b8b6a7217672636172a632b691769172512130321063b872a832a8a3b731b7b9a782a62176b1a575b491b471b4ba94a1746172a632b6917691b671b471547132a06174617276917251a05150212130612032a821a8a3b781b731b7b9a7b1a575b491b471b4ba94a174617460a27691b471 box30336_10_gram14_run32_eq (box30336_10_gram14_run64_eq))

def box30336_10_gram14 : Tree 12 := .close 92 0x21a5a263321063b8b6a7217672636172a632b691769172512130321063b872a832a8a3b731b7b9a782a62176b1a575b491b471b4ba94a1746172a632b6917691b671b471547132a06174617276917251a05150212130612032a821a8a3b781b731b7b9a7b1a575b491b471b4ba94a174617460a27691b4715471a0515021213032a821a8a3b781b731b7b9a76187b1a575b471b4ba94817461746032b471547172a8b9a7ba8782a691a471a4a69476946184a974a874a174
private theorem box30336_10_gram14_checked : box30336_10_gram14.checkToFrom row30336Orientation.signs (fun _ => false) box30336_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box30336_10_gram14_run (by decide +kernel)

def box30336_10_gram12 : Tree 12 := .split 10 0x429692a882a6b1a5a3b781b7b9a7ba87a687b387 4 7 (-103645249932293) box30336_10_gram13 box30336_10_gram14
private theorem box30336_10_gram12_checked : box30336_10_gram12.checkToFrom row30336Orientation.signs (fun _ => false) box30336_10_gram11_left = true :=
  Tree.checkToFrom_split_eq box30336_10_gram12_run box30336_10_gram12_left_eq box30336_10_gram12_right_eq box30336_10_gram13_checked box30336_10_gram14_checked

private def box30336_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_10_gram11_right.bind (run row30336Orientation.signs 32 0x632161203120321063b832a62196927621a591b46184a17460a37283a26381a2a63261326032b691b671a0515021213061203120321063b832a6217660a3726360a26032b6917691b671a05150212130321063b8a3b731b7b9a732a62176b1a571b4ba74b6917691b671b47163b892a872a8b6a782a6b1a5b694a69476946184a3b781b7b9a7ba87a6876487b38798748174))).map Grid.toRows)
private def box30336_10_gram15_run0 : Option (Grid 12) := box30336_10_gram15_run0Rows.map Grid.ofRows
private theorem box30336_10_gram15_run0_eq : (box30336_10_gram11_right.bind (run row30336Orientation.signs 32 0x632161203120321063b832a62196927621a591b46184a17460a37283a26381a2a63261326032b691b671a0515021213061203120321063b832a6217660a3726360a26032b6917691b671a05150212130321063b8a3b731b7b9a732a62176b1a571b4ba74b6917691b671b47163b892a872a8b6a782a6b1a5b694a69476946184a3b781b7b9a7ba87a6876487b38798748174)) = box30336_10_gram15_run0 := by decide +kernel

private def box30336_10_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_10_gram15_run0.bind (run row30336Orientation.signs 32 0x632161203120321063b832a62196927621a591b46184a17460a37283a26381a2a63261326032b691b671a0515021213061203120321063b832a6217660a3726360a26032b6917691b671a051502121303210))).map Grid.toRows)
private def box30336_10_gram15_run32 : Option (Grid 12) := box30336_10_gram15_run32Rows.map Grid.ofRows
private theorem box30336_10_gram15_run32_eq : (box30336_10_gram15_run0.bind (run row30336Orientation.signs 32 0x632161203120321063b832a62196927621a591b46184a17460a37283a26381a2a63261326032b691b671a0515021213061203120321063b832a6217660a3726360a26032b6917691b671a051502121303210)) = box30336_10_gram15_run32 := by decide +kernel

private def box30336_10_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_10_gram15_run32.bind (run row30336Orientation.signs 9 0x632161203120321063b832a62196927621a5))).map Grid.toRows)
private def box30336_10_gram15_run64 : Option (Grid 12) := box30336_10_gram15_run64Rows.map Grid.ofRows
private theorem box30336_10_gram15_run64_eq : (box30336_10_gram15_run32.bind (run row30336Orientation.signs 9 0x632161203120321063b832a62196927621a5)) = box30336_10_gram15_run64 := by decide +kernel

private theorem box30336_10_gram15_run : box30336_10_gram11_right.bind (run row30336Orientation.signs 73 0x632161203120321063b832a62196927621a591b46184a17460a37283a26381a2a63261326032b691b671a0515021213061203120321063b832a6217660a3726360a26032b6917691b671a05150212130321063b8a3b731b7b9a732a62176b1a571b4ba74b6917691b671b47163b892a872a8b6a782a6b1a5b694a69476946184a3b781b7b9a7ba87a6876487b38798748174) = box30336_10_gram15_run64 :=
  run_from_eq row30336Orientation.signs 32 41 0x632161203120321063b832a62196927621a591b46184a17460a37283a26381a2a63261326032b691b671a0515021213061203120321063b832a6217660a3726360a26032b6917691b671a05150212130321063b8a3b731b7b9a732a62176b1a571b4ba74b6917691b671b47163b892a872a8b6a782a6b1a5b694a69476946184a3b781b7b9a7ba87a6876487b38798748174 box30336_10_gram15_run0_eq (run_from_eq row30336Orientation.signs 32 9 0x632161203120321063b832a62196927621a591b46184a17460a37283a26381a2a63261326032b691b671a0515021213061203120321063b832a6217660a3726360a26032b6917691b671a051502121303210 box30336_10_gram15_run32_eq (box30336_10_gram15_run64_eq))

def box30336_10_gram15 : Tree 12 := .close 73 0x632161203120321063b832a62196927621a591b46184a17460a37283a26381a2a63261326032b691b671a0515021213061203120321063b832a6217660a3726360a26032b6917691b671a05150212130321063b8a3b731b7b9a732a62176b1a571b4ba74b6917691b671b47163b892a872a8b6a782a6b1a5b694a69476946184a3b781b7b9a7ba87a6876487b38798748174
private theorem box30336_10_gram15_checked : box30336_10_gram15.checkToFrom row30336Orientation.signs (fun _ => false) box30336_10_gram11_right = true :=
  Tree.checkToFrom_close_eq box30336_10_gram15_run (by decide +kernel)

def box30336_10_gram11 : Tree 12 := .split 14 0xba74a17491b471b4ba94a694b971b471648771b491a471a4a9749874 7 8 (92325316922571) box30336_10_gram12 box30336_10_gram15
private theorem box30336_10_gram11_checked : box30336_10_gram11.checkToFrom row30336Orientation.signs (fun _ => false) box30336_10_gram10_left = true :=
  Tree.checkToFrom_split_eq box30336_10_gram11_run box30336_10_gram11_left_eq box30336_10_gram11_right_eq box30336_10_gram12_checked box30336_10_gram15_checked

private def box30336_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_10_gram10_right.bind (run row30336Orientation.signs 3 0x71a4ba94a974))).map Grid.toRows)
private def box30336_10_gram16_run0 : Option (Grid 12) := box30336_10_gram16_run0Rows.map Grid.ofRows
private theorem box30336_10_gram16_run0_eq : (box30336_10_gram10_right.bind (run row30336Orientation.signs 3 0x71a4ba94a974)) = box30336_10_gram16_run0 := by decide +kernel

private theorem box30336_10_gram16_run : box30336_10_gram10_right.bind (run row30336Orientation.signs 3 0x71a4ba94a974) = box30336_10_gram16_run0 :=
  box30336_10_gram16_run0_eq

private def box30336_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_10_gram16_run0 0 0 7 8 (92325316922571) false).map Grid.toRows)
private def box30336_10_gram16_left : Option (Grid 12) := box30336_10_gram16_leftRows.map Grid.ofRows
private theorem box30336_10_gram16_left_eq : splitChild? row30336Orientation.signs box30336_10_gram16_run0 0 0 7 8 (92325316922571) false = box30336_10_gram16_left := by decide +kernel

private def box30336_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_10_gram16_run0 0 0 7 8 (92325316922571) true).map Grid.toRows)
private def box30336_10_gram16_right : Option (Grid 12) := box30336_10_gram16_rightRows.map Grid.ofRows
private theorem box30336_10_gram16_right_eq : splitChild? row30336Orientation.signs box30336_10_gram16_run0 0 0 7 8 (92325316922571) true = box30336_10_gram16_right := by decide +kernel

private def box30336_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_10_gram16_left.bind (run row30336Orientation.signs 6 0x82a3a3b798a7ba87b387a874))).map Grid.toRows)
private def box30336_10_gram17_run0 : Option (Grid 12) := box30336_10_gram17_run0Rows.map Grid.ofRows
private theorem box30336_10_gram17_run0_eq : (box30336_10_gram16_left.bind (run row30336Orientation.signs 6 0x82a3a3b798a7ba87b387a874)) = box30336_10_gram17_run0 := by decide +kernel

private theorem box30336_10_gram17_run : box30336_10_gram16_left.bind (run row30336Orientation.signs 6 0x82a3a3b798a7ba87b387a874) = box30336_10_gram17_run0 :=
  box30336_10_gram17_run0_eq

private def box30336_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_10_gram17_run0 0 0 4 7 (-81005383912853) false).map Grid.toRows)
private def box30336_10_gram17_left : Option (Grid 12) := box30336_10_gram17_leftRows.map Grid.ofRows
private theorem box30336_10_gram17_left_eq : splitChild? row30336Orientation.signs box30336_10_gram17_run0 0 0 4 7 (-81005383912853) false = box30336_10_gram17_left := by decide +kernel

private def box30336_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_10_gram17_run0 0 0 4 7 (-81005383912853) true).map Grid.toRows)
private def box30336_10_gram17_right : Option (Grid 12) := box30336_10_gram17_rightRows.map Grid.ofRows
private theorem box30336_10_gram17_right_eq : splitChild? row30336Orientation.signs box30336_10_gram17_run0 0 0 4 7 (-81005383912853) true = box30336_10_gram17_right := by decide +kernel

private def box30336_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_10_gram17_left.bind (run row30336Orientation.signs 20 0x92a8829692a8829692a8829692a882a6b1a571b4a894a6949874a17498a7b487648771b471a4a974))).map Grid.toRows)
private def box30336_10_gram18_run0 : Option (Grid 12) := box30336_10_gram18_run0Rows.map Grid.ofRows
private theorem box30336_10_gram18_run0_eq : (box30336_10_gram17_left.bind (run row30336Orientation.signs 20 0x92a8829692a8829692a8829692a882a6b1a571b4a894a6949874a17498a7b487648771b471a4a974)) = box30336_10_gram18_run0 := by decide +kernel

private theorem box30336_10_gram18_run : box30336_10_gram17_left.bind (run row30336Orientation.signs 20 0x92a8829692a8829692a8829692a882a6b1a571b4a894a6949874a17498a7b487648771b471a4a974) = box30336_10_gram18_run0 :=
  box30336_10_gram18_run0_eq

private def box30336_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_10_gram18_run0 0 0 7 8 (81005383912851) false).map Grid.toRows)
private def box30336_10_gram18_left : Option (Grid 12) := box30336_10_gram18_leftRows.map Grid.ofRows
private theorem box30336_10_gram18_left_eq : splitChild? row30336Orientation.signs box30336_10_gram18_run0 0 0 7 8 (81005383912851) false = box30336_10_gram18_left := by decide +kernel

private def box30336_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_10_gram18_run0 0 0 7 8 (81005383912851) true).map Grid.toRows)
private def box30336_10_gram18_right : Option (Grid 12) := box30336_10_gram18_rightRows.map Grid.ofRows
private theorem box30336_10_gram18_right_eq : splitChild? row30336Orientation.signs box30336_10_gram18_run0 0 0 7 8 (81005383912851) true = box30336_10_gram18_right := by decide +kernel

private def box30336_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_10_gram18_left.bind (run row30336Orientation.signs 14 0x32a1a23121303120321032a821a8a3b731b7ba878296a89498748174))).map Grid.toRows)
private def box30336_10_gram19_run0 : Option (Grid 12) := box30336_10_gram19_run0Rows.map Grid.ofRows
private theorem box30336_10_gram19_run0_eq : (box30336_10_gram18_left.bind (run row30336Orientation.signs 14 0x32a1a23121303120321032a821a8a3b731b7ba878296a89498748174)) = box30336_10_gram19_run0 := by decide +kernel

private theorem box30336_10_gram19_run : box30336_10_gram18_left.bind (run row30336Orientation.signs 14 0x32a1a23121303120321032a821a8a3b731b7ba878296a89498748174) = box30336_10_gram19_run0 :=
  box30336_10_gram19_run0_eq

def box30336_10_gram19 : Tree 12 := .close 14 0x32a1a23121303120321032a821a8a3b731b7ba878296a89498748174
private theorem box30336_10_gram19_checked : box30336_10_gram19.checkToFrom row30336Orientation.signs (fun _ => false) box30336_10_gram18_left = true :=
  Tree.checkToFrom_close_eq box30336_10_gram19_run (by decide +kernel)

private def box30336_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_10_gram18_right.bind (run row30336Orientation.signs 32 0x7291726121306120312072a832a860a831b782969286b1a571b47694618482a380a36032a05150212130321092a832a821a86498a3b731b7ba87b487b3878296a87498748174))).map Grid.toRows)
private def box30336_10_gram20_run0 : Option (Grid 12) := box30336_10_gram20_run0Rows.map Grid.ofRows
private theorem box30336_10_gram20_run0_eq : (box30336_10_gram18_right.bind (run row30336Orientation.signs 32 0x7291726121306120312072a832a860a831b782969286b1a571b47694618482a380a36032a05150212130321092a832a821a86498a3b731b7ba87b487b3878296a87498748174)) = box30336_10_gram20_run0 := by decide +kernel

private def box30336_10_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_10_gram20_run0.bind (run row30336Orientation.signs 3 0x729172612130))).map Grid.toRows)
private def box30336_10_gram20_run32 : Option (Grid 12) := box30336_10_gram20_run32Rows.map Grid.ofRows
private theorem box30336_10_gram20_run32_eq : (box30336_10_gram20_run0.bind (run row30336Orientation.signs 3 0x729172612130)) = box30336_10_gram20_run32 := by decide +kernel

private theorem box30336_10_gram20_run : box30336_10_gram18_right.bind (run row30336Orientation.signs 35 0x7291726121306120312072a832a860a831b782969286b1a571b47694618482a380a36032a05150212130321092a832a821a86498a3b731b7ba87b487b3878296a87498748174) = box30336_10_gram20_run32 :=
  run_from_eq row30336Orientation.signs 32 3 0x7291726121306120312072a832a860a831b782969286b1a571b47694618482a380a36032a05150212130321092a832a821a86498a3b731b7ba87b487b3878296a87498748174 box30336_10_gram20_run0_eq (box30336_10_gram20_run32_eq)

def box30336_10_gram20 : Tree 12 := .close 35 0x7291726121306120312072a832a860a831b782969286b1a571b47694618482a380a36032a05150212130321092a832a821a86498a3b731b7ba87b487b3878296a87498748174
private theorem box30336_10_gram20_checked : box30336_10_gram20.checkToFrom row30336Orientation.signs (fun _ => false) box30336_10_gram18_right = true :=
  Tree.checkToFrom_close_eq box30336_10_gram20_run (by decide +kernel)

def box30336_10_gram18 : Tree 12 := .split 20 0x92a8829692a8829692a8829692a882a6b1a571b4a894a6949874a17498a7b487648771b471a4a974 7 8 (81005383912851) box30336_10_gram19 box30336_10_gram20
private theorem box30336_10_gram18_checked : box30336_10_gram18.checkToFrom row30336Orientation.signs (fun _ => false) box30336_10_gram17_left = true :=
  Tree.checkToFrom_split_eq box30336_10_gram18_run box30336_10_gram18_left_eq box30336_10_gram18_right_eq box30336_10_gram19_checked box30336_10_gram20_checked

private def box30336_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_10_gram17_right.bind (run row30336Orientation.signs 26 0x92a8829692a8829692a8829692a8829692a8829692a8829692a8829692a8829692a8829692a843b7b1a571a4a894a9749874a174))).map Grid.toRows)
private def box30336_10_gram21_run0 : Option (Grid 12) := box30336_10_gram21_run0Rows.map Grid.ofRows
private theorem box30336_10_gram21_run0_eq : (box30336_10_gram17_right.bind (run row30336Orientation.signs 26 0x92a8829692a8829692a8829692a8829692a8829692a8829692a8829692a8829692a8829692a843b7b1a571a4a894a9749874a174)) = box30336_10_gram21_run0 := by decide +kernel

private theorem box30336_10_gram21_run : box30336_10_gram17_right.bind (run row30336Orientation.signs 26 0x92a8829692a8829692a8829692a8829692a8829692a8829692a8829692a8829692a8829692a843b7b1a571a4a894a9749874a174) = box30336_10_gram21_run0 :=
  box30336_10_gram21_run0_eq

private def box30336_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_10_gram21_run0 0 0 7 8 (81005383912851) false).map Grid.toRows)
private def box30336_10_gram21_left : Option (Grid 12) := box30336_10_gram21_leftRows.map Grid.ofRows
private theorem box30336_10_gram21_left_eq : splitChild? row30336Orientation.signs box30336_10_gram21_run0 0 0 7 8 (81005383912851) false = box30336_10_gram21_left := by decide +kernel

private def box30336_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_10_gram21_run0 0 0 7 8 (81005383912851) true).map Grid.toRows)
private def box30336_10_gram21_right : Option (Grid 12) := box30336_10_gram21_rightRows.map Grid.ofRows
private theorem box30336_10_gram21_right_eq : splitChild? row30336Orientation.signs box30336_10_gram21_run0 0 0 7 8 (81005383912851) true = box30336_10_gram21_right := by decide +kernel

private def box30336_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_10_gram21_left.bind (run row30336Orientation.signs 25 0x321031b932a8219882969286b1a5938492a382a32130321032a821a8a3b731b7b9a7ba87b387938743878296a89498748174))).map Grid.toRows)
private def box30336_10_gram22_run0 : Option (Grid 12) := box30336_10_gram22_run0Rows.map Grid.ofRows
private theorem box30336_10_gram22_run0_eq : (box30336_10_gram21_left.bind (run row30336Orientation.signs 25 0x321031b932a8219882969286b1a5938492a382a32130321032a821a8a3b731b7b9a7ba87b387938743878296a89498748174)) = box30336_10_gram22_run0 := by decide +kernel

private theorem box30336_10_gram22_run : box30336_10_gram21_left.bind (run row30336Orientation.signs 25 0x321031b932a8219882969286b1a5938492a382a32130321032a821a8a3b731b7b9a7ba87b387938743878296a89498748174) = box30336_10_gram22_run0 :=
  box30336_10_gram22_run0_eq

def box30336_10_gram22 : Tree 12 := .close 25 0x321031b932a8219882969286b1a5938492a382a32130321032a821a8a3b731b7b9a7ba87b387938743878296a89498748174
private theorem box30336_10_gram22_checked : box30336_10_gram22.checkToFrom row30336Orientation.signs (fun _ => false) box30336_10_gram21_left = true :=
  Tree.checkToFrom_close_eq box30336_10_gram22_run (by decide +kernel)

private def box30336_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_10_gram21_right.bind (run row30336Orientation.signs 29 0x321032a8219882969286928482a34271423121303120321072a832a821a831b782a64296b1a5a6946498a3b7ba87a687b3874387a87498748174))).map Grid.toRows)
private def box30336_10_gram23_run0 : Option (Grid 12) := box30336_10_gram23_run0Rows.map Grid.ofRows
private theorem box30336_10_gram23_run0_eq : (box30336_10_gram21_right.bind (run row30336Orientation.signs 29 0x321032a8219882969286928482a34271423121303120321072a832a821a831b782a64296b1a5a6946498a3b7ba87a687b3874387a87498748174)) = box30336_10_gram23_run0 := by decide +kernel

private theorem box30336_10_gram23_run : box30336_10_gram21_right.bind (run row30336Orientation.signs 29 0x321032a8219882969286928482a34271423121303120321072a832a821a831b782a64296b1a5a6946498a3b7ba87a687b3874387a87498748174) = box30336_10_gram23_run0 :=
  box30336_10_gram23_run0_eq

def box30336_10_gram23 : Tree 12 := .close 29 0x321032a8219882969286928482a34271423121303120321072a832a821a831b782a64296b1a5a6946498a3b7ba87a687b3874387a87498748174
private theorem box30336_10_gram23_checked : box30336_10_gram23.checkToFrom row30336Orientation.signs (fun _ => false) box30336_10_gram21_right = true :=
  Tree.checkToFrom_close_eq box30336_10_gram23_run (by decide +kernel)

def box30336_10_gram21 : Tree 12 := .split 26 0x92a8829692a8829692a8829692a8829692a8829692a8829692a8829692a8829692a8829692a843b7b1a571a4a894a9749874a174 7 8 (81005383912851) box30336_10_gram22 box30336_10_gram23
private theorem box30336_10_gram21_checked : box30336_10_gram21.checkToFrom row30336Orientation.signs (fun _ => false) box30336_10_gram17_right = true :=
  Tree.checkToFrom_split_eq box30336_10_gram21_run box30336_10_gram21_left_eq box30336_10_gram21_right_eq box30336_10_gram22_checked box30336_10_gram23_checked

def box30336_10_gram17 : Tree 12 := .split 6 0x82a3a3b798a7ba87b387a874 4 7 (-81005383912853) box30336_10_gram18 box30336_10_gram21
private theorem box30336_10_gram17_checked : box30336_10_gram17.checkToFrom row30336Orientation.signs (fun _ => false) box30336_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box30336_10_gram17_run box30336_10_gram17_left_eq box30336_10_gram17_right_eq box30336_10_gram18_checked box30336_10_gram21_checked

private def box30336_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_10_gram16_right.bind (run row30336Orientation.signs 4 0xa694a6876487b387))).map Grid.toRows)
private def box30336_10_gram24_run0 : Option (Grid 12) := box30336_10_gram24_run0Rows.map Grid.ofRows
private theorem box30336_10_gram24_run0_eq : (box30336_10_gram16_right.bind (run row30336Orientation.signs 4 0xa694a6876487b387)) = box30336_10_gram24_run0 := by decide +kernel

private theorem box30336_10_gram24_run : box30336_10_gram16_right.bind (run row30336Orientation.signs 4 0xa694a6876487b387) = box30336_10_gram24_run0 :=
  box30336_10_gram24_run0_eq

private def box30336_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_10_gram24_run0 0 0 4 7 (-81005383912853) false).map Grid.toRows)
private def box30336_10_gram24_left : Option (Grid 12) := box30336_10_gram24_leftRows.map Grid.ofRows
private theorem box30336_10_gram24_left_eq : splitChild? row30336Orientation.signs box30336_10_gram24_run0 0 0 4 7 (-81005383912853) false = box30336_10_gram24_left := by decide +kernel

private def box30336_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_10_gram24_run0 0 0 4 7 (-81005383912853) true).map Grid.toRows)
private def box30336_10_gram24_right : Option (Grid 12) := box30336_10_gram24_rightRows.map Grid.ofRows
private theorem box30336_10_gram24_right_eq : splitChild? row30336Orientation.signs box30336_10_gram24_run0 0 0 4 7 (-81005383912853) true = box30336_10_gram24_right := by decide +kernel

private def box30336_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_10_gram24_left.bind (run row30336Orientation.signs 17 0x2176617454a172a882a6b1a571b4a69476946184ba74a1748174b471648771a4a974))).map Grid.toRows)
private def box30336_10_gram25_run0 : Option (Grid 12) := box30336_10_gram25_run0Rows.map Grid.ofRows
private theorem box30336_10_gram25_run0_eq : (box30336_10_gram24_left.bind (run row30336Orientation.signs 17 0x2176617454a172a882a6b1a571b4a69476946184ba74a1748174b471648771a4a974)) = box30336_10_gram25_run0 := by decide +kernel

private theorem box30336_10_gram25_run : box30336_10_gram24_left.bind (run row30336Orientation.signs 17 0x2176617454a172a882a6b1a571b4a69476946184ba74a1748174b471648771a4a974) = box30336_10_gram25_run0 :=
  box30336_10_gram25_run0_eq

private def box30336_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_10_gram25_run0 0 0 7 8 (103645249932291) false).map Grid.toRows)
private def box30336_10_gram25_left : Option (Grid 12) := box30336_10_gram25_leftRows.map Grid.ofRows
private theorem box30336_10_gram25_left_eq : splitChild? row30336Orientation.signs box30336_10_gram25_run0 0 0 7 8 (103645249932291) false = box30336_10_gram25_left := by decide +kernel

private def box30336_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_10_gram25_run0 0 0 7 8 (103645249932291) true).map Grid.toRows)
private def box30336_10_gram25_right : Option (Grid 12) := box30336_10_gram25_rightRows.map Grid.ofRows
private theorem box30336_10_gram25_right_eq : splitChild? row30336Orientation.signs box30336_10_gram25_run0 0 0 7 8 (103645249932291) true = box30336_10_gram25_right := by decide +kernel

private def box30336_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_10_gram25_left.bind (run row30336Orientation.signs 16 0x4286827342717261425121303120321072a832a8a3b731b7ba87b38782a6a874))).map Grid.toRows)
private def box30336_10_gram26_run0 : Option (Grid 12) := box30336_10_gram26_run0Rows.map Grid.ofRows
private theorem box30336_10_gram26_run0_eq : (box30336_10_gram25_left.bind (run row30336Orientation.signs 16 0x4286827342717261425121303120321072a832a8a3b731b7ba87b38782a6a874)) = box30336_10_gram26_run0 := by decide +kernel

private theorem box30336_10_gram26_run : box30336_10_gram25_left.bind (run row30336Orientation.signs 16 0x4286827342717261425121303120321072a832a8a3b731b7ba87b38782a6a874) = box30336_10_gram26_run0 :=
  box30336_10_gram26_run0_eq

def box30336_10_gram26 : Tree 12 := .close 16 0x4286827342717261425121303120321072a832a8a3b731b7ba87b38782a6a874
private theorem box30336_10_gram26_checked : box30336_10_gram26.checkToFrom row30336Orientation.signs (fun _ => false) box30336_10_gram25_left = true :=
  Tree.checkToFrom_close_eq box30336_10_gram26_run (by decide +kernel)

private def box30336_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_10_gram25_right.bind (run row30336Orientation.signs 26 0x432121303120321031b732a64286437642762176b1a5a694769482a3321063b8a3b743b731b7b6a7ba87a6876487b38721767684))).map Grid.toRows)
private def box30336_10_gram27_run0 : Option (Grid 12) := box30336_10_gram27_run0Rows.map Grid.ofRows
private theorem box30336_10_gram27_run0_eq : (box30336_10_gram25_right.bind (run row30336Orientation.signs 26 0x432121303120321031b732a64286437642762176b1a5a694769482a3321063b8a3b743b731b7b6a7ba87a6876487b38721767684)) = box30336_10_gram27_run0 := by decide +kernel

private theorem box30336_10_gram27_run : box30336_10_gram25_right.bind (run row30336Orientation.signs 26 0x432121303120321031b732a64286437642762176b1a5a694769482a3321063b8a3b743b731b7b6a7ba87a6876487b38721767684) = box30336_10_gram27_run0 :=
  box30336_10_gram27_run0_eq

def box30336_10_gram27 : Tree 12 := .close 26 0x432121303120321031b732a64286437642762176b1a5a694769482a3321063b8a3b743b731b7b6a7ba87a6876487b38721767684
private theorem box30336_10_gram27_checked : box30336_10_gram27.checkToFrom row30336Orientation.signs (fun _ => false) box30336_10_gram25_right = true :=
  Tree.checkToFrom_close_eq box30336_10_gram27_run (by decide +kernel)

def box30336_10_gram25 : Tree 12 := .split 17 0x2176617454a172a882a6b1a571b4a69476946184ba74a1748174b471648771a4a974 7 8 (103645249932291) box30336_10_gram26 box30336_10_gram27
private theorem box30336_10_gram25_checked : box30336_10_gram25.checkToFrom row30336Orientation.signs (fun _ => false) box30336_10_gram24_left = true :=
  Tree.checkToFrom_split_eq box30336_10_gram25_run box30336_10_gram25_left_eq box30336_10_gram25_right_eq box30336_10_gram26_checked box30336_10_gram27_checked

private def box30336_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_10_gram24_right.bind (run row30336Orientation.signs 11 0xb1a56184ba7443b781b7ba87b48771a4ba94a974a174))).map Grid.toRows)
private def box30336_10_gram28_run0 : Option (Grid 12) := box30336_10_gram28_run0Rows.map Grid.ofRows
private theorem box30336_10_gram28_run0_eq : (box30336_10_gram24_right.bind (run row30336Orientation.signs 11 0xb1a56184ba7443b781b7ba87b48771a4ba94a974a174)) = box30336_10_gram28_run0 := by decide +kernel

private theorem box30336_10_gram28_run : box30336_10_gram24_right.bind (run row30336Orientation.signs 11 0xb1a56184ba7443b781b7ba87b48771a4ba94a974a174) = box30336_10_gram28_run0 :=
  box30336_10_gram28_run0_eq

private def box30336_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_10_gram28_run0 0 0 7 8 (103645249932291) false).map Grid.toRows)
private def box30336_10_gram28_left : Option (Grid 12) := box30336_10_gram28_leftRows.map Grid.ofRows
private theorem box30336_10_gram28_left_eq : splitChild? row30336Orientation.signs box30336_10_gram28_run0 0 0 7 8 (103645249932291) false = box30336_10_gram28_left := by decide +kernel

private def box30336_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_10_gram28_run0 0 0 7 8 (103645249932291) true).map Grid.toRows)
private def box30336_10_gram28_right : Option (Grid 12) := box30336_10_gram28_rightRows.map Grid.ofRows
private theorem box30336_10_gram28_right_eq : splitChild? row30336Orientation.signs box30336_10_gram28_run0 0 0 7 8 (103645249932291) true = box30336_10_gram28_right := by decide +kernel

private def box30336_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_10_gram28_left.bind (run row30336Orientation.signs 32 0x432121303120321032a88296429621969286617492a382a36172769132a02130612060a831b79387b1a591b471b49874617480a3a0636032a05150212130321076a863a872a832a821a8a3b793b731b7b9a798a7ba87a687b487b387438782a6a8748174))).map Grid.toRows)
private def box30336_10_gram29_run0 : Option (Grid 12) := box30336_10_gram29_run0Rows.map Grid.ofRows
private theorem box30336_10_gram29_run0_eq : (box30336_10_gram28_left.bind (run row30336Orientation.signs 32 0x432121303120321032a88296429621969286617492a382a36172769132a02130612060a831b79387b1a591b471b49874617480a3a0636032a05150212130321076a863a872a832a821a8a3b793b731b7b9a798a7ba87a687b487b387438782a6a8748174)) = box30336_10_gram29_run0 := by decide +kernel

private def box30336_10_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_10_gram29_run0.bind (run row30336Orientation.signs 18 0x432121303120321032a88296429621969286617492a382a36172769132a02130612060a8))).map Grid.toRows)
private def box30336_10_gram29_run32 : Option (Grid 12) := box30336_10_gram29_run32Rows.map Grid.ofRows
private theorem box30336_10_gram29_run32_eq : (box30336_10_gram29_run0.bind (run row30336Orientation.signs 18 0x432121303120321032a88296429621969286617492a382a36172769132a02130612060a8)) = box30336_10_gram29_run32 := by decide +kernel

private theorem box30336_10_gram29_run : box30336_10_gram28_left.bind (run row30336Orientation.signs 50 0x432121303120321032a88296429621969286617492a382a36172769132a02130612060a831b79387b1a591b471b49874617480a3a0636032a05150212130321076a863a872a832a821a8a3b793b731b7b9a798a7ba87a687b487b387438782a6a8748174) = box30336_10_gram29_run32 :=
  run_from_eq row30336Orientation.signs 32 18 0x432121303120321032a88296429621969286617492a382a36172769132a02130612060a831b79387b1a591b471b49874617480a3a0636032a05150212130321076a863a872a832a821a8a3b793b731b7b9a798a7ba87a687b487b387438782a6a8748174 box30336_10_gram29_run0_eq (box30336_10_gram29_run32_eq)

def box30336_10_gram29 : Tree 12 := .close 50 0x432121303120321032a88296429621969286617492a382a36172769132a02130612060a831b79387b1a591b471b49874617480a3a0636032a05150212130321076a863a872a832a821a8a3b793b731b7b9a798a7ba87a687b487b387438782a6a8748174
private theorem box30336_10_gram29_checked : box30336_10_gram29.checkToFrom row30336Orientation.signs (fun _ => false) box30336_10_gram28_left = true :=
  Tree.checkToFrom_close_eq box30336_10_gram29_run (by decide +kernel)

private def box30336_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_10_gram28_right.bind (run row30336Orientation.signs 32 0x21b5b2a521a5b26565a3a26353626532b67132a0612063b8b6a365a360a3a0636052a0515021213063b832a62176a1746174b6a365a353ba63b872a8a3b753b731b7b6a782a6b1a571b4a6947694ba7475a8ba87a687b4876487b387))).map Grid.toRows)
private def box30336_10_gram30_run0 : Option (Grid 12) := box30336_10_gram30_run0Rows.map Grid.ofRows
private theorem box30336_10_gram30_run0_eq : (box30336_10_gram28_right.bind (run row30336Orientation.signs 32 0x21b5b2a521a5b26565a3a26353626532b67132a0612063b8b6a365a360a3a0636052a0515021213063b832a62176a1746174b6a365a353ba63b872a8a3b753b731b7b6a782a6b1a571b4a6947694ba7475a8ba87a687b4876487b387)) = box30336_10_gram30_run0 := by decide +kernel

private def box30336_10_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_10_gram30_run0.bind (run row30336Orientation.signs 14 0x21b5b2a521a5b26565a3a26353626532b67132a0612063b8b6a365a3))).map Grid.toRows)
private def box30336_10_gram30_run32 : Option (Grid 12) := box30336_10_gram30_run32Rows.map Grid.ofRows
private theorem box30336_10_gram30_run32_eq : (box30336_10_gram30_run0.bind (run row30336Orientation.signs 14 0x21b5b2a521a5b26565a3a26353626532b67132a0612063b8b6a365a3)) = box30336_10_gram30_run32 := by decide +kernel

private theorem box30336_10_gram30_run : box30336_10_gram28_right.bind (run row30336Orientation.signs 46 0x21b5b2a521a5b26565a3a26353626532b67132a0612063b8b6a365a360a3a0636052a0515021213063b832a62176a1746174b6a365a353ba63b872a8a3b753b731b7b6a782a6b1a571b4a6947694ba7475a8ba87a687b4876487b387) = box30336_10_gram30_run32 :=
  run_from_eq row30336Orientation.signs 32 14 0x21b5b2a521a5b26565a3a26353626532b67132a0612063b8b6a365a360a3a0636052a0515021213063b832a62176a1746174b6a365a353ba63b872a8a3b753b731b7b6a782a6b1a571b4a6947694ba7475a8ba87a687b4876487b387 box30336_10_gram30_run0_eq (box30336_10_gram30_run32_eq)

def box30336_10_gram30 : Tree 12 := .close 46 0x21b5b2a521a5b26565a3a26353626532b67132a0612063b8b6a365a360a3a0636052a0515021213063b832a62176a1746174b6a365a353ba63b872a8a3b753b731b7b6a782a6b1a571b4a6947694ba7475a8ba87a687b4876487b387
private theorem box30336_10_gram30_checked : box30336_10_gram30.checkToFrom row30336Orientation.signs (fun _ => false) box30336_10_gram28_right = true :=
  Tree.checkToFrom_close_eq box30336_10_gram30_run (by decide +kernel)

def box30336_10_gram28 : Tree 12 := .split 11 0xb1a56184ba7443b781b7ba87b48771a4ba94a974a174 7 8 (103645249932291) box30336_10_gram29 box30336_10_gram30
private theorem box30336_10_gram28_checked : box30336_10_gram28.checkToFrom row30336Orientation.signs (fun _ => false) box30336_10_gram24_right = true :=
  Tree.checkToFrom_split_eq box30336_10_gram28_run box30336_10_gram28_left_eq box30336_10_gram28_right_eq box30336_10_gram29_checked box30336_10_gram30_checked

def box30336_10_gram24 : Tree 12 := .split 4 0xa694a6876487b387 4 7 (-81005383912853) box30336_10_gram25 box30336_10_gram28
private theorem box30336_10_gram24_checked : box30336_10_gram24.checkToFrom row30336Orientation.signs (fun _ => false) box30336_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box30336_10_gram24_run box30336_10_gram24_left_eq box30336_10_gram24_right_eq box30336_10_gram25_checked box30336_10_gram28_checked

def box30336_10_gram16 : Tree 12 := .split 3 0x71a4ba94a974 7 8 (92325316922571) box30336_10_gram17 box30336_10_gram24
private theorem box30336_10_gram16_checked : box30336_10_gram16.checkToFrom row30336Orientation.signs (fun _ => false) box30336_10_gram10_right = true :=
  Tree.checkToFrom_split_eq box30336_10_gram16_run box30336_10_gram16_left_eq box30336_10_gram16_right_eq box30336_10_gram17_checked box30336_10_gram24_checked

def box30336_10_gram10 : Tree 12 := .split 0 0x0 4 7 (-92325316922573) box30336_10_gram11 box30336_10_gram16
private theorem box30336_10_gram10_checked : box30336_10_gram10.checkToFrom row30336Orientation.signs (fun _ => false) box30336_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box30336_10_gram10_run box30336_10_gram10_left_eq box30336_10_gram10_right_eq box30336_10_gram11_checked box30336_10_gram16_checked

def box30336_10_gram8 : Tree 12 := .split 2 0xa19771b4 7 8 (69685450903131) box30336_10_gram9 box30336_10_gram10
private theorem box30336_10_gram8_checked : box30336_10_gram8.checkToFrom row30336Orientation.signs (fun _ => false) box30336_10_gram7_left = true :=
  Tree.checkToFrom_split_eq box30336_10_gram8_run box30336_10_gram8_left_eq box30336_10_gram8_right_eq box30336_10_gram9_checked box30336_10_gram10_checked

private def box30336_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_10_gram7_right.bind (run row30336Orientation.signs 7 0xa97474a9a97474a9a97474a9a974))).map Grid.toRows)
private def box30336_10_gram31_run0 : Option (Grid 12) := box30336_10_gram31_run0Rows.map Grid.ofRows
private theorem box30336_10_gram31_run0_eq : (box30336_10_gram7_right.bind (run row30336Orientation.signs 7 0xa97474a9a97474a9a97474a9a974)) = box30336_10_gram31_run0 := by decide +kernel

private theorem box30336_10_gram31_run : box30336_10_gram7_right.bind (run row30336Orientation.signs 7 0xa97474a9a97474a9a97474a9a974) = box30336_10_gram31_run0 :=
  box30336_10_gram31_run0_eq

def box30336_10_gram31 : Tree 12 := .close 7 0xa97474a9a97474a9a97474a9a974
private theorem box30336_10_gram31_checked : box30336_10_gram31.checkToFrom row30336Orientation.signs (fun _ => false) box30336_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box30336_10_gram31_run (by decide +kernel)

def box30336_10_gram7 : Tree 12 := .split 0 0x0 4 7 (-69685450903132) box30336_10_gram8 box30336_10_gram31
private theorem box30336_10_gram7_checked : box30336_10_gram7.checkToFrom row30336Orientation.signs (fun _ => false) box30336_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box30336_10_gram7_run box30336_10_gram7_left_eq box30336_10_gram7_right_eq box30336_10_gram8_checked box30336_10_gram31_checked

private def box30336_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_10_gram6_right.bind (run row30336Orientation.signs 4 0x76a8a694a6876487))).map Grid.toRows)
private def box30336_10_gram32_run0 : Option (Grid 12) := box30336_10_gram32_run0Rows.map Grid.ofRows
private theorem box30336_10_gram32_run0_eq : (box30336_10_gram6_right.bind (run row30336Orientation.signs 4 0x76a8a694a6876487)) = box30336_10_gram32_run0 := by decide +kernel

private theorem box30336_10_gram32_run : box30336_10_gram6_right.bind (run row30336Orientation.signs 4 0x76a8a694a6876487) = box30336_10_gram32_run0 :=
  box30336_10_gram32_run0_eq

private def box30336_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_10_gram32_run0 0 0 4 7 (-69685450903132) false).map Grid.toRows)
private def box30336_10_gram32_left : Option (Grid 12) := box30336_10_gram32_leftRows.map Grid.ofRows
private theorem box30336_10_gram32_left_eq : splitChild? row30336Orientation.signs box30336_10_gram32_run0 0 0 4 7 (-69685450903132) false = box30336_10_gram32_left := by decide +kernel

private def box30336_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_10_gram32_run0 0 0 4 7 (-69685450903132) true).map Grid.toRows)
private def box30336_10_gram32_right : Option (Grid 12) := box30336_10_gram32_rightRows.map Grid.ofRows
private theorem box30336_10_gram32_right_eq : splitChild? row30336Orientation.signs box30336_10_gram32_run0 0 0 4 7 (-69685450903132) true = box30336_10_gram32_right := by decide +kernel

private def box30336_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_10_gram32_left.bind (run row30336Orientation.signs 14 0x76a872a872a6a876728676a8b38787a682a6a876a694a197648771b4))).map Grid.toRows)
private def box30336_10_gram33_run0 : Option (Grid 12) := box30336_10_gram33_run0Rows.map Grid.ofRows
private theorem box30336_10_gram33_run0_eq : (box30336_10_gram32_left.bind (run row30336Orientation.signs 14 0x76a872a872a6a876728676a8b38787a682a6a876a694a197648771b4)) = box30336_10_gram33_run0 := by decide +kernel

private theorem box30336_10_gram33_run : box30336_10_gram32_left.bind (run row30336Orientation.signs 14 0x76a872a872a6a876728676a8b38787a682a6a876a694a197648771b4) = box30336_10_gram33_run0 :=
  box30336_10_gram33_run0_eq

private def box30336_10_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_10_gram33_run0 0 0 4 7 (-92325316922573) false).map Grid.toRows)
private def box30336_10_gram33_left : Option (Grid 12) := box30336_10_gram33_leftRows.map Grid.ofRows
private theorem box30336_10_gram33_left_eq : splitChild? row30336Orientation.signs box30336_10_gram33_run0 0 0 4 7 (-92325316922573) false = box30336_10_gram33_left := by decide +kernel

private def box30336_10_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_10_gram33_run0 0 0 4 7 (-92325316922573) true).map Grid.toRows)
private def box30336_10_gram33_right : Option (Grid 12) := box30336_10_gram33_rightRows.map Grid.ofRows
private theorem box30336_10_gram33_right_eq : splitChild? row30336Orientation.signs box30336_10_gram33_run0 0 0 4 7 (-92325316922573) true = box30336_10_gram33_right := by decide +kernel

private def box30336_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_10_gram33_left.bind (run row30336Orientation.signs 1 0x8074))).map Grid.toRows)
private def box30336_10_gram34_run0 : Option (Grid 12) := box30336_10_gram34_run0Rows.map Grid.ofRows
private theorem box30336_10_gram34_run0_eq : (box30336_10_gram33_left.bind (run row30336Orientation.signs 1 0x8074)) = box30336_10_gram34_run0 := by decide +kernel

private theorem box30336_10_gram34_run : box30336_10_gram33_left.bind (run row30336Orientation.signs 1 0x8074) = box30336_10_gram34_run0 :=
  box30336_10_gram34_run0_eq

def box30336_10_gram34 : Tree 12 := .close 1 0x8074
private theorem box30336_10_gram34_checked : box30336_10_gram34.checkToFrom row30336Orientation.signs (fun _ => false) box30336_10_gram33_left = true :=
  Tree.checkToFrom_close_eq box30336_10_gram34_run (by decide +kernel)

private def box30336_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_10_gram33_right.bind (run row30336Orientation.signs 22 0x312031b7b3873287217472838732321072a8a28642862176827372a8618481748273321031b7217671a46174))).map Grid.toRows)
private def box30336_10_gram35_run0 : Option (Grid 12) := box30336_10_gram35_run0Rows.map Grid.ofRows
private theorem box30336_10_gram35_run0_eq : (box30336_10_gram33_right.bind (run row30336Orientation.signs 22 0x312031b7b3873287217472838732321072a8a28642862176827372a8618481748273321031b7217671a46174)) = box30336_10_gram35_run0 := by decide +kernel

private theorem box30336_10_gram35_run : box30336_10_gram33_right.bind (run row30336Orientation.signs 22 0x312031b7b3873287217472838732321072a8a28642862176827372a8618481748273321031b7217671a46174) = box30336_10_gram35_run0 :=
  box30336_10_gram35_run0_eq

def box30336_10_gram35 : Tree 12 := .close 22 0x312031b7b3873287217472838732321072a8a28642862176827372a8618481748273321031b7217671a46174
private theorem box30336_10_gram35_checked : box30336_10_gram35.checkToFrom row30336Orientation.signs (fun _ => false) box30336_10_gram33_right = true :=
  Tree.checkToFrom_close_eq box30336_10_gram35_run (by decide +kernel)

def box30336_10_gram33 : Tree 12 := .split 14 0x76a872a872a6a876728676a8b38787a682a6a876a694a197648771b4 4 7 (-92325316922573) box30336_10_gram34 box30336_10_gram35
private theorem box30336_10_gram33_checked : box30336_10_gram33.checkToFrom row30336Orientation.signs (fun _ => false) box30336_10_gram32_left = true :=
  Tree.checkToFrom_split_eq box30336_10_gram33_run box30336_10_gram33_left_eq box30336_10_gram33_right_eq box30336_10_gram34_checked box30336_10_gram35_checked

private def box30336_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_10_gram32_right.bind (run row30336Orientation.signs 7 0xa97474a9a97474a9a97474a9a974))).map Grid.toRows)
private def box30336_10_gram36_run0 : Option (Grid 12) := box30336_10_gram36_run0Rows.map Grid.ofRows
private theorem box30336_10_gram36_run0_eq : (box30336_10_gram32_right.bind (run row30336Orientation.signs 7 0xa97474a9a97474a9a97474a9a974)) = box30336_10_gram36_run0 := by decide +kernel

private theorem box30336_10_gram36_run : box30336_10_gram32_right.bind (run row30336Orientation.signs 7 0xa97474a9a97474a9a97474a9a974) = box30336_10_gram36_run0 :=
  box30336_10_gram36_run0_eq

def box30336_10_gram36 : Tree 12 := .close 7 0xa97474a9a97474a9a97474a9a974
private theorem box30336_10_gram36_checked : box30336_10_gram36.checkToFrom row30336Orientation.signs (fun _ => false) box30336_10_gram32_right = true :=
  Tree.checkToFrom_close_eq box30336_10_gram36_run (by decide +kernel)

def box30336_10_gram32 : Tree 12 := .split 4 0x76a8a694a6876487 4 7 (-69685450903132) box30336_10_gram33 box30336_10_gram36
private theorem box30336_10_gram32_checked : box30336_10_gram32.checkToFrom row30336Orientation.signs (fun _ => false) box30336_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box30336_10_gram32_run box30336_10_gram32_left_eq box30336_10_gram32_right_eq box30336_10_gram33_checked box30336_10_gram36_checked

def box30336_10_gram6 : Tree 12 := .split 2 0x7194a974 7 8 (114965182942012) box30336_10_gram7 box30336_10_gram32
private theorem box30336_10_gram6_checked : box30336_10_gram6.checkToFrom row30336Orientation.signs (fun _ => false) box30336_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box30336_10_gram6_run box30336_10_gram6_left_eq box30336_10_gram6_right_eq box30336_10_gram7_checked box30336_10_gram32_checked

def box30336_10_gram0 : Tree 12 := .split 3 0x53a882a37263 4 7 (-114965182942013) box30336_10_gram1 box30336_10_gram6
private theorem box30336_10_gram0_checked : box30336_10_gram0.checkToFrom row30336Orientation.signs (fun _ => false) box30336_10_start = true :=
  Tree.checkToFrom_split_eq box30336_10_gram0_run box30336_10_gram0_left_eq box30336_10_gram0_right_eq box30336_10_gram1_checked box30336_10_gram6_checked

def box30336_10 : CoherenceTree 12 := .box box30336_10_gram0

theorem box30336_10_checked : box30336_10.withAngles row30336Pattern row30336Orientation.signs row30336Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30336Pattern) (s := row30336Orientation.signs) (cuts := row30336Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box30336_10_gram0)
    box30336_10_start_eq box30336_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
