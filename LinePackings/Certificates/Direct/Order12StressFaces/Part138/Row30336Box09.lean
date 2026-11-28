module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30336 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30336_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30336Pattern row30336Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box30336_9_start : Option (Grid 12) := box30336_9_startRows.map Grid.ofRows
private theorem box30336_9_start_eq : (some (angleStart row30336Pattern row30336Cuts (207112806300908, 207482242207841))) = box30336_9_start := by decide +kernel

private def box30336_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_9_start.bind (run row30336Orientation.signs 3 0x91b482a37263))).map Grid.toRows)
private def box30336_9_gram0_run0 : Option (Grid 12) := box30336_9_gram0_run0Rows.map Grid.ofRows
private theorem box30336_9_gram0_run0_eq : (box30336_9_start.bind (run row30336Orientation.signs 3 0x91b482a37263)) = box30336_9_gram0_run0 := by decide +kernel

private theorem box30336_9_gram0_run : box30336_9_start.bind (run row30336Orientation.signs 3 0x91b482a37263) = box30336_9_gram0_run0 :=
  box30336_9_gram0_run0_eq

private def box30336_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_9_gram0_run0 0 0 4 7 (-114872357371954) false).map Grid.toRows)
private def box30336_9_gram0_left : Option (Grid 12) := box30336_9_gram0_leftRows.map Grid.ofRows
private theorem box30336_9_gram0_left_eq : splitChild? row30336Orientation.signs box30336_9_gram0_run0 0 0 4 7 (-114872357371954) false = box30336_9_gram0_left := by decide +kernel

private def box30336_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_9_gram0_run0 0 0 4 7 (-114872357371954) true).map Grid.toRows)
private def box30336_9_gram0_right : Option (Grid 12) := box30336_9_gram0_rightRows.map Grid.ofRows
private theorem box30336_9_gram0_right_eq : splitChild? row30336Orientation.signs box30336_9_gram0_run0 0 0 4 7 (-114872357371954) true = box30336_9_gram0_right := by decide +kernel

private def box30336_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_9_gram0_left.bind (run row30336Orientation.signs 4 0x75b471b487a4b374))).map Grid.toRows)
private def box30336_9_gram1_run0 : Option (Grid 12) := box30336_9_gram1_run0Rows.map Grid.ofRows
private theorem box30336_9_gram1_run0_eq : (box30336_9_gram0_left.bind (run row30336Orientation.signs 4 0x75b471b487a4b374)) = box30336_9_gram1_run0 := by decide +kernel

private theorem box30336_9_gram1_run : box30336_9_gram0_left.bind (run row30336Orientation.signs 4 0x75b471b487a4b374) = box30336_9_gram1_run0 :=
  box30336_9_gram1_run0_eq

private def box30336_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_9_gram1_run0 0 0 7 8 (81572549180307) false).map Grid.toRows)
private def box30336_9_gram1_left : Option (Grid 12) := box30336_9_gram1_leftRows.map Grid.ofRows
private theorem box30336_9_gram1_left_eq : splitChild? row30336Orientation.signs box30336_9_gram1_run0 0 0 7 8 (81572549180307) false = box30336_9_gram1_left := by decide +kernel

private def box30336_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_9_gram1_run0 0 0 7 8 (81572549180307) true).map Grid.toRows)
private def box30336_9_gram1_right : Option (Grid 12) := box30336_9_gram1_rightRows.map Grid.ofRows
private theorem box30336_9_gram1_right_eq : splitChild? row30336Orientation.signs box30336_9_gram1_run0 0 0 7 8 (81572549180307) true = box30336_9_gram1_right := by decide +kernel

private def box30336_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_9_gram1_left.bind (run row30336Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box30336_9_gram2_run0 : Option (Grid 12) := box30336_9_gram2_run0Rows.map Grid.ofRows
private theorem box30336_9_gram2_run0_eq : (box30336_9_gram1_left.bind (run row30336Orientation.signs 1 0xa1b4)) = box30336_9_gram2_run0 := by decide +kernel

private theorem box30336_9_gram2_run : box30336_9_gram1_left.bind (run row30336Orientation.signs 1 0xa1b4) = box30336_9_gram2_run0 :=
  box30336_9_gram2_run0_eq

private def box30336_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_9_gram2_run0 0 0 4 7 (-160649832626974) false).map Grid.toRows)
private def box30336_9_gram2_left : Option (Grid 12) := box30336_9_gram2_leftRows.map Grid.ofRows
private theorem box30336_9_gram2_left_eq : splitChild? row30336Orientation.signs box30336_9_gram2_run0 0 0 4 7 (-160649832626974) false = box30336_9_gram2_left := by decide +kernel

private def box30336_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_9_gram2_run0 0 0 4 7 (-160649832626974) true).map Grid.toRows)
private def box30336_9_gram2_right : Option (Grid 12) := box30336_9_gram2_rightRows.map Grid.ofRows
private theorem box30336_9_gram2_right_eq : splitChild? row30336Orientation.signs box30336_9_gram2_run0 0 0 4 7 (-160649832626974) true = box30336_9_gram2_right := by decide +kernel

private def box30336_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_9_gram2_left.bind (run row30336Orientation.signs 1 0xb374))).map Grid.toRows)
private def box30336_9_gram3_run0 : Option (Grid 12) := box30336_9_gram3_run0Rows.map Grid.ofRows
private theorem box30336_9_gram3_run0_eq : (box30336_9_gram2_left.bind (run row30336Orientation.signs 1 0xb374)) = box30336_9_gram3_run0 := by decide +kernel

private theorem box30336_9_gram3_run : box30336_9_gram2_left.bind (run row30336Orientation.signs 1 0xb374) = box30336_9_gram3_run0 :=
  box30336_9_gram3_run0_eq

def box30336_9_gram3 : Tree 12 := .close 1 0xb374
private theorem box30336_9_gram3_checked : box30336_9_gram3.checkToFrom row30336Orientation.signs (fun _ => false) box30336_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box30336_9_gram3_run (by decide +kernel)

private def box30336_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_9_gram2_right.bind (run row30336Orientation.signs 32 0x754154a774a571a575b475a474b1547154a7b1a575b471b475a471a474b1ba91b471547154a775b475a471a4ba94a974a17474b1547171a454a7a19771a4a974))).map Grid.toRows)
private def box30336_9_gram4_run0 : Option (Grid 12) := box30336_9_gram4_run0Rows.map Grid.ofRows
private theorem box30336_9_gram4_run0_eq : (box30336_9_gram2_right.bind (run row30336Orientation.signs 32 0x754154a774a571a575b475a474b1547154a7b1a575b471b475a471a474b1ba91b471547154a775b475a471a4ba94a974a17474b1547171a454a7a19771a4a974)) = box30336_9_gram4_run0 := by decide +kernel

private theorem box30336_9_gram4_run : box30336_9_gram2_right.bind (run row30336Orientation.signs 32 0x754154a774a571a575b475a474b1547154a7b1a575b471b475a471a474b1ba91b471547154a775b475a471a4ba94a974a17474b1547171a454a7a19771a4a974) = box30336_9_gram4_run0 :=
  box30336_9_gram4_run0_eq

def box30336_9_gram4 : Tree 12 := .close 32 0x754154a774a571a575b475a474b1547154a7b1a575b471b475a471a474b1ba91b471547154a775b475a471a4ba94a974a17474b1547171a454a7a19771a4a974
private theorem box30336_9_gram4_checked : box30336_9_gram4.checkToFrom row30336Orientation.signs (fun _ => false) box30336_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box30336_9_gram4_run (by decide +kernel)

def box30336_9_gram2 : Tree 12 := .split 1 0xa1b4 4 7 (-160649832626974) box30336_9_gram3 box30336_9_gram4
private theorem box30336_9_gram2_checked : box30336_9_gram2.checkToFrom row30336Orientation.signs (fun _ => false) box30336_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box30336_9_gram2_run box30336_9_gram2_left_eq box30336_9_gram2_right_eq box30336_9_gram3_checked box30336_9_gram4_checked

private def box30336_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_9_gram1_right.bind (run row30336Orientation.signs 32 0x726172414231432121303120321031b772a632a642962196b1a5728571b475a491a471a4ba94a6946184a974817474b1ba917691b971b4715471725187418541213063b892a843b731b7b6a754a7a68782a632a675b491b481b471b491a471a4ba94b694a6946184a974a174817474b1ba917691b971b471547171a4a974a17474b171a4a19771a46184a1988194a984986474a86487))).map Grid.toRows)
private def box30336_9_gram5_run0 : Option (Grid 12) := box30336_9_gram5_run0Rows.map Grid.ofRows
private theorem box30336_9_gram5_run0_eq : (box30336_9_gram1_right.bind (run row30336Orientation.signs 32 0x726172414231432121303120321031b772a632a642962196b1a5728571b475a491a471a4ba94a6946184a974817474b1ba917691b971b4715471725187418541213063b892a843b731b7b6a754a7a68782a632a675b491b481b471b491a471a4ba94b694a6946184a974a174817474b1ba917691b971b471547171a4a974a17474b171a4a19771a46184a1988194a984986474a86487)) = box30336_9_gram5_run0 := by decide +kernel

private def box30336_9_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_9_gram5_run0.bind (run row30336Orientation.signs 32 0x726172414231432121303120321031b772a632a642962196b1a5728571b475a491a471a4ba94a6946184a974817474b1ba917691b971b4715471725187418541213063b892a843b731b7b6a754a7a68782a632a675b4))).map Grid.toRows)
private def box30336_9_gram5_run32 : Option (Grid 12) := box30336_9_gram5_run32Rows.map Grid.ofRows
private theorem box30336_9_gram5_run32_eq : (box30336_9_gram5_run0.bind (run row30336Orientation.signs 32 0x726172414231432121303120321031b772a632a642962196b1a5728571b475a491a471a4ba94a6946184a974817474b1ba917691b971b4715471725187418541213063b892a843b731b7b6a754a7a68782a632a675b4)) = box30336_9_gram5_run32 := by decide +kernel

private def box30336_9_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_9_gram5_run32.bind (run row30336Orientation.signs 11 0x726172414231432121303120321031b772a632a64296))).map Grid.toRows)
private def box30336_9_gram5_run64 : Option (Grid 12) := box30336_9_gram5_run64Rows.map Grid.ofRows
private theorem box30336_9_gram5_run64_eq : (box30336_9_gram5_run32.bind (run row30336Orientation.signs 11 0x726172414231432121303120321031b772a632a64296)) = box30336_9_gram5_run64 := by decide +kernel

private theorem box30336_9_gram5_run : box30336_9_gram1_right.bind (run row30336Orientation.signs 75 0x726172414231432121303120321031b772a632a642962196b1a5728571b475a491a471a4ba94a6946184a974817474b1ba917691b971b4715471725187418541213063b892a843b731b7b6a754a7a68782a632a675b491b481b471b491a471a4ba94b694a6946184a974a174817474b1ba917691b971b471547171a4a974a17474b171a4a19771a46184a1988194a984986474a86487) = box30336_9_gram5_run64 :=
  run_from_eq row30336Orientation.signs 32 43 0x726172414231432121303120321031b772a632a642962196b1a5728571b475a491a471a4ba94a6946184a974817474b1ba917691b971b4715471725187418541213063b892a843b731b7b6a754a7a68782a632a675b491b481b471b491a471a4ba94b694a6946184a974a174817474b1ba917691b971b471547171a4a974a17474b171a4a19771a46184a1988194a984986474a86487 box30336_9_gram5_run0_eq (run_from_eq row30336Orientation.signs 32 11 0x726172414231432121303120321031b772a632a642962196b1a5728571b475a491a471a4ba94a6946184a974817474b1ba917691b971b4715471725187418541213063b892a843b731b7b6a754a7a68782a632a675b4 box30336_9_gram5_run32_eq (box30336_9_gram5_run64_eq))

def box30336_9_gram5 : Tree 12 := .close 75 0x726172414231432121303120321031b772a632a642962196b1a5728571b475a491a471a4ba94a6946184a974817474b1ba917691b971b4715471725187418541213063b892a843b731b7b6a754a7a68782a632a675b491b481b471b491a471a4ba94b694a6946184a974a174817474b1ba917691b971b471547171a4a974a17474b171a4a19771a46184a1988194a984986474a86487
private theorem box30336_9_gram5_checked : box30336_9_gram5.checkToFrom row30336Orientation.signs (fun _ => false) box30336_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box30336_9_gram5_run (by decide +kernel)

def box30336_9_gram1 : Tree 12 := .split 4 0x75b471b487a4b374 7 8 (81572549180307) box30336_9_gram2 box30336_9_gram5
private theorem box30336_9_gram1_checked : box30336_9_gram1.checkToFrom row30336Orientation.signs (fun _ => false) box30336_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box30336_9_gram1_run box30336_9_gram1_left_eq box30336_9_gram1_right_eq box30336_9_gram2_checked box30336_9_gram5_checked

private def box30336_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_9_gram0_right.bind (run row30336Orientation.signs 1 0xa974))).map Grid.toRows)
private def box30336_9_gram6_run0 : Option (Grid 12) := box30336_9_gram6_run0Rows.map Grid.ofRows
private theorem box30336_9_gram6_run0_eq : (box30336_9_gram0_right.bind (run row30336Orientation.signs 1 0xa974)) = box30336_9_gram6_run0 := by decide +kernel

private theorem box30336_9_gram6_run : box30336_9_gram0_right.bind (run row30336Orientation.signs 1 0xa974) = box30336_9_gram6_run0 :=
  box30336_9_gram6_run0_eq

private def box30336_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_9_gram6_run0 0 0 7 8 (114872357371953) false).map Grid.toRows)
private def box30336_9_gram6_left : Option (Grid 12) := box30336_9_gram6_leftRows.map Grid.ofRows
private theorem box30336_9_gram6_left_eq : splitChild? row30336Orientation.signs box30336_9_gram6_run0 0 0 7 8 (114872357371953) false = box30336_9_gram6_left := by decide +kernel

private def box30336_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_9_gram6_run0 0 0 7 8 (114872357371953) true).map Grid.toRows)
private def box30336_9_gram6_right : Option (Grid 12) := box30336_9_gram6_rightRows.map Grid.ofRows
private theorem box30336_9_gram6_right_eq : splitChild? row30336Orientation.signs box30336_9_gram6_run0 0 0 7 8 (114872357371953) true = box30336_9_gram6_right := by decide +kernel

private theorem box30336_9_gram7_run : box30336_9_gram6_left.bind (run row30336Orientation.signs 0 0x0) = box30336_9_gram6_left :=
  run_from_zero row30336Orientation.signs 0 box30336_9_gram6_left

private def box30336_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_9_gram6_left 0 0 4 7 (-69094882116934) false).map Grid.toRows)
private def box30336_9_gram7_left : Option (Grid 12) := box30336_9_gram7_leftRows.map Grid.ofRows
private theorem box30336_9_gram7_left_eq : splitChild? row30336Orientation.signs box30336_9_gram6_left 0 0 4 7 (-69094882116934) false = box30336_9_gram7_left := by decide +kernel

private def box30336_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_9_gram6_left 0 0 4 7 (-69094882116934) true).map Grid.toRows)
private def box30336_9_gram7_right : Option (Grid 12) := box30336_9_gram7_rightRows.map Grid.ofRows
private theorem box30336_9_gram7_right_eq : splitChild? row30336Orientation.signs box30336_9_gram6_left 0 0 4 7 (-69094882116934) true = box30336_9_gram7_right := by decide +kernel

private def box30336_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_9_gram7_left.bind (run row30336Orientation.signs 6 0xa19771a4a1b471b4ba94a974))).map Grid.toRows)
private def box30336_9_gram8_run0 : Option (Grid 12) := box30336_9_gram8_run0Rows.map Grid.ofRows
private theorem box30336_9_gram8_run0_eq : (box30336_9_gram7_left.bind (run row30336Orientation.signs 6 0xa19771a4a1b471b4ba94a974)) = box30336_9_gram8_run0 := by decide +kernel

private theorem box30336_9_gram8_run : box30336_9_gram7_left.bind (run row30336Orientation.signs 6 0xa19771a4a1b471b4ba94a974) = box30336_9_gram8_run0 :=
  box30336_9_gram8_run0_eq

private def box30336_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_9_gram8_run0 0 0 7 8 (69094882116933) false).map Grid.toRows)
private def box30336_9_gram8_left : Option (Grid 12) := box30336_9_gram8_leftRows.map Grid.ofRows
private theorem box30336_9_gram8_left_eq : splitChild? row30336Orientation.signs box30336_9_gram8_run0 0 0 7 8 (69094882116933) false = box30336_9_gram8_left := by decide +kernel

private def box30336_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_9_gram8_run0 0 0 7 8 (69094882116933) true).map Grid.toRows)
private def box30336_9_gram8_right : Option (Grid 12) := box30336_9_gram8_rightRows.map Grid.ofRows
private theorem box30336_9_gram8_right_eq : splitChild? row30336Orientation.signs box30336_9_gram8_run0 0 0 7 8 (69094882116933) true = box30336_9_gram8_right := by decide +kernel

private def box30336_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_9_gram8_left.bind (run row30336Orientation.signs 11 0xb38787b3b38787b3b38787b3b38787b3b38787b3b387))).map Grid.toRows)
private def box30336_9_gram9_run0 : Option (Grid 12) := box30336_9_gram9_run0Rows.map Grid.ofRows
private theorem box30336_9_gram9_run0_eq : (box30336_9_gram8_left.bind (run row30336Orientation.signs 11 0xb38787b3b38787b3b38787b3b38787b3b38787b3b387)) = box30336_9_gram9_run0 := by decide +kernel

private theorem box30336_9_gram9_run : box30336_9_gram8_left.bind (run row30336Orientation.signs 11 0xb38787b3b38787b3b38787b3b38787b3b38787b3b387) = box30336_9_gram9_run0 :=
  box30336_9_gram9_run0_eq

def box30336_9_gram9 : Tree 12 := .close 11 0xb38787b3b38787b3b38787b3b38787b3b38787b3b387
private theorem box30336_9_gram9_checked : box30336_9_gram9.checkToFrom row30336Orientation.signs (fun _ => false) box30336_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box30336_9_gram9_run (by decide +kernel)

private def box30336_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_9_gram8_right.bind (run row30336Orientation.signs 2 0xa6876487))).map Grid.toRows)
private def box30336_9_gram10_run0 : Option (Grid 12) := box30336_9_gram10_run0Rows.map Grid.ofRows
private theorem box30336_9_gram10_run0_eq : (box30336_9_gram8_right.bind (run row30336Orientation.signs 2 0xa6876487)) = box30336_9_gram10_run0 := by decide +kernel

private theorem box30336_9_gram10_run : box30336_9_gram8_right.bind (run row30336Orientation.signs 2 0xa6876487) = box30336_9_gram10_run0 :=
  box30336_9_gram10_run0_eq

private def box30336_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_9_gram10_run0 0 0 4 7 (-91983619744444) false).map Grid.toRows)
private def box30336_9_gram10_left : Option (Grid 12) := box30336_9_gram10_leftRows.map Grid.ofRows
private theorem box30336_9_gram10_left_eq : splitChild? row30336Orientation.signs box30336_9_gram10_run0 0 0 4 7 (-91983619744444) false = box30336_9_gram10_left := by decide +kernel

private def box30336_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_9_gram10_run0 0 0 4 7 (-91983619744444) true).map Grid.toRows)
private def box30336_9_gram10_right : Option (Grid 12) := box30336_9_gram10_rightRows.map Grid.ofRows
private theorem box30336_9_gram10_right_eq : splitChild? row30336Orientation.signs box30336_9_gram10_run0 0 0 4 7 (-91983619744444) true = box30336_9_gram10_right := by decide +kernel

private def box30336_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_9_gram10_left.bind (run row30336Orientation.signs 10 0xa17482a671b4ba94a694b471648791a471a4a974))).map Grid.toRows)
private def box30336_9_gram11_run0 : Option (Grid 12) := box30336_9_gram11_run0Rows.map Grid.ofRows
private theorem box30336_9_gram11_run0_eq : (box30336_9_gram10_left.bind (run row30336Orientation.signs 10 0xa17482a671b4ba94a694b471648791a471a4a974)) = box30336_9_gram11_run0 := by decide +kernel

private theorem box30336_9_gram11_run : box30336_9_gram10_left.bind (run row30336Orientation.signs 10 0xa17482a671b4ba94a694b471648791a471a4a974) = box30336_9_gram11_run0 :=
  box30336_9_gram11_run0_eq

private def box30336_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_9_gram11_run0 0 0 7 8 (91983619744443) false).map Grid.toRows)
private def box30336_9_gram11_left : Option (Grid 12) := box30336_9_gram11_leftRows.map Grid.ofRows
private theorem box30336_9_gram11_left_eq : splitChild? row30336Orientation.signs box30336_9_gram11_run0 0 0 7 8 (91983619744443) false = box30336_9_gram11_left := by decide +kernel

private def box30336_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_9_gram11_run0 0 0 7 8 (91983619744443) true).map Grid.toRows)
private def box30336_9_gram11_right : Option (Grid 12) := box30336_9_gram11_rightRows.map Grid.ofRows
private theorem box30336_9_gram11_right_eq : splitChild? row30336Orientation.signs box30336_9_gram11_run0 0 0 7 8 (91983619744443) true = box30336_9_gram11_right := by decide +kernel

private def box30336_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_9_gram11_left.bind (run row30336Orientation.signs 4 0xa3b781b7ba87b387))).map Grid.toRows)
private def box30336_9_gram12_run0 : Option (Grid 12) := box30336_9_gram12_run0Rows.map Grid.ofRows
private theorem box30336_9_gram12_run0_eq : (box30336_9_gram11_left.bind (run row30336Orientation.signs 4 0xa3b781b7ba87b387)) = box30336_9_gram12_run0 := by decide +kernel

private theorem box30336_9_gram12_run : box30336_9_gram11_left.bind (run row30336Orientation.signs 4 0xa3b781b7ba87b387) = box30336_9_gram12_run0 :=
  box30336_9_gram12_run0_eq

private def box30336_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_9_gram12_run0 0 0 4 7 (-103427988558199) false).map Grid.toRows)
private def box30336_9_gram12_left : Option (Grid 12) := box30336_9_gram12_leftRows.map Grid.ofRows
private theorem box30336_9_gram12_left_eq : splitChild? row30336Orientation.signs box30336_9_gram12_run0 0 0 4 7 (-103427988558199) false = box30336_9_gram12_left := by decide +kernel

private def box30336_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_9_gram12_run0 0 0 4 7 (-103427988558199) true).map Grid.toRows)
private def box30336_9_gram12_right : Option (Grid 12) := box30336_9_gram12_rightRows.map Grid.ofRows
private theorem box30336_9_gram12_right_eq : splitChild? row30336Orientation.signs box30336_9_gram12_run0 0 0 4 7 (-103427988558199) true = box30336_9_gram12_right := by decide +kernel

private def box30336_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_9_gram12_left.bind (run row30336Orientation.signs 24 0x716276917291213092a872a821a881b731b798a782a632a6b1a571b491a471a4ba94a6946184ba74a97498748174b471))).map Grid.toRows)
private def box30336_9_gram13_run0 : Option (Grid 12) := box30336_9_gram13_run0Rows.map Grid.ofRows
private theorem box30336_9_gram13_run0_eq : (box30336_9_gram12_left.bind (run row30336Orientation.signs 24 0x716276917291213092a872a821a881b731b798a782a632a6b1a571b491a471a4ba94a6946184ba74a97498748174b471)) = box30336_9_gram13_run0 := by decide +kernel

private theorem box30336_9_gram13_run : box30336_9_gram12_left.bind (run row30336Orientation.signs 24 0x716276917291213092a872a821a881b731b798a782a632a6b1a571b491a471a4ba94a6946184ba74a97498748174b471) = box30336_9_gram13_run0 :=
  box30336_9_gram13_run0_eq

def box30336_9_gram13 : Tree 12 := .close 24 0x716276917291213092a872a821a881b731b798a782a632a6b1a571b491a471a4ba94a6946184ba74a97498748174b471
private theorem box30336_9_gram13_checked : box30336_9_gram13.checkToFrom row30336Orientation.signs (fun _ => false) box30336_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box30336_9_gram13_run (by decide +kernel)

private def box30336_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_9_gram12_right.bind (run row30336Orientation.signs 32 0x21969286618482a381a26172769172919271725132a02130612072a832a8a3b731b782a6b1a575b4ba94a8946184987460a26032b4715471a0515021213032a821a8a3b781b731b7b9a798a7ba8782a6b1a591a471a4a694a974a874a174))).map Grid.toRows)
private def box30336_9_gram14_run0 : Option (Grid 12) := box30336_9_gram14_run0Rows.map Grid.ofRows
private theorem box30336_9_gram14_run0_eq : (box30336_9_gram12_right.bind (run row30336Orientation.signs 32 0x21969286618482a381a26172769172919271725132a02130612072a832a8a3b731b782a6b1a575b4ba94a8946184987460a26032b4715471a0515021213032a821a8a3b781b731b7b9a798a7ba8782a6b1a591a471a4a694a974a874a174)) = box30336_9_gram14_run0 := by decide +kernel

private def box30336_9_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_9_gram14_run0.bind (run row30336Orientation.signs 15 0x21969286618482a381a26172769172919271725132a02130612072a832a8))).map Grid.toRows)
private def box30336_9_gram14_run32 : Option (Grid 12) := box30336_9_gram14_run32Rows.map Grid.ofRows
private theorem box30336_9_gram14_run32_eq : (box30336_9_gram14_run0.bind (run row30336Orientation.signs 15 0x21969286618482a381a26172769172919271725132a02130612072a832a8)) = box30336_9_gram14_run32 := by decide +kernel

private theorem box30336_9_gram14_run : box30336_9_gram12_right.bind (run row30336Orientation.signs 47 0x21969286618482a381a26172769172919271725132a02130612072a832a8a3b731b782a6b1a575b4ba94a8946184987460a26032b4715471a0515021213032a821a8a3b781b731b7b9a798a7ba8782a6b1a591a471a4a694a974a874a174) = box30336_9_gram14_run32 :=
  run_from_eq row30336Orientation.signs 32 15 0x21969286618482a381a26172769172919271725132a02130612072a832a8a3b731b782a6b1a575b4ba94a8946184987460a26032b4715471a0515021213032a821a8a3b781b731b7b9a798a7ba8782a6b1a591a471a4a694a974a874a174 box30336_9_gram14_run0_eq (box30336_9_gram14_run32_eq)

def box30336_9_gram14 : Tree 12 := .close 47 0x21969286618482a381a26172769172919271725132a02130612072a832a8a3b731b782a6b1a575b4ba94a8946184987460a26032b4715471a0515021213032a821a8a3b781b731b7b9a798a7ba8782a6b1a591a471a4a694a974a874a174
private theorem box30336_9_gram14_checked : box30336_9_gram14.checkToFrom row30336Orientation.signs (fun _ => false) box30336_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box30336_9_gram14_run (by decide +kernel)

def box30336_9_gram12 : Tree 12 := .split 4 0xa3b781b7ba87b387 4 7 (-103427988558199) box30336_9_gram13 box30336_9_gram14
private theorem box30336_9_gram12_checked : box30336_9_gram12.checkToFrom row30336Orientation.signs (fun _ => false) box30336_9_gram11_left = true :=
  Tree.checkToFrom_split_eq box30336_9_gram12_run box30336_9_gram12_left_eq box30336_9_gram12_right_eq box30336_9_gram13_checked box30336_9_gram14_checked

private def box30336_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_9_gram11_right.bind (run row30336Orientation.signs 32 0x217621a572838273a26361a26172a632769132a02130612063b872a632a62176a07660a3708380a260a26032b6917691a0515021213063b872a831b7b6a782a632a62176b1a5b694a6947694618472a8a3b781b7b9a7ba87a6876487b3878174))).map Grid.toRows)
private def box30336_9_gram15_run0 : Option (Grid 12) := box30336_9_gram15_run0Rows.map Grid.ofRows
private theorem box30336_9_gram15_run0_eq : (box30336_9_gram11_right.bind (run row30336Orientation.signs 32 0x217621a572838273a26361a26172a632769132a02130612063b872a632a62176a07660a3708380a260a26032b6917691a0515021213063b872a831b7b6a782a632a62176b1a5b694a6947694618472a8a3b781b7b9a7ba87a6876487b3878174)) = box30336_9_gram15_run0 := by decide +kernel

private def box30336_9_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_9_gram15_run0.bind (run row30336Orientation.signs 16 0x217621a572838273a26361a26172a632769132a02130612063b872a632a62176))).map Grid.toRows)
private def box30336_9_gram15_run32 : Option (Grid 12) := box30336_9_gram15_run32Rows.map Grid.ofRows
private theorem box30336_9_gram15_run32_eq : (box30336_9_gram15_run0.bind (run row30336Orientation.signs 16 0x217621a572838273a26361a26172a632769132a02130612063b872a632a62176)) = box30336_9_gram15_run32 := by decide +kernel

private theorem box30336_9_gram15_run : box30336_9_gram11_right.bind (run row30336Orientation.signs 48 0x217621a572838273a26361a26172a632769132a02130612063b872a632a62176a07660a3708380a260a26032b6917691a0515021213063b872a831b7b6a782a632a62176b1a5b694a6947694618472a8a3b781b7b9a7ba87a6876487b3878174) = box30336_9_gram15_run32 :=
  run_from_eq row30336Orientation.signs 32 16 0x217621a572838273a26361a26172a632769132a02130612063b872a632a62176a07660a3708380a260a26032b6917691a0515021213063b872a831b7b6a782a632a62176b1a5b694a6947694618472a8a3b781b7b9a7ba87a6876487b3878174 box30336_9_gram15_run0_eq (box30336_9_gram15_run32_eq)

def box30336_9_gram15 : Tree 12 := .close 48 0x217621a572838273a26361a26172a632769132a02130612063b872a632a62176a07660a3708380a260a26032b6917691a0515021213063b872a831b7b6a782a632a62176b1a5b694a6947694618472a8a3b781b7b9a7ba87a6876487b3878174
private theorem box30336_9_gram15_checked : box30336_9_gram15.checkToFrom row30336Orientation.signs (fun _ => false) box30336_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box30336_9_gram15_run (by decide +kernel)

def box30336_9_gram11 : Tree 12 := .split 10 0xa17482a671b4ba94a694b471648791a471a4a974 7 8 (91983619744443) box30336_9_gram12 box30336_9_gram15
private theorem box30336_9_gram11_checked : box30336_9_gram11.checkToFrom row30336Orientation.signs (fun _ => false) box30336_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box30336_9_gram11_run box30336_9_gram11_left_eq box30336_9_gram11_right_eq box30336_9_gram12_checked box30336_9_gram15_checked

private def box30336_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_9_gram10_right.bind (run row30336Orientation.signs 2 0xba94a974))).map Grid.toRows)
private def box30336_9_gram16_run0 : Option (Grid 12) := box30336_9_gram16_run0Rows.map Grid.ofRows
private theorem box30336_9_gram16_run0_eq : (box30336_9_gram10_right.bind (run row30336Orientation.signs 2 0xba94a974)) = box30336_9_gram16_run0 := by decide +kernel

private theorem box30336_9_gram16_run : box30336_9_gram10_right.bind (run row30336Orientation.signs 2 0xba94a974) = box30336_9_gram16_run0 :=
  box30336_9_gram16_run0_eq

private def box30336_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_9_gram16_run0 0 0 7 8 (91983619744443) false).map Grid.toRows)
private def box30336_9_gram16_left : Option (Grid 12) := box30336_9_gram16_leftRows.map Grid.ofRows
private theorem box30336_9_gram16_left_eq : splitChild? row30336Orientation.signs box30336_9_gram16_run0 0 0 7 8 (91983619744443) false = box30336_9_gram16_left := by decide +kernel

private def box30336_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_9_gram16_run0 0 0 7 8 (91983619744443) true).map Grid.toRows)
private def box30336_9_gram16_right : Option (Grid 12) := box30336_9_gram16_rightRows.map Grid.ofRows
private theorem box30336_9_gram16_right_eq : splitChild? row30336Orientation.signs box30336_9_gram16_run0 0 0 7 8 (91983619744443) true = box30336_9_gram16_right := by decide +kernel

private def box30336_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_9_gram16_left.bind (run row30336Orientation.signs 3 0x98a7b387a874))).map Grid.toRows)
private def box30336_9_gram17_run0 : Option (Grid 12) := box30336_9_gram17_run0Rows.map Grid.ofRows
private theorem box30336_9_gram17_run0_eq : (box30336_9_gram16_left.bind (run row30336Orientation.signs 3 0x98a7b387a874)) = box30336_9_gram17_run0 := by decide +kernel

private theorem box30336_9_gram17_run : box30336_9_gram16_left.bind (run row30336Orientation.signs 3 0x98a7b387a874) = box30336_9_gram17_run0 :=
  box30336_9_gram17_run0_eq

private def box30336_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_9_gram17_run0 0 0 4 7 (-80539250930689) false).map Grid.toRows)
private def box30336_9_gram17_left : Option (Grid 12) := box30336_9_gram17_leftRows.map Grid.ofRows
private theorem box30336_9_gram17_left_eq : splitChild? row30336Orientation.signs box30336_9_gram17_run0 0 0 4 7 (-80539250930689) false = box30336_9_gram17_left := by decide +kernel

private def box30336_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_9_gram17_run0 0 0 4 7 (-80539250930689) true).map Grid.toRows)
private def box30336_9_gram17_right : Option (Grid 12) := box30336_9_gram17_rightRows.map Grid.ofRows
private theorem box30336_9_gram17_right_eq : splitChild? row30336Orientation.signs box30336_9_gram17_run0 0 0 4 7 (-80539250930689) true = box30336_9_gram17_right := by decide +kernel

private def box30336_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_9_gram17_left.bind (run row30336Orientation.signs 32 0x321032a88296219692869284618482a381a26172769142712130321072a832a821a88296429692869284618482a342712130321072a832a821a88296429682a392712130321072a832a821a8829692712130612072a832a8829682a36032321092a821a8829692a882964251213092a832a821a88296a174817454a1547192a8a3b731b78296b1a575b471b47694ba74a17492a8b487648782a671b491a471a4a894a694a9749874))).map Grid.toRows)
private def box30336_9_gram18_run0 : Option (Grid 12) := box30336_9_gram18_run0Rows.map Grid.ofRows
private theorem box30336_9_gram18_run0_eq : (box30336_9_gram17_left.bind (run row30336Orientation.signs 32 0x321032a88296219692869284618482a381a26172769142712130321072a832a821a88296429692869284618482a342712130321072a832a821a88296429682a392712130321072a832a821a8829692712130612072a832a8829682a36032321092a821a8829692a882964251213092a832a821a88296a174817454a1547192a8a3b731b78296b1a575b471b47694ba74a17492a8b487648782a671b491a471a4a894a694a9749874)) = box30336_9_gram18_run0 := by decide +kernel

private def box30336_9_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_9_gram18_run0.bind (run row30336Orientation.signs 32 0x321032a88296219692869284618482a381a26172769142712130321072a832a821a88296429692869284618482a342712130321072a832a821a88296429682a392712130321072a832a821a8829692712130612072a832a8829682a36032321092a821a8829692a8))).map Grid.toRows)
private def box30336_9_gram18_run32 : Option (Grid 12) := box30336_9_gram18_run32Rows.map Grid.ofRows
private theorem box30336_9_gram18_run32_eq : (box30336_9_gram18_run0.bind (run row30336Orientation.signs 32 0x321032a88296219692869284618482a381a26172769142712130321072a832a821a88296429692869284618482a342712130321072a832a821a88296429682a392712130321072a832a821a8829692712130612072a832a8829682a36032321092a821a8829692a8)) = box30336_9_gram18_run32 := by decide +kernel

private def box30336_9_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_9_gram18_run32.bind (run row30336Orientation.signs 20 0x321032a88296219692869284618482a381a26172769142712130321072a832a821a8829642969286))).map Grid.toRows)
private def box30336_9_gram18_run64 : Option (Grid 12) := box30336_9_gram18_run64Rows.map Grid.ofRows
private theorem box30336_9_gram18_run64_eq : (box30336_9_gram18_run32.bind (run row30336Orientation.signs 20 0x321032a88296219692869284618482a381a26172769142712130321072a832a821a8829642969286)) = box30336_9_gram18_run64 := by decide +kernel

private theorem box30336_9_gram18_run : box30336_9_gram17_left.bind (run row30336Orientation.signs 84 0x321032a88296219692869284618482a381a26172769142712130321072a832a821a88296429692869284618482a342712130321072a832a821a88296429682a392712130321072a832a821a8829692712130612072a832a8829682a36032321092a821a8829692a882964251213092a832a821a88296a174817454a1547192a8a3b731b78296b1a575b471b47694ba74a17492a8b487648782a671b491a471a4a894a694a9749874) = box30336_9_gram18_run64 :=
  run_from_eq row30336Orientation.signs 32 52 0x321032a88296219692869284618482a381a26172769142712130321072a832a821a88296429692869284618482a342712130321072a832a821a88296429682a392712130321072a832a821a8829692712130612072a832a8829682a36032321092a821a8829692a882964251213092a832a821a88296a174817454a1547192a8a3b731b78296b1a575b471b47694ba74a17492a8b487648782a671b491a471a4a894a694a9749874 box30336_9_gram18_run0_eq (run_from_eq row30336Orientation.signs 32 20 0x321032a88296219692869284618482a381a26172769142712130321072a832a821a88296429692869284618482a342712130321072a832a821a88296429682a392712130321072a832a821a8829692712130612072a832a8829682a36032321092a821a8829692a8 box30336_9_gram18_run32_eq (box30336_9_gram18_run64_eq))

def box30336_9_gram18 : Tree 12 := .close 84 0x321032a88296219692869284618482a381a26172769142712130321072a832a821a88296429692869284618482a342712130321072a832a821a88296429682a392712130321072a832a821a8829692712130612072a832a8829682a36032321092a821a8829692a882964251213092a832a821a88296a174817454a1547192a8a3b731b78296b1a575b471b47694ba74a17492a8b487648782a671b491a471a4a894a694a9749874
private theorem box30336_9_gram18_checked : box30336_9_gram18.checkToFrom row30336Orientation.signs (fun _ => false) box30336_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box30336_9_gram18_run (by decide +kernel)

private def box30336_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_9_gram17_right.bind (run row30336Orientation.signs 30 0x92a8829692a8829692a8829692a8829692a8829692a8829692a8829692a8829692a8829692a88296a174b1a571b4ba7492a8b48771a4a894a9749874))).map Grid.toRows)
private def box30336_9_gram19_run0 : Option (Grid 12) := box30336_9_gram19_run0Rows.map Grid.ofRows
private theorem box30336_9_gram19_run0_eq : (box30336_9_gram17_right.bind (run row30336Orientation.signs 30 0x92a8829692a8829692a8829692a8829692a8829692a8829692a8829692a8829692a8829692a88296a174b1a571b4ba7492a8b48771a4a894a9749874)) = box30336_9_gram19_run0 := by decide +kernel

private theorem box30336_9_gram19_run : box30336_9_gram17_right.bind (run row30336Orientation.signs 30 0x92a8829692a8829692a8829692a8829692a8829692a8829692a8829692a8829692a8829692a88296a174b1a571b4ba7492a8b48771a4a894a9749874) = box30336_9_gram19_run0 :=
  box30336_9_gram19_run0_eq

private def box30336_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_9_gram19_run0 0 0 7 8 (80539250930688) false).map Grid.toRows)
private def box30336_9_gram19_left : Option (Grid 12) := box30336_9_gram19_leftRows.map Grid.ofRows
private theorem box30336_9_gram19_left_eq : splitChild? row30336Orientation.signs box30336_9_gram19_run0 0 0 7 8 (80539250930688) false = box30336_9_gram19_left := by decide +kernel

private def box30336_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_9_gram19_run0 0 0 7 8 (80539250930688) true).map Grid.toRows)
private def box30336_9_gram19_right : Option (Grid 12) := box30336_9_gram19_rightRows.map Grid.ofRows
private theorem box30336_9_gram19_right_eq : splitChild? row30336Orientation.signs box30336_9_gram19_run0 0 0 7 8 (80539250930688) true = box30336_9_gram19_right := by decide +kernel

private def box30336_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_9_gram19_left.bind (run row30336Orientation.signs 24 0x9286928482a34271423121303120321031b972a832a821a8a3b7b9a7ba87b38793874387829642969286a89498748174))).map Grid.toRows)
private def box30336_9_gram20_run0 : Option (Grid 12) := box30336_9_gram20_run0Rows.map Grid.ofRows
private theorem box30336_9_gram20_run0_eq : (box30336_9_gram19_left.bind (run row30336Orientation.signs 24 0x9286928482a34271423121303120321031b972a832a821a8a3b7b9a7ba87b38793874387829642969286a89498748174)) = box30336_9_gram20_run0 := by decide +kernel

private theorem box30336_9_gram20_run : box30336_9_gram19_left.bind (run row30336Orientation.signs 24 0x9286928482a34271423121303120321031b972a832a821a8a3b7b9a7ba87b38793874387829642969286a89498748174) = box30336_9_gram20_run0 :=
  box30336_9_gram20_run0_eq

def box30336_9_gram20 : Tree 12 := .close 24 0x9286928482a34271423121303120321031b972a832a821a8a3b7b9a7ba87b38793874387829642969286a89498748174
private theorem box30336_9_gram20_checked : box30336_9_gram20.checkToFrom row30336Orientation.signs (fun _ => false) box30336_9_gram19_left = true :=
  Tree.checkToFrom_close_eq box30336_9_gram20_run (by decide +kernel)

private def box30336_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_9_gram19_right.bind (run row30336Orientation.signs 25 0x432121303120321032a8219831b7829642969286b1a592a382a3321032a821a86498a3b731b7ba87b3879387438798748174))).map Grid.toRows)
private def box30336_9_gram21_run0 : Option (Grid 12) := box30336_9_gram21_run0Rows.map Grid.ofRows
private theorem box30336_9_gram21_run0_eq : (box30336_9_gram19_right.bind (run row30336Orientation.signs 25 0x432121303120321032a8219831b7829642969286b1a592a382a3321032a821a86498a3b731b7ba87b3879387438798748174)) = box30336_9_gram21_run0 := by decide +kernel

private theorem box30336_9_gram21_run : box30336_9_gram19_right.bind (run row30336Orientation.signs 25 0x432121303120321032a8219831b7829642969286b1a592a382a3321032a821a86498a3b731b7ba87b3879387438798748174) = box30336_9_gram21_run0 :=
  box30336_9_gram21_run0_eq

def box30336_9_gram21 : Tree 12 := .close 25 0x432121303120321032a8219831b7829642969286b1a592a382a3321032a821a86498a3b731b7ba87b3879387438798748174
private theorem box30336_9_gram21_checked : box30336_9_gram21.checkToFrom row30336Orientation.signs (fun _ => false) box30336_9_gram19_right = true :=
  Tree.checkToFrom_close_eq box30336_9_gram21_run (by decide +kernel)

def box30336_9_gram19 : Tree 12 := .split 30 0x92a8829692a8829692a8829692a8829692a8829692a8829692a8829692a8829692a8829692a88296a174b1a571b4ba7492a8b48771a4a894a9749874 7 8 (80539250930688) box30336_9_gram20 box30336_9_gram21
private theorem box30336_9_gram19_checked : box30336_9_gram19.checkToFrom row30336Orientation.signs (fun _ => false) box30336_9_gram17_right = true :=
  Tree.checkToFrom_split_eq box30336_9_gram19_run box30336_9_gram19_left_eq box30336_9_gram19_right_eq box30336_9_gram20_checked box30336_9_gram21_checked

def box30336_9_gram17 : Tree 12 := .split 3 0x98a7b387a874 4 7 (-80539250930689) box30336_9_gram18 box30336_9_gram19
private theorem box30336_9_gram17_checked : box30336_9_gram17.checkToFrom row30336Orientation.signs (fun _ => false) box30336_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box30336_9_gram17_run box30336_9_gram17_left_eq box30336_9_gram17_right_eq box30336_9_gram18_checked box30336_9_gram19_checked

private def box30336_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_9_gram16_right.bind (run row30336Orientation.signs 6 0x82a6a69475a8a6876487b387))).map Grid.toRows)
private def box30336_9_gram22_run0 : Option (Grid 12) := box30336_9_gram22_run0Rows.map Grid.ofRows
private theorem box30336_9_gram22_run0_eq : (box30336_9_gram16_right.bind (run row30336Orientation.signs 6 0x82a6a69475a8a6876487b387)) = box30336_9_gram22_run0 := by decide +kernel

private theorem box30336_9_gram22_run : box30336_9_gram16_right.bind (run row30336Orientation.signs 6 0x82a6a69475a8a6876487b387) = box30336_9_gram22_run0 :=
  box30336_9_gram22_run0_eq

private def box30336_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_9_gram22_run0 0 0 4 7 (-80539250930689) false).map Grid.toRows)
private def box30336_9_gram22_left : Option (Grid 12) := box30336_9_gram22_leftRows.map Grid.ofRows
private theorem box30336_9_gram22_left_eq : splitChild? row30336Orientation.signs box30336_9_gram22_run0 0 0 4 7 (-80539250930689) false = box30336_9_gram22_left := by decide +kernel

private def box30336_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_9_gram22_run0 0 0 4 7 (-80539250930689) true).map Grid.toRows)
private def box30336_9_gram22_right : Option (Grid 12) := box30336_9_gram22_rightRows.map Grid.ofRows
private theorem box30336_9_gram22_right_eq : splitChild? row30336Orientation.signs box30336_9_gram22_run0 0 0 4 7 (-80539250930689) true = box30336_9_gram22_right := by decide +kernel

private def box30336_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_9_gram22_left.bind (run row30336Orientation.signs 18 0x82a62176b1a5a6947694ba74a174617472a8648782a671b491a471a4a69476946184a974))).map Grid.toRows)
private def box30336_9_gram23_run0 : Option (Grid 12) := box30336_9_gram23_run0Rows.map Grid.ofRows
private theorem box30336_9_gram23_run0_eq : (box30336_9_gram22_left.bind (run row30336Orientation.signs 18 0x82a62176b1a5a6947694ba74a174617472a8648782a671b491a471a4a69476946184a974)) = box30336_9_gram23_run0 := by decide +kernel

private theorem box30336_9_gram23_run : box30336_9_gram22_left.bind (run row30336Orientation.signs 18 0x82a62176b1a5a6947694ba74a174617472a8648782a671b491a471a4a69476946184a974) = box30336_9_gram23_run0 :=
  box30336_9_gram23_run0_eq

private def box30336_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_9_gram23_run0 0 0 7 8 (103427988558198) false).map Grid.toRows)
private def box30336_9_gram23_left : Option (Grid 12) := box30336_9_gram23_leftRows.map Grid.ofRows
private theorem box30336_9_gram23_left_eq : splitChild? row30336Orientation.signs box30336_9_gram23_run0 0 0 7 8 (103427988558198) false = box30336_9_gram23_left := by decide +kernel

private def box30336_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_9_gram23_run0 0 0 7 8 (103427988558198) true).map Grid.toRows)
private def box30336_9_gram23_right : Option (Grid 12) := box30336_9_gram23_rightRows.map Grid.ofRows
private theorem box30336_9_gram23_right_eq : splitChild? row30336Orientation.signs box30336_9_gram23_run0 0 0 7 8 (103427988558198) true = box30336_9_gram23_right := by decide +kernel

private def box30336_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_9_gram23_left.bind (run row30336Orientation.signs 14 0x71627291927172612130312072a832a8a3b731b7ba87b38782a6a874))).map Grid.toRows)
private def box30336_9_gram24_run0 : Option (Grid 12) := box30336_9_gram24_run0Rows.map Grid.ofRows
private theorem box30336_9_gram24_run0_eq : (box30336_9_gram23_left.bind (run row30336Orientation.signs 14 0x71627291927172612130312072a832a8a3b731b7ba87b38782a6a874)) = box30336_9_gram24_run0 := by decide +kernel

private theorem box30336_9_gram24_run : box30336_9_gram23_left.bind (run row30336Orientation.signs 14 0x71627291927172612130312072a832a8a3b731b7ba87b38782a6a874) = box30336_9_gram24_run0 :=
  box30336_9_gram24_run0_eq

def box30336_9_gram24 : Tree 12 := .close 14 0x71627291927172612130312072a832a8a3b731b7ba87b38782a6a874
private theorem box30336_9_gram24_checked : box30336_9_gram24.checkToFrom row30336Orientation.signs (fun _ => false) box30336_9_gram23_left = true :=
  Tree.checkToFrom_close_eq box30336_9_gram24_run (by decide +kernel)

private def box30336_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_9_gram23_right.bind (run row30336Orientation.signs 26 0x312031b732a62176b1a5a69476946174726361722130321063b872a832a8a3b731b7b6a7ba87a6876487b3872176768461848174))).map Grid.toRows)
private def box30336_9_gram25_run0 : Option (Grid 12) := box30336_9_gram25_run0Rows.map Grid.ofRows
private theorem box30336_9_gram25_run0_eq : (box30336_9_gram23_right.bind (run row30336Orientation.signs 26 0x312031b732a62176b1a5a69476946174726361722130321063b872a832a8a3b731b7b6a7ba87a6876487b3872176768461848174)) = box30336_9_gram25_run0 := by decide +kernel

private theorem box30336_9_gram25_run : box30336_9_gram23_right.bind (run row30336Orientation.signs 26 0x312031b732a62176b1a5a69476946174726361722130321063b872a832a8a3b731b7b6a7ba87a6876487b3872176768461848174) = box30336_9_gram25_run0 :=
  box30336_9_gram25_run0_eq

def box30336_9_gram25 : Tree 12 := .close 26 0x312031b732a62176b1a5a69476946174726361722130321063b872a832a8a3b731b7b6a7ba87a6876487b3872176768461848174
private theorem box30336_9_gram25_checked : box30336_9_gram25.checkToFrom row30336Orientation.signs (fun _ => false) box30336_9_gram23_right = true :=
  Tree.checkToFrom_close_eq box30336_9_gram25_run (by decide +kernel)

def box30336_9_gram23 : Tree 12 := .split 18 0x82a62176b1a5a6947694ba74a174617472a8648782a671b491a471a4a69476946184a974 7 8 (103427988558198) box30336_9_gram24 box30336_9_gram25
private theorem box30336_9_gram23_checked : box30336_9_gram23.checkToFrom row30336Orientation.signs (fun _ => false) box30336_9_gram22_left = true :=
  Tree.checkToFrom_split_eq box30336_9_gram23_run box30336_9_gram23_left_eq box30336_9_gram23_right_eq box30336_9_gram24_checked box30336_9_gram25_checked

private def box30336_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_9_gram22_right.bind (run row30336Orientation.signs 7 0xa174ba74547143b781b7b48771a4))).map Grid.toRows)
private def box30336_9_gram26_run0 : Option (Grid 12) := box30336_9_gram26_run0Rows.map Grid.ofRows
private theorem box30336_9_gram26_run0_eq : (box30336_9_gram22_right.bind (run row30336Orientation.signs 7 0xa174ba74547143b781b7b48771a4)) = box30336_9_gram26_run0 := by decide +kernel

private theorem box30336_9_gram26_run : box30336_9_gram22_right.bind (run row30336Orientation.signs 7 0xa174ba74547143b781b7b48771a4) = box30336_9_gram26_run0 :=
  box30336_9_gram26_run0_eq

private def box30336_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_9_gram26_run0 0 0 7 8 (103427988558198) false).map Grid.toRows)
private def box30336_9_gram26_left : Option (Grid 12) := box30336_9_gram26_leftRows.map Grid.ofRows
private theorem box30336_9_gram26_left_eq : splitChild? row30336Orientation.signs box30336_9_gram26_run0 0 0 7 8 (103427988558198) false = box30336_9_gram26_left := by decide +kernel

private def box30336_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_9_gram26_run0 0 0 7 8 (103427988558198) true).map Grid.toRows)
private def box30336_9_gram26_right : Option (Grid 12) := box30336_9_gram26_rightRows.map Grid.ofRows
private theorem box30336_9_gram26_right_eq : splitChild? row30336Orientation.signs box30336_9_gram26_run0 0 0 7 8 (103427988558198) true = box30336_9_gram26_right := by decide +kernel

private def box30336_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_9_gram26_left.bind (run row30336Orientation.signs 32 0x42a992a8a298829642969286a2b5928482a34271b25132a04230213031b74276b1a571b49874a0636032a051405150212130321076a863a872a842a832a821a8a3b731b798a7ba87b487b387438782a6a8748174))).map Grid.toRows)
private def box30336_9_gram27_run0 : Option (Grid 12) := box30336_9_gram27_run0Rows.map Grid.ofRows
private theorem box30336_9_gram27_run0_eq : (box30336_9_gram26_left.bind (run row30336Orientation.signs 32 0x42a992a8a298829642969286a2b5928482a34271b25132a04230213031b74276b1a571b49874a0636032a051405150212130321076a863a872a842a832a821a8a3b731b798a7ba87b487b387438782a6a8748174)) = box30336_9_gram27_run0 := by decide +kernel

private def box30336_9_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_9_gram27_run0.bind (run row30336Orientation.signs 10 0x42a992a8a298829642969286a2b5928482a34271))).map Grid.toRows)
private def box30336_9_gram27_run32 : Option (Grid 12) := box30336_9_gram27_run32Rows.map Grid.ofRows
private theorem box30336_9_gram27_run32_eq : (box30336_9_gram27_run0.bind (run row30336Orientation.signs 10 0x42a992a8a298829642969286a2b5928482a34271)) = box30336_9_gram27_run32 := by decide +kernel

private theorem box30336_9_gram27_run : box30336_9_gram26_left.bind (run row30336Orientation.signs 42 0x42a992a8a298829642969286a2b5928482a34271b25132a04230213031b74276b1a571b49874a0636032a051405150212130321076a863a872a842a832a821a8a3b731b798a7ba87b487b387438782a6a8748174) = box30336_9_gram27_run32 :=
  run_from_eq row30336Orientation.signs 32 10 0x42a992a8a298829642969286a2b5928482a34271b25132a04230213031b74276b1a571b49874a0636032a051405150212130321076a863a872a842a832a821a8a3b731b798a7ba87b487b387438782a6a8748174 box30336_9_gram27_run0_eq (box30336_9_gram27_run32_eq)

def box30336_9_gram27 : Tree 12 := .close 42 0x42a992a8a298829642969286a2b5928482a34271b25132a04230213031b74276b1a571b49874a0636032a051405150212130321076a863a872a842a832a821a8a3b731b798a7ba87b487b387438782a6a8748174
private theorem box30336_9_gram27_checked : box30336_9_gram27.checkToFrom row30336Orientation.signs (fun _ => false) box30336_9_gram26_left = true :=
  Tree.checkToFrom_close_eq box30336_9_gram27_run (by decide +kernel)

private def box30336_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_9_gram26_right.bind (run row30336Orientation.signs 32 0x612021a6a2b521a56174b2a360a3a263a06261526052a63265327691502132a021306120312063b832a62176a1746174b6a365a360a3a0636032a05150212130321053ba63b872a832a8a3b753b731b7b6a782a62176b1a571b4b694a6947694ba746174213075a872a831b7b9a7ba87a687b4876487b38776846184))).map Grid.toRows)
private def box30336_9_gram28_run0 : Option (Grid 12) := box30336_9_gram28_run0Rows.map Grid.ofRows
private theorem box30336_9_gram28_run0_eq : (box30336_9_gram26_right.bind (run row30336Orientation.signs 32 0x612021a6a2b521a56174b2a360a3a263a06261526052a63265327691502132a021306120312063b832a62176a1746174b6a365a360a3a0636032a05150212130321053ba63b872a832a8a3b753b731b7b6a782a62176b1a571b4b694a6947694ba746174213075a872a831b7b9a7ba87a687b4876487b38776846184)) = box30336_9_gram28_run0 := by decide +kernel

private def box30336_9_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_9_gram28_run0.bind (run row30336Orientation.signs 30 0x612021a6a2b521a56174b2a360a3a263a06261526052a63265327691502132a021306120312063b832a62176a1746174b6a365a360a3a0636032a051))).map Grid.toRows)
private def box30336_9_gram28_run32 : Option (Grid 12) := box30336_9_gram28_run32Rows.map Grid.ofRows
private theorem box30336_9_gram28_run32_eq : (box30336_9_gram28_run0.bind (run row30336Orientation.signs 30 0x612021a6a2b521a56174b2a360a3a263a06261526052a63265327691502132a021306120312063b832a62176a1746174b6a365a360a3a0636032a051)) = box30336_9_gram28_run32 := by decide +kernel

private theorem box30336_9_gram28_run : box30336_9_gram26_right.bind (run row30336Orientation.signs 62 0x612021a6a2b521a56174b2a360a3a263a06261526052a63265327691502132a021306120312063b832a62176a1746174b6a365a360a3a0636032a05150212130321053ba63b872a832a8a3b753b731b7b6a782a62176b1a571b4b694a6947694ba746174213075a872a831b7b9a7ba87a687b4876487b38776846184) = box30336_9_gram28_run32 :=
  run_from_eq row30336Orientation.signs 32 30 0x612021a6a2b521a56174b2a360a3a263a06261526052a63265327691502132a021306120312063b832a62176a1746174b6a365a360a3a0636032a05150212130321053ba63b872a832a8a3b753b731b7b6a782a62176b1a571b4b694a6947694ba746174213075a872a831b7b9a7ba87a687b4876487b38776846184 box30336_9_gram28_run0_eq (box30336_9_gram28_run32_eq)

def box30336_9_gram28 : Tree 12 := .close 62 0x612021a6a2b521a56174b2a360a3a263a06261526052a63265327691502132a021306120312063b832a62176a1746174b6a365a360a3a0636032a05150212130321053ba63b872a832a8a3b753b731b7b6a782a62176b1a571b4b694a6947694ba746174213075a872a831b7b9a7ba87a687b4876487b38776846184
private theorem box30336_9_gram28_checked : box30336_9_gram28.checkToFrom row30336Orientation.signs (fun _ => false) box30336_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box30336_9_gram28_run (by decide +kernel)

def box30336_9_gram26 : Tree 12 := .split 7 0xa174ba74547143b781b7b48771a4 7 8 (103427988558198) box30336_9_gram27 box30336_9_gram28
private theorem box30336_9_gram26_checked : box30336_9_gram26.checkToFrom row30336Orientation.signs (fun _ => false) box30336_9_gram22_right = true :=
  Tree.checkToFrom_split_eq box30336_9_gram26_run box30336_9_gram26_left_eq box30336_9_gram26_right_eq box30336_9_gram27_checked box30336_9_gram28_checked

def box30336_9_gram22 : Tree 12 := .split 6 0x82a6a69475a8a6876487b387 4 7 (-80539250930689) box30336_9_gram23 box30336_9_gram26
private theorem box30336_9_gram22_checked : box30336_9_gram22.checkToFrom row30336Orientation.signs (fun _ => false) box30336_9_gram16_right = true :=
  Tree.checkToFrom_split_eq box30336_9_gram22_run box30336_9_gram22_left_eq box30336_9_gram22_right_eq box30336_9_gram23_checked box30336_9_gram26_checked

def box30336_9_gram16 : Tree 12 := .split 2 0xba94a974 7 8 (91983619744443) box30336_9_gram17 box30336_9_gram22
private theorem box30336_9_gram16_checked : box30336_9_gram16.checkToFrom row30336Orientation.signs (fun _ => false) box30336_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box30336_9_gram16_run box30336_9_gram16_left_eq box30336_9_gram16_right_eq box30336_9_gram17_checked box30336_9_gram22_checked

def box30336_9_gram10 : Tree 12 := .split 2 0xa6876487 4 7 (-91983619744444) box30336_9_gram11 box30336_9_gram16
private theorem box30336_9_gram10_checked : box30336_9_gram10.checkToFrom row30336Orientation.signs (fun _ => false) box30336_9_gram8_right = true :=
  Tree.checkToFrom_split_eq box30336_9_gram10_run box30336_9_gram10_left_eq box30336_9_gram10_right_eq box30336_9_gram11_checked box30336_9_gram16_checked

def box30336_9_gram8 : Tree 12 := .split 6 0xa19771a4a1b471b4ba94a974 7 8 (69094882116933) box30336_9_gram9 box30336_9_gram10
private theorem box30336_9_gram8_checked : box30336_9_gram8.checkToFrom row30336Orientation.signs (fun _ => false) box30336_9_gram7_left = true :=
  Tree.checkToFrom_split_eq box30336_9_gram8_run box30336_9_gram8_left_eq box30336_9_gram8_right_eq box30336_9_gram9_checked box30336_9_gram10_checked

private def box30336_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_9_gram7_right.bind (run row30336Orientation.signs 11 0xa97474a9a97474a9a97474a9a97474a9a97474a9a974))).map Grid.toRows)
private def box30336_9_gram29_run0 : Option (Grid 12) := box30336_9_gram29_run0Rows.map Grid.ofRows
private theorem box30336_9_gram29_run0_eq : (box30336_9_gram7_right.bind (run row30336Orientation.signs 11 0xa97474a9a97474a9a97474a9a97474a9a97474a9a974)) = box30336_9_gram29_run0 := by decide +kernel

private theorem box30336_9_gram29_run : box30336_9_gram7_right.bind (run row30336Orientation.signs 11 0xa97474a9a97474a9a97474a9a97474a9a97474a9a974) = box30336_9_gram29_run0 :=
  box30336_9_gram29_run0_eq

def box30336_9_gram29 : Tree 12 := .close 11 0xa97474a9a97474a9a97474a9a97474a9a97474a9a974
private theorem box30336_9_gram29_checked : box30336_9_gram29.checkToFrom row30336Orientation.signs (fun _ => false) box30336_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box30336_9_gram29_run (by decide +kernel)

def box30336_9_gram7 : Tree 12 := .split 0 0x0 4 7 (-69094882116934) box30336_9_gram8 box30336_9_gram29
private theorem box30336_9_gram7_checked : box30336_9_gram7.checkToFrom row30336Orientation.signs (fun _ => false) box30336_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box30336_9_gram7_run box30336_9_gram7_left_eq box30336_9_gram7_right_eq box30336_9_gram8_checked box30336_9_gram29_checked

private def box30336_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_9_gram6_right.bind (run row30336Orientation.signs 4 0xa69472a8a6876487))).map Grid.toRows)
private def box30336_9_gram30_run0 : Option (Grid 12) := box30336_9_gram30_run0Rows.map Grid.ofRows
private theorem box30336_9_gram30_run0_eq : (box30336_9_gram6_right.bind (run row30336Orientation.signs 4 0xa69472a8a6876487)) = box30336_9_gram30_run0 := by decide +kernel

private theorem box30336_9_gram30_run : box30336_9_gram6_right.bind (run row30336Orientation.signs 4 0xa69472a8a6876487) = box30336_9_gram30_run0 :=
  box30336_9_gram30_run0_eq

private def box30336_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_9_gram30_run0 0 0 4 7 (-69094882116934) false).map Grid.toRows)
private def box30336_9_gram30_left : Option (Grid 12) := box30336_9_gram30_leftRows.map Grid.ofRows
private theorem box30336_9_gram30_left_eq : splitChild? row30336Orientation.signs box30336_9_gram30_run0 0 0 4 7 (-69094882116934) false = box30336_9_gram30_left := by decide +kernel

private def box30336_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_9_gram30_run0 0 0 4 7 (-69094882116934) true).map Grid.toRows)
private def box30336_9_gram30_right : Option (Grid 12) := box30336_9_gram30_rightRows.map Grid.ofRows
private theorem box30336_9_gram30_right_eq : splitChild? row30336Orientation.signs box30336_9_gram30_run0 0 0 4 7 (-69094882116934) true = box30336_9_gram30_right := by decide +kernel

private def box30336_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_9_gram30_left.bind (run row30336Orientation.signs 20 0x76a872a882a672a6a87676a87286a87676a8a197b38787a682a671a4a6946487a1b471b4ba94a974))).map Grid.toRows)
private def box30336_9_gram31_run0 : Option (Grid 12) := box30336_9_gram31_run0Rows.map Grid.ofRows
private theorem box30336_9_gram31_run0_eq : (box30336_9_gram30_left.bind (run row30336Orientation.signs 20 0x76a872a882a672a6a87676a87286a87676a8a197b38787a682a671a4a6946487a1b471b4ba94a974)) = box30336_9_gram31_run0 := by decide +kernel

private theorem box30336_9_gram31_run : box30336_9_gram30_left.bind (run row30336Orientation.signs 20 0x76a872a882a672a6a87676a87286a87676a8a197b38787a682a671a4a6946487a1b471b4ba94a974) = box30336_9_gram31_run0 :=
  box30336_9_gram31_run0_eq

private def box30336_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_9_gram31_run0 0 0 4 7 (-91983619744444) false).map Grid.toRows)
private def box30336_9_gram31_left : Option (Grid 12) := box30336_9_gram31_leftRows.map Grid.ofRows
private theorem box30336_9_gram31_left_eq : splitChild? row30336Orientation.signs box30336_9_gram31_run0 0 0 4 7 (-91983619744444) false = box30336_9_gram31_left := by decide +kernel

private def box30336_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_9_gram31_run0 0 0 4 7 (-91983619744444) true).map Grid.toRows)
private def box30336_9_gram31_right : Option (Grid 12) := box30336_9_gram31_rightRows.map Grid.ofRows
private theorem box30336_9_gram31_right_eq : splitChild? row30336Orientation.signs box30336_9_gram31_run0 0 0 4 7 (-91983619744444) true = box30336_9_gram31_right := by decide +kernel

private def box30336_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_9_gram31_left.bind (run row30336Orientation.signs 1 0x8074))).map Grid.toRows)
private def box30336_9_gram32_run0 : Option (Grid 12) := box30336_9_gram32_run0Rows.map Grid.ofRows
private theorem box30336_9_gram32_run0_eq : (box30336_9_gram31_left.bind (run row30336Orientation.signs 1 0x8074)) = box30336_9_gram32_run0 := by decide +kernel

private theorem box30336_9_gram32_run : box30336_9_gram31_left.bind (run row30336Orientation.signs 1 0x8074) = box30336_9_gram32_run0 :=
  box30336_9_gram32_run0_eq

def box30336_9_gram32 : Tree 12 := .close 1 0x8074
private theorem box30336_9_gram32_checked : box30336_9_gram32.checkToFrom row30336Orientation.signs (fun _ => false) box30336_9_gram31_left = true :=
  Tree.checkToFrom_close_eq box30336_9_gram32_run (by decide +kernel)

private def box30336_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_9_gram31_right.bind (run row30336Orientation.signs 25 0x8732321021747283321072a8a286428621768273321072a821768273321072a82176618481748273321031b7217671a46174))).map Grid.toRows)
private def box30336_9_gram33_run0 : Option (Grid 12) := box30336_9_gram33_run0Rows.map Grid.ofRows
private theorem box30336_9_gram33_run0_eq : (box30336_9_gram31_right.bind (run row30336Orientation.signs 25 0x8732321021747283321072a8a286428621768273321072a821768273321072a82176618481748273321031b7217671a46174)) = box30336_9_gram33_run0 := by decide +kernel

private theorem box30336_9_gram33_run : box30336_9_gram31_right.bind (run row30336Orientation.signs 25 0x8732321021747283321072a8a286428621768273321072a821768273321072a82176618481748273321031b7217671a46174) = box30336_9_gram33_run0 :=
  box30336_9_gram33_run0_eq

def box30336_9_gram33 : Tree 12 := .close 25 0x8732321021747283321072a8a286428621768273321072a821768273321072a82176618481748273321031b7217671a46174
private theorem box30336_9_gram33_checked : box30336_9_gram33.checkToFrom row30336Orientation.signs (fun _ => false) box30336_9_gram31_right = true :=
  Tree.checkToFrom_close_eq box30336_9_gram33_run (by decide +kernel)

def box30336_9_gram31 : Tree 12 := .split 20 0x76a872a882a672a6a87676a87286a87676a8a197b38787a682a671a4a6946487a1b471b4ba94a974 4 7 (-91983619744444) box30336_9_gram32 box30336_9_gram33
private theorem box30336_9_gram31_checked : box30336_9_gram31.checkToFrom row30336Orientation.signs (fun _ => false) box30336_9_gram30_left = true :=
  Tree.checkToFrom_split_eq box30336_9_gram31_run box30336_9_gram31_left_eq box30336_9_gram31_right_eq box30336_9_gram32_checked box30336_9_gram33_checked

private def box30336_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_9_gram30_right.bind (run row30336Orientation.signs 32 0xa276a2b5a6947694ba74b27472837263321074a931b76487b38787a682a672a6a87642762176b1a571b4a6947684ba74a974617474a96487728671b4a97476a974a976a8a19782a6429671b4a694a97474a964a9ba947194a974))).map Grid.toRows)
private def box30336_9_gram34_run0 : Option (Grid 12) := box30336_9_gram34_run0Rows.map Grid.ofRows
private theorem box30336_9_gram34_run0_eq : (box30336_9_gram30_right.bind (run row30336Orientation.signs 32 0xa276a2b5a6947694ba74b27472837263321074a931b76487b38787a682a672a6a87642762176b1a571b4a6947684ba74a974617474a96487728671b4a97476a974a976a8a19782a6429671b4a694a97474a964a9ba947194a974)) = box30336_9_gram34_run0 := by decide +kernel

private def box30336_9_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_9_gram34_run0.bind (run row30336Orientation.signs 13 0xa276a2b5a6947694ba74b27472837263321074a931b76487b387))).map Grid.toRows)
private def box30336_9_gram34_run32 : Option (Grid 12) := box30336_9_gram34_run32Rows.map Grid.ofRows
private theorem box30336_9_gram34_run32_eq : (box30336_9_gram34_run0.bind (run row30336Orientation.signs 13 0xa276a2b5a6947694ba74b27472837263321074a931b76487b387)) = box30336_9_gram34_run32 := by decide +kernel

private theorem box30336_9_gram34_run : box30336_9_gram30_right.bind (run row30336Orientation.signs 45 0xa276a2b5a6947694ba74b27472837263321074a931b76487b38787a682a672a6a87642762176b1a571b4a6947684ba74a974617474a96487728671b4a97476a974a976a8a19782a6429671b4a694a97474a964a9ba947194a974) = box30336_9_gram34_run32 :=
  run_from_eq row30336Orientation.signs 32 13 0xa276a2b5a6947694ba74b27472837263321074a931b76487b38787a682a672a6a87642762176b1a571b4a6947684ba74a974617474a96487728671b4a97476a974a976a8a19782a6429671b4a694a97474a964a9ba947194a974 box30336_9_gram34_run0_eq (box30336_9_gram34_run32_eq)

def box30336_9_gram34 : Tree 12 := .close 45 0xa276a2b5a6947694ba74b27472837263321074a931b76487b38787a682a672a6a87642762176b1a571b4a6947684ba74a974617474a96487728671b4a97476a974a976a8a19782a6429671b4a694a97474a964a9ba947194a974
private theorem box30336_9_gram34_checked : box30336_9_gram34.checkToFrom row30336Orientation.signs (fun _ => false) box30336_9_gram30_right = true :=
  Tree.checkToFrom_close_eq box30336_9_gram34_run (by decide +kernel)

def box30336_9_gram30 : Tree 12 := .split 4 0xa69472a8a6876487 4 7 (-69094882116934) box30336_9_gram31 box30336_9_gram34
private theorem box30336_9_gram30_checked : box30336_9_gram30.checkToFrom row30336Orientation.signs (fun _ => false) box30336_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box30336_9_gram30_run box30336_9_gram30_left_eq box30336_9_gram30_right_eq box30336_9_gram31_checked box30336_9_gram34_checked

def box30336_9_gram6 : Tree 12 := .split 1 0xa974 7 8 (114872357371953) box30336_9_gram7 box30336_9_gram30
private theorem box30336_9_gram6_checked : box30336_9_gram6.checkToFrom row30336Orientation.signs (fun _ => false) box30336_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box30336_9_gram6_run box30336_9_gram6_left_eq box30336_9_gram6_right_eq box30336_9_gram7_checked box30336_9_gram30_checked

def box30336_9_gram0 : Tree 12 := .split 3 0x91b482a37263 4 7 (-114872357371954) box30336_9_gram1 box30336_9_gram6
private theorem box30336_9_gram0_checked : box30336_9_gram0.checkToFrom row30336Orientation.signs (fun _ => false) box30336_9_start = true :=
  Tree.checkToFrom_split_eq box30336_9_gram0_run box30336_9_gram0_left_eq box30336_9_gram0_right_eq box30336_9_gram1_checked box30336_9_gram6_checked

def box30336_9 : CoherenceTree 12 := .box box30336_9_gram0

theorem box30336_9_checked : box30336_9.withAngles row30336Pattern row30336Orientation.signs row30336Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30336Pattern) (s := row30336Orientation.signs) (cuts := row30336Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box30336_9_gram0)
    box30336_9_start_eq box30336_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
