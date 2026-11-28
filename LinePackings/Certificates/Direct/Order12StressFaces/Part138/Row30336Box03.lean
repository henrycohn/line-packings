module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30336 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30336_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30336Pattern row30336Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box30336_3_start : Option (Grid 12) := box30336_3_startRows.map Grid.ofRows
private theorem box30336_3_start_eq : (some (angleStart row30336Pattern row30336Cuts (204896190859312, 205265626766245))) = box30336_3_start := by decide +kernel

private def box30336_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_3_start.bind (run row30336Orientation.signs 4 0x3260603282a37263))).map Grid.toRows)
private def box30336_3_gram0_run0 : Option (Grid 12) := box30336_3_gram0_run0Rows.map Grid.ofRows
private theorem box30336_3_gram0_run0_eq : (box30336_3_start.bind (run row30336Orientation.signs 4 0x3260603282a37263)) = box30336_3_gram0_run0 := by decide +kernel

private theorem box30336_3_gram0_run : box30336_3_start.bind (run row30336Orientation.signs 4 0x3260603282a37263) = box30336_3_gram0_run0 :=
  box30336_3_gram0_run0_eq

private def box30336_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_3_gram0_run0 0 0 4 7 (-111046945961444) false).map Grid.toRows)
private def box30336_3_gram0_left : Option (Grid 12) := box30336_3_gram0_leftRows.map Grid.ofRows
private theorem box30336_3_gram0_left_eq : splitChild? row30336Orientation.signs box30336_3_gram0_run0 0 0 4 7 (-111046945961444) false = box30336_3_gram0_left := by decide +kernel

private def box30336_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_3_gram0_run0 0 0 4 7 (-111046945961444) true).map Grid.toRows)
private def box30336_3_gram0_right : Option (Grid 12) := box30336_3_gram0_rightRows.map Grid.ofRows
private theorem box30336_3_gram0_right_eq : splitChild? row30336Orientation.signs box30336_3_gram0_run0 0 0 4 7 (-111046945961444) true = box30336_3_gram0_right := by decide +kernel

private def box30336_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_3_gram0_left.bind (run row30336Orientation.signs 4 0x75b471b487a4b374))).map Grid.toRows)
private def box30336_3_gram1_run0 : Option (Grid 12) := box30336_3_gram1_run0Rows.map Grid.ofRows
private theorem box30336_3_gram1_run0_eq : (box30336_3_gram0_left.bind (run row30336Orientation.signs 4 0x75b471b487a4b374)) = box30336_3_gram1_run0 := by decide +kernel

private theorem box30336_3_gram1_run : box30336_3_gram0_left.bind (run row30336Orientation.signs 4 0x75b471b487a4b374) = box30336_3_gram1_run0 :=
  box30336_3_gram1_run0_eq

private def box30336_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_3_gram1_run0 0 0 7 8 (81895707081688) false).map Grid.toRows)
private def box30336_3_gram1_left : Option (Grid 12) := box30336_3_gram1_leftRows.map Grid.ofRows
private theorem box30336_3_gram1_left_eq : splitChild? row30336Orientation.signs box30336_3_gram1_run0 0 0 7 8 (81895707081688) false = box30336_3_gram1_left := by decide +kernel

private def box30336_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_3_gram1_run0 0 0 7 8 (81895707081688) true).map Grid.toRows)
private def box30336_3_gram1_right : Option (Grid 12) := box30336_3_gram1_rightRows.map Grid.ofRows
private theorem box30336_3_gram1_right_eq : splitChild? row30336Orientation.signs box30336_3_gram1_run0 0 0 7 8 (81895707081688) true = box30336_3_gram1_right := by decide +kernel

private def box30336_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_3_gram1_left.bind (run row30336Orientation.signs 3 0xa1b4ba83b387))).map Grid.toRows)
private def box30336_3_gram2_run0 : Option (Grid 12) := box30336_3_gram2_run0Rows.map Grid.ofRows
private theorem box30336_3_gram2_run0_eq : (box30336_3_gram1_left.bind (run row30336Orientation.signs 3 0xa1b4ba83b387)) = box30336_3_gram2_run0 := by decide +kernel

private theorem box30336_3_gram2_run : box30336_3_gram1_left.bind (run row30336Orientation.signs 3 0xa1b4ba83b387) = box30336_3_gram2_run0 :=
  box30336_3_gram2_run0_eq

private def box30336_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_3_gram2_run0 0 0 4 7 (-158156286363845) false).map Grid.toRows)
private def box30336_3_gram2_left : Option (Grid 12) := box30336_3_gram2_leftRows.map Grid.ofRows
private theorem box30336_3_gram2_left_eq : splitChild? row30336Orientation.signs box30336_3_gram2_run0 0 0 4 7 (-158156286363845) false = box30336_3_gram2_left := by decide +kernel

private def box30336_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_3_gram2_run0 0 0 4 7 (-158156286363845) true).map Grid.toRows)
private def box30336_3_gram2_right : Option (Grid 12) := box30336_3_gram2_rightRows.map Grid.ofRows
private theorem box30336_3_gram2_right_eq : splitChild? row30336Orientation.signs box30336_3_gram2_run0 0 0 4 7 (-158156286363845) true = box30336_3_gram2_right := by decide +kernel

private def box30336_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_3_gram2_left.bind (run row30336Orientation.signs 3 0x807487b3b374))).map Grid.toRows)
private def box30336_3_gram3_run0 : Option (Grid 12) := box30336_3_gram3_run0Rows.map Grid.ofRows
private theorem box30336_3_gram3_run0_eq : (box30336_3_gram2_left.bind (run row30336Orientation.signs 3 0x807487b3b374)) = box30336_3_gram3_run0 := by decide +kernel

private theorem box30336_3_gram3_run : box30336_3_gram2_left.bind (run row30336Orientation.signs 3 0x807487b3b374) = box30336_3_gram3_run0 :=
  box30336_3_gram3_run0_eq

def box30336_3_gram3 : Tree 12 := .close 3 0x807487b3b374
private theorem box30336_3_gram3_checked : box30336_3_gram3.checkToFrom row30336Orientation.signs (fun _ => false) box30336_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box30336_3_gram3_run (by decide +kernel)

private def box30336_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_3_gram2_right.bind (run row30336Orientation.signs 13 0x71a4a974a17474b171a474b171a474b171a474b171a4a1b771a4))).map Grid.toRows)
private def box30336_3_gram4_run0 : Option (Grid 12) := box30336_3_gram4_run0Rows.map Grid.ofRows
private theorem box30336_3_gram4_run0_eq : (box30336_3_gram2_right.bind (run row30336Orientation.signs 13 0x71a4a974a17474b171a474b171a474b171a474b171a4a1b771a4)) = box30336_3_gram4_run0 := by decide +kernel

private theorem box30336_3_gram4_run : box30336_3_gram2_right.bind (run row30336Orientation.signs 13 0x71a4a974a17474b171a474b171a474b171a474b171a4a1b771a4) = box30336_3_gram4_run0 :=
  box30336_3_gram4_run0_eq

private def box30336_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_3_gram4_run0 0 0 7 8 (49361986119165) false).map Grid.toRows)
private def box30336_3_gram4_left : Option (Grid 12) := box30336_3_gram4_leftRows.map Grid.ofRows
private theorem box30336_3_gram4_left_eq : splitChild? row30336Orientation.signs box30336_3_gram4_run0 0 0 7 8 (49361986119165) false = box30336_3_gram4_left := by decide +kernel

private def box30336_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_3_gram4_run0 0 0 7 8 (49361986119165) true).map Grid.toRows)
private def box30336_3_gram4_right : Option (Grid 12) := box30336_3_gram4_rightRows.map Grid.ofRows
private theorem box30336_3_gram4_right_eq : splitChild? row30336Orientation.signs box30336_3_gram4_run0 0 0 7 8 (49361986119165) true = box30336_3_gram4_right := by decide +kernel

private def box30336_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_3_gram4_left.bind (run row30336Orientation.signs 1 0xb873))).map Grid.toRows)
private def box30336_3_gram5_run0 : Option (Grid 12) := box30336_3_gram5_run0Rows.map Grid.ofRows
private theorem box30336_3_gram5_run0_eq : (box30336_3_gram4_left.bind (run row30336Orientation.signs 1 0xb873)) = box30336_3_gram5_run0 := by decide +kernel

private theorem box30336_3_gram5_run : box30336_3_gram4_left.bind (run row30336Orientation.signs 1 0xb873) = box30336_3_gram5_run0 :=
  box30336_3_gram5_run0_eq

def box30336_3_gram5 : Tree 12 := .close 1 0xb873
private theorem box30336_3_gram5_checked : box30336_3_gram5.checkToFrom row30336Orientation.signs (fun _ => false) box30336_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box30336_3_gram5_run (by decide +kernel)

private def box30336_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_3_gram4_right.bind (run row30336Orientation.signs 32 0xa280a230a82032a8a3b782a680a6ba94a694a97480a3a063a962a632603274b1b971b47192717251a05132a072a8a3b7a1b782a632a6b1a571b491a471a4ba94a694a97482a374b192b1b971b471a05150212130a3b7a1b731b732a6b1a571b491a471a4ba94a694a97474b1b971b471a3b7ba87a6876487b38771b491a471a4ba94a97474b1ba91b971b471))).map Grid.toRows)
private def box30336_3_gram6_run0 : Option (Grid 12) := box30336_3_gram6_run0Rows.map Grid.ofRows
private theorem box30336_3_gram6_run0_eq : (box30336_3_gram4_right.bind (run row30336Orientation.signs 32 0xa280a230a82032a8a3b782a680a6ba94a694a97480a3a063a962a632603274b1b971b47192717251a05132a072a8a3b7a1b782a632a6b1a571b491a471a4ba94a694a97482a374b192b1b971b471a05150212130a3b7a1b731b732a6b1a571b491a471a4ba94a694a97474b1b971b471a3b7ba87a6876487b38771b491a471a4ba94a97474b1ba91b971b471)) = box30336_3_gram6_run0 := by decide +kernel

private def box30336_3_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_3_gram6_run0.bind (run row30336Orientation.signs 32 0xa280a230a82032a8a3b782a680a6ba94a694a97480a3a063a962a632603274b1b971b47192717251a05132a072a8a3b7a1b782a632a6b1a571b491a471a4ba94a694a97482a374b192b1b971))).map Grid.toRows)
private def box30336_3_gram6_run32 : Option (Grid 12) := box30336_3_gram6_run32Rows.map Grid.ofRows
private theorem box30336_3_gram6_run32_eq : (box30336_3_gram6_run0.bind (run row30336Orientation.signs 32 0xa280a230a82032a8a3b782a680a6ba94a694a97480a3a063a962a632603274b1b971b47192717251a05132a072a8a3b7a1b782a632a6b1a571b491a471a4ba94a694a97482a374b192b1b971)) = box30336_3_gram6_run32 := by decide +kernel

private def box30336_3_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_3_gram6_run32.bind (run row30336Orientation.signs 6 0xa280a230a82032a8a3b782a6))).map Grid.toRows)
private def box30336_3_gram6_run64 : Option (Grid 12) := box30336_3_gram6_run64Rows.map Grid.ofRows
private theorem box30336_3_gram6_run64_eq : (box30336_3_gram6_run32.bind (run row30336Orientation.signs 6 0xa280a230a82032a8a3b782a6)) = box30336_3_gram6_run64 := by decide +kernel

private theorem box30336_3_gram6_run : box30336_3_gram4_right.bind (run row30336Orientation.signs 70 0xa280a230a82032a8a3b782a680a6ba94a694a97480a3a063a962a632603274b1b971b47192717251a05132a072a8a3b7a1b782a632a6b1a571b491a471a4ba94a694a97482a374b192b1b971b471a05150212130a3b7a1b731b732a6b1a571b491a471a4ba94a694a97474b1b971b471a3b7ba87a6876487b38771b491a471a4ba94a97474b1ba91b971b471) = box30336_3_gram6_run64 :=
  run_from_eq row30336Orientation.signs 32 38 0xa280a230a82032a8a3b782a680a6ba94a694a97480a3a063a962a632603274b1b971b47192717251a05132a072a8a3b7a1b782a632a6b1a571b491a471a4ba94a694a97482a374b192b1b971b471a05150212130a3b7a1b731b732a6b1a571b491a471a4ba94a694a97474b1b971b471a3b7ba87a6876487b38771b491a471a4ba94a97474b1ba91b971b471 box30336_3_gram6_run0_eq (run_from_eq row30336Orientation.signs 32 6 0xa280a230a82032a8a3b782a680a6ba94a694a97480a3a063a962a632603274b1b971b47192717251a05132a072a8a3b7a1b782a632a6b1a571b491a471a4ba94a694a97482a374b192b1b971 box30336_3_gram6_run32_eq (box30336_3_gram6_run64_eq))

def box30336_3_gram6 : Tree 12 := .close 70 0xa280a230a82032a8a3b782a680a6ba94a694a97480a3a063a962a632603274b1b971b47192717251a05132a072a8a3b7a1b782a632a6b1a571b491a471a4ba94a694a97482a374b192b1b971b471a05150212130a3b7a1b731b732a6b1a571b491a471a4ba94a694a97474b1b971b471a3b7ba87a6876487b38771b491a471a4ba94a97474b1ba91b971b471
private theorem box30336_3_gram6_checked : box30336_3_gram6.checkToFrom row30336Orientation.signs (fun _ => false) box30336_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box30336_3_gram6_run (by decide +kernel)

def box30336_3_gram4 : Tree 12 := .split 13 0x71a4a974a17474b171a474b171a474b171a474b171a4a1b771a4 7 8 (49361986119165) box30336_3_gram5 box30336_3_gram6
private theorem box30336_3_gram4_checked : box30336_3_gram4.checkToFrom row30336Orientation.signs (fun _ => false) box30336_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box30336_3_gram4_run box30336_3_gram4_left_eq box30336_3_gram4_right_eq box30336_3_gram5_checked box30336_3_gram6_checked

def box30336_3_gram2 : Tree 12 := .split 3 0xa1b4ba83b387 4 7 (-158156286363845) box30336_3_gram3 box30336_3_gram4
private theorem box30336_3_gram2_checked : box30336_3_gram2.checkToFrom row30336Orientation.signs (fun _ => false) box30336_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box30336_3_gram2_run box30336_3_gram2_left_eq box30336_3_gram2_right_eq box30336_3_gram3_checked box30336_3_gram4_checked

private def box30336_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_3_gram1_right.bind (run row30336Orientation.signs 2 0xa6876487))).map Grid.toRows)
private def box30336_3_gram7_run0 : Option (Grid 12) := box30336_3_gram7_run0Rows.map Grid.ofRows
private theorem box30336_3_gram7_run0_eq : (box30336_3_gram1_right.bind (run row30336Orientation.signs 2 0xa6876487)) = box30336_3_gram7_run0 := by decide +kernel

private theorem box30336_3_gram7_run : box30336_3_gram1_right.bind (run row30336Orientation.signs 2 0xa6876487) = box30336_3_gram7_run0 :=
  box30336_3_gram7_run0_eq

private def box30336_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_3_gram7_run0 0 0 4 7 (-147178403399730) false).map Grid.toRows)
private def box30336_3_gram7_left : Option (Grid 12) := box30336_3_gram7_leftRows.map Grid.ofRows
private theorem box30336_3_gram7_left_eq : splitChild? row30336Orientation.signs box30336_3_gram7_run0 0 0 4 7 (-147178403399730) false = box30336_3_gram7_left := by decide +kernel

private def box30336_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_3_gram7_run0 0 0 4 7 (-147178403399730) true).map Grid.toRows)
private def box30336_3_gram7_right : Option (Grid 12) := box30336_3_gram7_rightRows.map Grid.ofRows
private theorem box30336_3_gram7_right_eq : splitChild? row30336Orientation.signs box30336_3_gram7_run0 0 0 4 7 (-147178403399730) true = box30336_3_gram7_right := by decide +kernel

private def box30336_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_3_gram7_left.bind (run row30336Orientation.signs 1 0x8074))).map Grid.toRows)
private def box30336_3_gram8_run0 : Option (Grid 12) := box30336_3_gram8_run0Rows.map Grid.ofRows
private theorem box30336_3_gram8_run0_eq : (box30336_3_gram7_left.bind (run row30336Orientation.signs 1 0x8074)) = box30336_3_gram8_run0 := by decide +kernel

private theorem box30336_3_gram8_run : box30336_3_gram7_left.bind (run row30336Orientation.signs 1 0x8074) = box30336_3_gram8_run0 :=
  box30336_3_gram8_run0_eq

def box30336_3_gram8 : Tree 12 := .close 1 0x8074
private theorem box30336_3_gram8_checked : box30336_3_gram8.checkToFrom row30336Orientation.signs (fun _ => false) box30336_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box30336_3_gram8_run (by decide +kernel)

private def box30336_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_3_gram7_right.bind (run row30336Orientation.signs 26 0x71a474a2a14242b142a17291b47172512130a1b731b74296b1a591a471a4ba9192a8a19782a632a671a4ba94a694a194a9749874))).map Grid.toRows)
private def box30336_3_gram9_run0 : Option (Grid 12) := box30336_3_gram9_run0Rows.map Grid.ofRows
private theorem box30336_3_gram9_run0_eq : (box30336_3_gram7_right.bind (run row30336Orientation.signs 26 0x71a474a2a14242b142a17291b47172512130a1b731b74296b1a591a471a4ba9192a8a19782a632a671a4ba94a694a194a9749874)) = box30336_3_gram9_run0 := by decide +kernel

private theorem box30336_3_gram9_run : box30336_3_gram7_right.bind (run row30336Orientation.signs 26 0x71a474a2a14242b142a17291b47172512130a1b731b74296b1a591a471a4ba9192a8a19782a632a671a4ba94a694a194a9749874) = box30336_3_gram9_run0 :=
  box30336_3_gram9_run0_eq

def box30336_3_gram9 : Tree 12 := .close 26 0x71a474a2a14242b142a17291b47172512130a1b731b74296b1a591a471a4ba9192a8a19782a632a671a4ba94a694a194a9749874
private theorem box30336_3_gram9_checked : box30336_3_gram9.checkToFrom row30336Orientation.signs (fun _ => false) box30336_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box30336_3_gram9_run (by decide +kernel)

def box30336_3_gram7 : Tree 12 := .split 2 0xa6876487 4 7 (-147178403399730) box30336_3_gram8 box30336_3_gram9
private theorem box30336_3_gram7_checked : box30336_3_gram7.checkToFrom row30336Orientation.signs (fun _ => false) box30336_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box30336_3_gram7_run box30336_3_gram7_left_eq box30336_3_gram7_right_eq box30336_3_gram8_checked box30336_3_gram9_checked

def box30336_3_gram1 : Tree 12 := .split 4 0x75b471b487a4b374 7 8 (81895707081688) box30336_3_gram2 box30336_3_gram7
private theorem box30336_3_gram1_checked : box30336_3_gram1.checkToFrom row30336Orientation.signs (fun _ => false) box30336_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box30336_3_gram1_run box30336_3_gram1_left_eq box30336_3_gram1_right_eq box30336_3_gram2_checked box30336_3_gram7_checked

private def box30336_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_3_gram0_right.bind (run row30336Orientation.signs 1 0x7194))).map Grid.toRows)
private def box30336_3_gram10_run0 : Option (Grid 12) := box30336_3_gram10_run0Rows.map Grid.ofRows
private theorem box30336_3_gram10_run0_eq : (box30336_3_gram0_right.bind (run row30336Orientation.signs 1 0x7194)) = box30336_3_gram10_run0 := by decide +kernel

private theorem box30336_3_gram10_run : box30336_3_gram0_right.bind (run row30336Orientation.signs 1 0x7194) = box30336_3_gram10_run0 :=
  box30336_3_gram10_run0_eq

private def box30336_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_3_gram10_run0 0 0 7 8 (111046945961443) false).map Grid.toRows)
private def box30336_3_gram10_left : Option (Grid 12) := box30336_3_gram10_leftRows.map Grid.ofRows
private theorem box30336_3_gram10_left_eq : splitChild? row30336Orientation.signs box30336_3_gram10_run0 0 0 7 8 (111046945961443) false = box30336_3_gram10_left := by decide +kernel

private def box30336_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_3_gram10_run0 0 0 7 8 (111046945961443) true).map Grid.toRows)
private def box30336_3_gram10_right : Option (Grid 12) := box30336_3_gram10_rightRows.map Grid.ofRows
private theorem box30336_3_gram10_right_eq : splitChild? row30336Orientation.signs box30336_3_gram10_run0 0 0 7 8 (111046945961443) true = box30336_3_gram10_right := by decide +kernel

private def box30336_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_3_gram10_left.bind (run row30336Orientation.signs 1 0xb387))).map Grid.toRows)
private def box30336_3_gram11_run0 : Option (Grid 12) := box30336_3_gram11_run0Rows.map Grid.ofRows
private theorem box30336_3_gram11_run0_eq : (box30336_3_gram10_left.bind (run row30336Orientation.signs 1 0xb387)) = box30336_3_gram11_run0 := by decide +kernel

private theorem box30336_3_gram11_run : box30336_3_gram10_left.bind (run row30336Orientation.signs 1 0xb387) = box30336_3_gram11_run0 :=
  box30336_3_gram11_run0_eq

private def box30336_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_3_gram11_run0 0 0 4 7 (-63937605559043) false).map Grid.toRows)
private def box30336_3_gram11_left : Option (Grid 12) := box30336_3_gram11_leftRows.map Grid.ofRows
private theorem box30336_3_gram11_left_eq : splitChild? row30336Orientation.signs box30336_3_gram11_run0 0 0 4 7 (-63937605559043) false = box30336_3_gram11_left := by decide +kernel

private def box30336_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_3_gram11_run0 0 0 4 7 (-63937605559043) true).map Grid.toRows)
private def box30336_3_gram11_right : Option (Grid 12) := box30336_3_gram11_rightRows.map Grid.ofRows
private theorem box30336_3_gram11_right_eq : splitChild? row30336Orientation.signs box30336_3_gram11_run0 0 0 4 7 (-63937605559043) true = box30336_3_gram11_right := by decide +kernel

private def box30336_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_3_gram11_left.bind (run row30336Orientation.signs 2 0x71b4a974))).map Grid.toRows)
private def box30336_3_gram12_run0 : Option (Grid 12) := box30336_3_gram12_run0Rows.map Grid.ofRows
private theorem box30336_3_gram12_run0_eq : (box30336_3_gram11_left.bind (run row30336Orientation.signs 2 0x71b4a974)) = box30336_3_gram12_run0 := by decide +kernel

private theorem box30336_3_gram12_run : box30336_3_gram11_left.bind (run row30336Orientation.signs 2 0x71b4a974) = box30336_3_gram12_run0 :=
  box30336_3_gram12_run0_eq

private def box30336_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_3_gram12_run0 0 0 7 8 (63937605559042) false).map Grid.toRows)
private def box30336_3_gram12_left : Option (Grid 12) := box30336_3_gram12_leftRows.map Grid.ofRows
private theorem box30336_3_gram12_left_eq : splitChild? row30336Orientation.signs box30336_3_gram12_run0 0 0 7 8 (63937605559042) false = box30336_3_gram12_left := by decide +kernel

private def box30336_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_3_gram12_run0 0 0 7 8 (63937605559042) true).map Grid.toRows)
private def box30336_3_gram12_right : Option (Grid 12) := box30336_3_gram12_rightRows.map Grid.ofRows
private theorem box30336_3_gram12_right_eq : splitChild? row30336Orientation.signs box30336_3_gram12_run0 0 0 7 8 (63937605559042) true = box30336_3_gram12_right := by decide +kernel

private def box30336_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_3_gram12_left.bind (run row30336Orientation.signs 32 0x92869284827472b142b1b251213042b931b972a832a89387b2878296429621b587b392b1b251213031b972a832a8b3879387b287829621b5b1a5a89487b392b1213031b972a832a8a3b7b9a798a7ba876487b3879387b287829621b5b1a591b4a89487b392a3326072a832a8a3b7a1b798a7ba87b487b3879387b2878296a89487b392a3603272a8a3b798a7ba87b3879387829671a4a89487b392a3a3b7a1b798a7ba87b3879387a894987487b3b38787b3ba8398a7b387))).map Grid.toRows)
private def box30336_3_gram13_run0 : Option (Grid 12) := box30336_3_gram13_run0Rows.map Grid.ofRows
private theorem box30336_3_gram13_run0_eq : (box30336_3_gram12_left.bind (run row30336Orientation.signs 32 0x92869284827472b142b1b251213042b931b972a832a89387b2878296429621b587b392b1b251213031b972a832a8b3879387b287829621b5b1a5a89487b392b1213031b972a832a8a3b7b9a798a7ba876487b3879387b287829621b5b1a591b4a89487b392a3326072a832a8a3b7a1b798a7ba87b487b3879387b2878296a89487b392a3603272a8a3b798a7ba87b3879387829671a4a89487b392a3a3b7a1b798a7ba87b3879387a894987487b3b38787b3ba8398a7b387)) = box30336_3_gram13_run0 := by decide +kernel

private def box30336_3_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_3_gram13_run0.bind (run row30336Orientation.signs 32 0x92869284827472b142b1b251213042b931b972a832a89387b2878296429621b587b392b1b251213031b972a832a8b3879387b287829621b5b1a5a89487b392b1213031b972a832a8a3b7b9a798a7ba876487b3879387b287829621b5b1a591b4a89487b392a3326072a832a8a3b7a1b798a7ba87b487b387))).map Grid.toRows)
private def box30336_3_gram13_run32 : Option (Grid 12) := box30336_3_gram13_run32Rows.map Grid.ofRows
private theorem box30336_3_gram13_run32_eq : (box30336_3_gram13_run0.bind (run row30336Orientation.signs 32 0x92869284827472b142b1b251213042b931b972a832a89387b2878296429621b587b392b1b251213031b972a832a8b3879387b287829621b5b1a5a89487b392b1213031b972a832a8a3b7b9a798a7ba876487b3879387b287829621b5b1a591b4a89487b392a3326072a832a8a3b7a1b798a7ba87b487b387)) = box30336_3_gram13_run32 := by decide +kernel

private def box30336_3_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_3_gram13_run32.bind (run row30336Orientation.signs 28 0x92869284827472b142b1b251213042b931b972a832a89387b2878296429621b587b392b1b251213031b972a832a8b3879387b287829621b5))).map Grid.toRows)
private def box30336_3_gram13_run64 : Option (Grid 12) := box30336_3_gram13_run64Rows.map Grid.ofRows
private theorem box30336_3_gram13_run64_eq : (box30336_3_gram13_run32.bind (run row30336Orientation.signs 28 0x92869284827472b142b1b251213042b931b972a832a89387b2878296429621b587b392b1b251213031b972a832a8b3879387b287829621b5)) = box30336_3_gram13_run64 := by decide +kernel

private theorem box30336_3_gram13_run : box30336_3_gram12_left.bind (run row30336Orientation.signs 92 0x92869284827472b142b1b251213042b931b972a832a89387b2878296429621b587b392b1b251213031b972a832a8b3879387b287829621b5b1a5a89487b392b1213031b972a832a8a3b7b9a798a7ba876487b3879387b287829621b5b1a591b4a89487b392a3326072a832a8a3b7a1b798a7ba87b487b3879387b2878296a89487b392a3603272a8a3b798a7ba87b3879387829671a4a89487b392a3a3b7a1b798a7ba87b3879387a894987487b3b38787b3ba8398a7b387) = box30336_3_gram13_run64 :=
  run_from_eq row30336Orientation.signs 32 60 0x92869284827472b142b1b251213042b931b972a832a89387b2878296429621b587b392b1b251213031b972a832a8b3879387b287829621b5b1a5a89487b392b1213031b972a832a8a3b7b9a798a7ba876487b3879387b287829621b5b1a591b4a89487b392a3326072a832a8a3b7a1b798a7ba87b487b3879387b2878296a89487b392a3603272a8a3b798a7ba87b3879387829671a4a89487b392a3a3b7a1b798a7ba87b3879387a894987487b3b38787b3ba8398a7b387 box30336_3_gram13_run0_eq (run_from_eq row30336Orientation.signs 32 28 0x92869284827472b142b1b251213042b931b972a832a89387b2878296429621b587b392b1b251213031b972a832a8b3879387b287829621b5b1a5a89487b392b1213031b972a832a8a3b7b9a798a7ba876487b3879387b287829621b5b1a591b4a89487b392a3326072a832a8a3b7a1b798a7ba87b487b387 box30336_3_gram13_run32_eq (box30336_3_gram13_run64_eq))

def box30336_3_gram13 : Tree 12 := .close 92 0x92869284827472b142b1b251213042b931b972a832a89387b2878296429621b587b392b1b251213031b972a832a8b3879387b287829621b5b1a5a89487b392b1213031b972a832a8a3b7b9a798a7ba876487b3879387b287829621b5b1a591b4a89487b392a3326072a832a8a3b7a1b798a7ba87b487b3879387b2878296a89487b392a3603272a8a3b798a7ba87b3879387829671a4a89487b392a3a3b7a1b798a7ba87b3879387a894987487b3b38787b3ba8398a7b387
private theorem box30336_3_gram13_checked : box30336_3_gram13.checkToFrom row30336Orientation.signs (fun _ => false) box30336_3_gram12_left = true :=
  Tree.checkToFrom_close_eq box30336_3_gram13_run (by decide +kernel)

private def box30336_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_3_gram12_right.bind (run row30336Orientation.signs 1 0x6487))).map Grid.toRows)
private def box30336_3_gram14_run0 : Option (Grid 12) := box30336_3_gram14_run0Rows.map Grid.ofRows
private theorem box30336_3_gram14_run0_eq : (box30336_3_gram12_right.bind (run row30336Orientation.signs 1 0x6487)) = box30336_3_gram14_run0 := by decide +kernel

private theorem box30336_3_gram14_run : box30336_3_gram12_right.bind (run row30336Orientation.signs 1 0x6487) = box30336_3_gram14_run0 :=
  box30336_3_gram14_run0_eq

private def box30336_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_3_gram14_run0 0 0 4 7 (-87492275760244) false).map Grid.toRows)
private def box30336_3_gram14_left : Option (Grid 12) := box30336_3_gram14_leftRows.map Grid.ofRows
private theorem box30336_3_gram14_left_eq : splitChild? row30336Orientation.signs box30336_3_gram14_run0 0 0 4 7 (-87492275760244) false = box30336_3_gram14_left := by decide +kernel

private def box30336_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_3_gram14_run0 0 0 4 7 (-87492275760244) true).map Grid.toRows)
private def box30336_3_gram14_right : Option (Grid 12) := box30336_3_gram14_rightRows.map Grid.ofRows
private theorem box30336_3_gram14_right_eq : splitChild? row30336Orientation.signs box30336_3_gram14_run0 0 0 4 7 (-87492275760244) true = box30336_3_gram14_right := by decide +kernel

private def box30336_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_3_gram14_left.bind (run row30336Orientation.signs 32 0x721072a621767283708380a2769182a032a0612082a672a6617480a37263a063a6326032769132a0612072a882a66184817482a360a3a0515021213031b732a691a471a4a694a174a197648771b4a974))).map Grid.toRows)
private def box30336_3_gram15_run0 : Option (Grid 12) := box30336_3_gram15_run0Rows.map Grid.ofRows
private theorem box30336_3_gram15_run0_eq : (box30336_3_gram14_left.bind (run row30336Orientation.signs 32 0x721072a621767283708380a2769182a032a0612082a672a6617480a37263a063a6326032769132a0612072a882a66184817482a360a3a0515021213031b732a691a471a4a694a174a197648771b4a974)) = box30336_3_gram15_run0 := by decide +kernel

private def box30336_3_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_3_gram15_run0.bind (run row30336Orientation.signs 8 0x721072a621767283708380a2769182a0))).map Grid.toRows)
private def box30336_3_gram15_run32 : Option (Grid 12) := box30336_3_gram15_run32Rows.map Grid.ofRows
private theorem box30336_3_gram15_run32_eq : (box30336_3_gram15_run0.bind (run row30336Orientation.signs 8 0x721072a621767283708380a2769182a0)) = box30336_3_gram15_run32 := by decide +kernel

private theorem box30336_3_gram15_run : box30336_3_gram14_left.bind (run row30336Orientation.signs 40 0x721072a621767283708380a2769182a032a0612082a672a6617480a37263a063a6326032769132a0612072a882a66184817482a360a3a0515021213031b732a691a471a4a694a174a197648771b4a974) = box30336_3_gram15_run32 :=
  run_from_eq row30336Orientation.signs 32 8 0x721072a621767283708380a2769182a032a0612082a672a6617480a37263a063a6326032769132a0612072a882a66184817482a360a3a0515021213031b732a691a471a4a694a174a197648771b4a974 box30336_3_gram15_run0_eq (box30336_3_gram15_run32_eq)

def box30336_3_gram15 : Tree 12 := .close 40 0x721072a621767283708380a2769182a032a0612082a672a6617480a37263a063a6326032769132a0612072a882a66184817482a360a3a0515021213031b732a691a471a4a694a174a197648771b4a974
private theorem box30336_3_gram15_checked : box30336_3_gram15.checkToFrom row30336Orientation.signs (fun _ => false) box30336_3_gram14_left = true :=
  Tree.checkToFrom_close_eq box30336_3_gram15_run (by decide +kernel)

private def box30336_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_3_gram14_right.bind (run row30336Orientation.signs 6 0x71a4a19771a4a197ba94a974))).map Grid.toRows)
private def box30336_3_gram16_run0 : Option (Grid 12) := box30336_3_gram16_run0Rows.map Grid.ofRows
private theorem box30336_3_gram16_run0_eq : (box30336_3_gram14_right.bind (run row30336Orientation.signs 6 0x71a4a19771a4a197ba94a974)) = box30336_3_gram16_run0 := by decide +kernel

private theorem box30336_3_gram16_run : box30336_3_gram14_right.bind (run row30336Orientation.signs 6 0x71a4a19771a4a197ba94a974) = box30336_3_gram16_run0 :=
  box30336_3_gram16_run0_eq

private def box30336_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_3_gram16_run0 0 0 7 8 (87492275760242) false).map Grid.toRows)
private def box30336_3_gram16_left : Option (Grid 12) := box30336_3_gram16_leftRows.map Grid.ofRows
private theorem box30336_3_gram16_left_eq : splitChild? row30336Orientation.signs box30336_3_gram16_run0 0 0 7 8 (87492275760242) false = box30336_3_gram16_left := by decide +kernel

private def box30336_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_3_gram16_run0 0 0 7 8 (87492275760242) true).map Grid.toRows)
private def box30336_3_gram16_right : Option (Grid 12) := box30336_3_gram16_rightRows.map Grid.ofRows
private theorem box30336_3_gram16_right_eq : splitChild? row30336Orientation.signs box30336_3_gram16_run0 0 0 7 8 (87492275760242) true = box30336_3_gram16_right := by decide +kernel

private def box30336_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_3_gram16_left.bind (run row30336Orientation.signs 13 0x92a371a49384a197438771b49874a3b743b798a7ba87b487b387))).map Grid.toRows)
private def box30336_3_gram17_run0 : Option (Grid 12) := box30336_3_gram17_run0Rows.map Grid.ofRows
private theorem box30336_3_gram17_run0_eq : (box30336_3_gram16_left.bind (run row30336Orientation.signs 13 0x92a371a49384a197438771b49874a3b743b798a7ba87b487b387)) = box30336_3_gram17_run0 := by decide +kernel

private theorem box30336_3_gram17_run : box30336_3_gram16_left.bind (run row30336Orientation.signs 13 0x92a371a49384a197438771b49874a3b743b798a7ba87b487b387) = box30336_3_gram17_run0 :=
  box30336_3_gram17_run0_eq

private def box30336_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_3_gram17_run0 0 0 4 7 (-75714940659644) false).map Grid.toRows)
private def box30336_3_gram17_left : Option (Grid 12) := box30336_3_gram17_leftRows.map Grid.ofRows
private theorem box30336_3_gram17_left_eq : splitChild? row30336Orientation.signs box30336_3_gram17_run0 0 0 4 7 (-75714940659644) false = box30336_3_gram17_left := by decide +kernel

private def box30336_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_3_gram17_run0 0 0 4 7 (-75714940659644) true).map Grid.toRows)
private def box30336_3_gram17_right : Option (Grid 12) := box30336_3_gram17_rightRows.map Grid.ofRows
private theorem box30336_3_gram17_right_eq : splitChild? row30336Orientation.signs box30336_3_gram17_run0 0 0 4 7 (-75714940659644) true = box30336_3_gram17_right := by decide +kernel

private def box30336_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_3_gram17_left.bind (run row30336Orientation.signs 24 0x321032a821a831b78296b1a571b4a17481749271213072a832a831b7b48782a6829671b491a471a4a894a694a9749874))).map Grid.toRows)
private def box30336_3_gram18_run0 : Option (Grid 12) := box30336_3_gram18_run0Rows.map Grid.ofRows
private theorem box30336_3_gram18_run0_eq : (box30336_3_gram17_left.bind (run row30336Orientation.signs 24 0x321032a821a831b78296b1a571b4a17481749271213072a832a831b7b48782a6829671b491a471a4a894a694a9749874)) = box30336_3_gram18_run0 := by decide +kernel

private theorem box30336_3_gram18_run : box30336_3_gram17_left.bind (run row30336Orientation.signs 24 0x321032a821a831b78296b1a571b4a17481749271213072a832a831b7b48782a6829671b491a471a4a894a694a9749874) = box30336_3_gram18_run0 :=
  box30336_3_gram18_run0_eq

def box30336_3_gram18 : Tree 12 := .close 24 0x321032a821a831b78296b1a571b4a17481749271213072a832a831b7b48782a6829671b491a471a4a894a694a9749874
private theorem box30336_3_gram18_checked : box30336_3_gram18.checkToFrom row30336Orientation.signs (fun _ => false) box30336_3_gram17_left = true :=
  Tree.checkToFrom_close_eq box30336_3_gram18_run (by decide +kernel)

private def box30336_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_3_gram17_right.bind (run row30336Orientation.signs 27 0x321031b932a82198b9a782969286938492a382a3321032a821a8a3b731b743878296b1a571a4a89481949384ba74a9749874a1748174))).map Grid.toRows)
private def box30336_3_gram19_run0 : Option (Grid 12) := box30336_3_gram19_run0Rows.map Grid.ofRows
private theorem box30336_3_gram19_run0_eq : (box30336_3_gram17_right.bind (run row30336Orientation.signs 27 0x321031b932a82198b9a782969286938492a382a3321032a821a8a3b731b743878296b1a571a4a89481949384ba74a9749874a1748174)) = box30336_3_gram19_run0 := by decide +kernel

private theorem box30336_3_gram19_run : box30336_3_gram17_right.bind (run row30336Orientation.signs 27 0x321031b932a82198b9a782969286938492a382a3321032a821a8a3b731b743878296b1a571a4a89481949384ba74a9749874a1748174) = box30336_3_gram19_run0 :=
  box30336_3_gram19_run0_eq

def box30336_3_gram19 : Tree 12 := .close 27 0x321031b932a82198b9a782969286938492a382a3321032a821a8a3b731b743878296b1a571a4a89481949384ba74a9749874a1748174
private theorem box30336_3_gram19_checked : box30336_3_gram19.checkToFrom row30336Orientation.signs (fun _ => false) box30336_3_gram17_right = true :=
  Tree.checkToFrom_close_eq box30336_3_gram19_run (by decide +kernel)

def box30336_3_gram17 : Tree 12 := .split 13 0x92a371a49384a197438771b49874a3b743b798a7ba87b487b387 4 7 (-75714940659644) box30336_3_gram18 box30336_3_gram19
private theorem box30336_3_gram17_checked : box30336_3_gram17.checkToFrom row30336Orientation.signs (fun _ => false) box30336_3_gram16_left = true :=
  Tree.checkToFrom_split_eq box30336_3_gram17_run box30336_3_gram17_left_eq box30336_3_gram17_right_eq box30336_3_gram18_checked box30336_3_gram19_checked

private def box30336_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_3_gram16_right.bind (run row30336Orientation.signs 5 0xa694a3b7a6876487b387))).map Grid.toRows)
private def box30336_3_gram20_run0 : Option (Grid 12) := box30336_3_gram20_run0Rows.map Grid.ofRows
private theorem box30336_3_gram20_run0_eq : (box30336_3_gram16_right.bind (run row30336Orientation.signs 5 0xa694a3b7a6876487b387)) = box30336_3_gram20_run0 := by decide +kernel

private theorem box30336_3_gram20_run : box30336_3_gram16_right.bind (run row30336Orientation.signs 5 0xa694a3b7a6876487b387) = box30336_3_gram20_run0 :=
  box30336_3_gram20_run0_eq

private def box30336_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_3_gram20_run0 0 0 4 7 (-75714940659644) false).map Grid.toRows)
private def box30336_3_gram20_left : Option (Grid 12) := box30336_3_gram20_leftRows.map Grid.ofRows
private theorem box30336_3_gram20_left_eq : splitChild? row30336Orientation.signs box30336_3_gram20_run0 0 0 4 7 (-75714940659644) false = box30336_3_gram20_left := by decide +kernel

private def box30336_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_3_gram20_run0 0 0 4 7 (-75714940659644) true).map Grid.toRows)
private def box30336_3_gram20_right : Option (Grid 12) := box30336_3_gram20_rightRows.map Grid.ofRows
private theorem box30336_3_gram20_right_eq : splitChild? row30336Orientation.signs box30336_3_gram20_run0 0 0 4 7 (-75714940659644) true = box30336_3_gram20_right := by decide +kernel

private def box30336_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_3_gram20_left.bind (run row30336Orientation.signs 13 0x632060a880a3a0515021213032a831b782a6a694a974a874a174))).map Grid.toRows)
private def box30336_3_gram21_run0 : Option (Grid 12) := box30336_3_gram21_run0Rows.map Grid.ofRows
private theorem box30336_3_gram21_run0_eq : (box30336_3_gram20_left.bind (run row30336Orientation.signs 13 0x632060a880a3a0515021213032a831b782a6a694a974a874a174)) = box30336_3_gram21_run0 := by decide +kernel

private theorem box30336_3_gram21_run : box30336_3_gram20_left.bind (run row30336Orientation.signs 13 0x632060a880a3a0515021213032a831b782a6a694a974a874a174) = box30336_3_gram21_run0 :=
  box30336_3_gram21_run0_eq

def box30336_3_gram21 : Tree 12 := .close 13 0x632060a880a3a0515021213032a831b782a6a694a974a874a174
private theorem box30336_3_gram21_checked : box30336_3_gram21.checkToFrom row30336Orientation.signs (fun _ => false) box30336_3_gram20_left = true :=
  Tree.checkToFrom_close_eq box30336_3_gram21_run (by decide +kernel)

private def box30336_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_3_gram20_right.bind (run row30336Orientation.signs 32 0x321032a88296219692863184617482a381a2617292b17691b25132a02130612032a860a8a3b731b7b9a743878296b1a56184ba749874a17480a3a0515021213092a872a832a8a3b743b731b798a7a197ba87b48782a671a476948194a974a8749874))).map Grid.toRows)
private def box30336_3_gram22_run0 : Option (Grid 12) := box30336_3_gram22_run0Rows.map Grid.ofRows
private theorem box30336_3_gram22_run0_eq : (box30336_3_gram20_right.bind (run row30336Orientation.signs 32 0x321032a88296219692863184617482a381a2617292b17691b25132a02130612032a860a8a3b731b7b9a743878296b1a56184ba749874a17480a3a0515021213092a872a832a8a3b743b731b798a7a197ba87b48782a671a476948194a974a8749874)) = box30336_3_gram22_run0 := by decide +kernel

private def box30336_3_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_3_gram22_run0.bind (run row30336Orientation.signs 17 0x321032a88296219692863184617482a381a2617292b17691b25132a02130612032a8))).map Grid.toRows)
private def box30336_3_gram22_run32 : Option (Grid 12) := box30336_3_gram22_run32Rows.map Grid.ofRows
private theorem box30336_3_gram22_run32_eq : (box30336_3_gram22_run0.bind (run row30336Orientation.signs 17 0x321032a88296219692863184617482a381a2617292b17691b25132a02130612032a8)) = box30336_3_gram22_run32 := by decide +kernel

private theorem box30336_3_gram22_run : box30336_3_gram20_right.bind (run row30336Orientation.signs 49 0x321032a88296219692863184617482a381a2617292b17691b25132a02130612032a860a8a3b731b7b9a743878296b1a56184ba749874a17480a3a0515021213092a872a832a8a3b743b731b798a7a197ba87b48782a671a476948194a974a8749874) = box30336_3_gram22_run32 :=
  run_from_eq row30336Orientation.signs 32 17 0x321032a88296219692863184617482a381a2617292b17691b25132a02130612032a860a8a3b731b7b9a743878296b1a56184ba749874a17480a3a0515021213092a872a832a8a3b743b731b798a7a197ba87b48782a671a476948194a974a8749874 box30336_3_gram22_run0_eq (box30336_3_gram22_run32_eq)

def box30336_3_gram22 : Tree 12 := .close 49 0x321032a88296219692863184617482a381a2617292b17691b25132a02130612032a860a8a3b731b7b9a743878296b1a56184ba749874a17480a3a0515021213092a872a832a8a3b743b731b798a7a197ba87b48782a671a476948194a974a8749874
private theorem box30336_3_gram22_checked : box30336_3_gram22.checkToFrom row30336Orientation.signs (fun _ => false) box30336_3_gram20_right = true :=
  Tree.checkToFrom_close_eq box30336_3_gram22_run (by decide +kernel)

def box30336_3_gram20 : Tree 12 := .split 5 0xa694a3b7a6876487b387 4 7 (-75714940659644) box30336_3_gram21 box30336_3_gram22
private theorem box30336_3_gram20_checked : box30336_3_gram20.checkToFrom row30336Orientation.signs (fun _ => false) box30336_3_gram16_right = true :=
  Tree.checkToFrom_split_eq box30336_3_gram20_run box30336_3_gram20_left_eq box30336_3_gram20_right_eq box30336_3_gram21_checked box30336_3_gram22_checked

def box30336_3_gram16 : Tree 12 := .split 6 0x71a4a19771a4a197ba94a974 7 8 (87492275760242) box30336_3_gram17 box30336_3_gram20
private theorem box30336_3_gram16_checked : box30336_3_gram16.checkToFrom row30336Orientation.signs (fun _ => false) box30336_3_gram14_right = true :=
  Tree.checkToFrom_split_eq box30336_3_gram16_run box30336_3_gram16_left_eq box30336_3_gram16_right_eq box30336_3_gram17_checked box30336_3_gram20_checked

def box30336_3_gram14 : Tree 12 := .split 1 0x6487 4 7 (-87492275760244) box30336_3_gram15 box30336_3_gram16
private theorem box30336_3_gram14_checked : box30336_3_gram14.checkToFrom row30336Orientation.signs (fun _ => false) box30336_3_gram12_right = true :=
  Tree.checkToFrom_split_eq box30336_3_gram14_run box30336_3_gram14_left_eq box30336_3_gram14_right_eq box30336_3_gram15_checked box30336_3_gram16_checked

def box30336_3_gram12 : Tree 12 := .split 2 0x71b4a974 7 8 (63937605559042) box30336_3_gram13 box30336_3_gram14
private theorem box30336_3_gram12_checked : box30336_3_gram12.checkToFrom row30336Orientation.signs (fun _ => false) box30336_3_gram11_left = true :=
  Tree.checkToFrom_split_eq box30336_3_gram12_run box30336_3_gram12_left_eq box30336_3_gram12_right_eq box30336_3_gram13_checked box30336_3_gram14_checked

private def box30336_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_3_gram11_right.bind (run row30336Orientation.signs 27 0x71b491a49374a174817474a9a3b743b771b4ba74a97474a9a97474a9a97474a9a97474a9a19771b4a97474a9a97474a9ba947194a974))).map Grid.toRows)
private def box30336_3_gram23_run0 : Option (Grid 12) := box30336_3_gram23_run0Rows.map Grid.ofRows
private theorem box30336_3_gram23_run0_eq : (box30336_3_gram11_right.bind (run row30336Orientation.signs 27 0x71b491a49374a174817474a9a3b743b771b4ba74a97474a9a97474a9a97474a9a97474a9a19771b4a97474a9a97474a9ba947194a974)) = box30336_3_gram23_run0 := by decide +kernel

private theorem box30336_3_gram23_run : box30336_3_gram11_right.bind (run row30336Orientation.signs 27 0x71b491a49374a174817474a9a3b743b771b4ba74a97474a9a97474a9a97474a9a97474a9a19771b4a97474a9a97474a9ba947194a974) = box30336_3_gram23_run0 :=
  box30336_3_gram23_run0_eq

private def box30336_3_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_3_gram23_run0 0 0 7 8 (63937605559042) false).map Grid.toRows)
private def box30336_3_gram23_left : Option (Grid 12) := box30336_3_gram23_leftRows.map Grid.ofRows
private theorem box30336_3_gram23_left_eq : splitChild? row30336Orientation.signs box30336_3_gram23_run0 0 0 7 8 (63937605559042) false = box30336_3_gram23_left := by decide +kernel

private def box30336_3_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_3_gram23_run0 0 0 7 8 (63937605559042) true).map Grid.toRows)
private def box30336_3_gram23_right : Option (Grid 12) := box30336_3_gram23_rightRows.map Grid.ofRows
private theorem box30336_3_gram23_right_eq : splitChild? row30336Orientation.signs box30336_3_gram23_run0 0 0 7 8 (63937605559042) true = box30336_3_gram23_right := by decide +kernel

private def box30336_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_3_gram23_left.bind (run row30336Orientation.signs 16 0x932121303120321031b993a832a821a8b9a782969286a8949874817492a39871))).map Grid.toRows)
private def box30336_3_gram24_run0 : Option (Grid 12) := box30336_3_gram24_run0Rows.map Grid.ofRows
private theorem box30336_3_gram24_run0_eq : (box30336_3_gram23_left.bind (run row30336Orientation.signs 16 0x932121303120321031b993a832a821a8b9a782969286a8949874817492a39871)) = box30336_3_gram24_run0 := by decide +kernel

private theorem box30336_3_gram24_run : box30336_3_gram23_left.bind (run row30336Orientation.signs 16 0x932121303120321031b993a832a821a8b9a782969286a8949874817492a39871) = box30336_3_gram24_run0 :=
  box30336_3_gram24_run0_eq

def box30336_3_gram24 : Tree 12 := .close 16 0x932121303120321031b993a832a821a8b9a782969286a8949874817492a39871
private theorem box30336_3_gram24_checked : box30336_3_gram24.checkToFrom row30336Orientation.signs (fun _ => false) box30336_3_gram23_left = true :=
  Tree.checkToFrom_close_eq box30336_3_gram24_run (by decide +kernel)

private def box30336_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_3_gram23_right.bind (run row30336Orientation.signs 32 0x632132a0a230213063206120312032a860a8a698219882969286a8946184987492a382a380a3a06381a26032a05150212130321063a832a821a8a698649831b78296b1a571b492a3a69374a993a8a894a6949874a3b798a76487ba74a974a874))).map Grid.toRows)
private def box30336_3_gram25_run0 : Option (Grid 12) := box30336_3_gram25_run0Rows.map Grid.ofRows
private theorem box30336_3_gram25_run0_eq : (box30336_3_gram23_right.bind (run row30336Orientation.signs 32 0x632132a0a230213063206120312032a860a8a698219882969286a8946184987492a382a380a3a06381a26032a05150212130321063a832a821a8a698649831b78296b1a571b492a3a69374a993a8a894a6949874a3b798a76487ba74a974a874)) = box30336_3_gram25_run0 := by decide +kernel

private def box30336_3_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_3_gram25_run0.bind (run row30336Orientation.signs 16 0x632132a0a230213063206120312032a860a8a698219882969286a89461849874))).map Grid.toRows)
private def box30336_3_gram25_run32 : Option (Grid 12) := box30336_3_gram25_run32Rows.map Grid.ofRows
private theorem box30336_3_gram25_run32_eq : (box30336_3_gram25_run0.bind (run row30336Orientation.signs 16 0x632132a0a230213063206120312032a860a8a698219882969286a89461849874)) = box30336_3_gram25_run32 := by decide +kernel

private theorem box30336_3_gram25_run : box30336_3_gram23_right.bind (run row30336Orientation.signs 48 0x632132a0a230213063206120312032a860a8a698219882969286a8946184987492a382a380a3a06381a26032a05150212130321063a832a821a8a698649831b78296b1a571b492a3a69374a993a8a894a6949874a3b798a76487ba74a974a874) = box30336_3_gram25_run32 :=
  run_from_eq row30336Orientation.signs 32 16 0x632132a0a230213063206120312032a860a8a698219882969286a8946184987492a382a380a3a06381a26032a05150212130321063a832a821a8a698649831b78296b1a571b492a3a69374a993a8a894a6949874a3b798a76487ba74a974a874 box30336_3_gram25_run0_eq (box30336_3_gram25_run32_eq)

def box30336_3_gram25 : Tree 12 := .close 48 0x632132a0a230213063206120312032a860a8a698219882969286a8946184987492a382a380a3a06381a26032a05150212130321063a832a821a8a698649831b78296b1a571b492a3a69374a993a8a894a6949874a3b798a76487ba74a974a874
private theorem box30336_3_gram25_checked : box30336_3_gram25.checkToFrom row30336Orientation.signs (fun _ => false) box30336_3_gram23_right = true :=
  Tree.checkToFrom_close_eq box30336_3_gram25_run (by decide +kernel)

def box30336_3_gram23 : Tree 12 := .split 27 0x71b491a49374a174817474a9a3b743b771b4ba74a97474a9a97474a9a97474a9a97474a9a19771b4a97474a9a97474a9ba947194a974 7 8 (63937605559042) box30336_3_gram24 box30336_3_gram25
private theorem box30336_3_gram23_checked : box30336_3_gram23.checkToFrom row30336Orientation.signs (fun _ => false) box30336_3_gram11_right = true :=
  Tree.checkToFrom_split_eq box30336_3_gram23_run box30336_3_gram23_left_eq box30336_3_gram23_right_eq box30336_3_gram24_checked box30336_3_gram25_checked

def box30336_3_gram11 : Tree 12 := .split 1 0xb387 4 7 (-63937605559043) box30336_3_gram12 box30336_3_gram23
private theorem box30336_3_gram11_checked : box30336_3_gram11.checkToFrom row30336Orientation.signs (fun _ => false) box30336_3_gram10_left = true :=
  Tree.checkToFrom_split_eq box30336_3_gram11_run box30336_3_gram11_left_eq box30336_3_gram11_right_eq box30336_3_gram12_checked box30336_3_gram23_checked

private def box30336_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_3_gram10_right.bind (run row30336Orientation.signs 2 0x75a872a8))).map Grid.toRows)
private def box30336_3_gram26_run0 : Option (Grid 12) := box30336_3_gram26_run0Rows.map Grid.ofRows
private theorem box30336_3_gram26_run0_eq : (box30336_3_gram10_right.bind (run row30336Orientation.signs 2 0x75a872a8)) = box30336_3_gram26_run0 := by decide +kernel

private theorem box30336_3_gram26_run : box30336_3_gram10_right.bind (run row30336Orientation.signs 2 0x75a872a8) = box30336_3_gram26_run0 :=
  box30336_3_gram26_run0_eq

private def box30336_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_3_gram26_run0 0 0 4 7 (-63937605559043) false).map Grid.toRows)
private def box30336_3_gram26_left : Option (Grid 12) := box30336_3_gram26_leftRows.map Grid.ofRows
private theorem box30336_3_gram26_left_eq : splitChild? row30336Orientation.signs box30336_3_gram26_run0 0 0 4 7 (-63937605559043) false = box30336_3_gram26_left := by decide +kernel

private def box30336_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_3_gram26_run0 0 0 4 7 (-63937605559043) true).map Grid.toRows)
private def box30336_3_gram26_right : Option (Grid 12) := box30336_3_gram26_rightRows.map Grid.ofRows
private theorem box30336_3_gram26_right_eq : splitChild? row30336Orientation.signs box30336_3_gram26_run0 0 0 4 7 (-63937605559043) true = box30336_3_gram26_right := by decide +kernel

private def box30336_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_3_gram26_left.bind (run row30336Orientation.signs 7 0xa19771a4a694a197648771b4a974))).map Grid.toRows)
private def box30336_3_gram27_run0 : Option (Grid 12) := box30336_3_gram27_run0Rows.map Grid.ofRows
private theorem box30336_3_gram27_run0_eq : (box30336_3_gram26_left.bind (run row30336Orientation.signs 7 0xa19771a4a694a197648771b4a974)) = box30336_3_gram27_run0 := by decide +kernel

private theorem box30336_3_gram27_run : box30336_3_gram26_left.bind (run row30336Orientation.signs 7 0xa19771a4a694a197648771b4a974) = box30336_3_gram27_run0 :=
  box30336_3_gram27_run0_eq

private def box30336_3_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_3_gram27_run0 0 0 7 8 (140044625344391) false).map Grid.toRows)
private def box30336_3_gram27_left : Option (Grid 12) := box30336_3_gram27_leftRows.map Grid.ofRows
private theorem box30336_3_gram27_left_eq : splitChild? row30336Orientation.signs box30336_3_gram27_run0 0 0 7 8 (140044625344391) false = box30336_3_gram27_left := by decide +kernel

private def box30336_3_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_3_gram27_run0 0 0 7 8 (140044625344391) true).map Grid.toRows)
private def box30336_3_gram27_right : Option (Grid 12) := box30336_3_gram27_rightRows.map Grid.ofRows
private theorem box30336_3_gram27_right_eq : splitChild? row30336Orientation.signs box30336_3_gram27_run0 0 0 7 8 (140044625344391) true = box30336_3_gram27_right := by decide +kernel

private def box30336_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_3_gram27_left.bind (run row30336Orientation.signs 7 0x728682a676a853b7ba87a687b387))).map Grid.toRows)
private def box30336_3_gram28_run0 : Option (Grid 12) := box30336_3_gram28_run0Rows.map Grid.ofRows
private theorem box30336_3_gram28_run0_eq : (box30336_3_gram27_left.bind (run row30336Orientation.signs 7 0x728682a676a853b7ba87a687b387)) = box30336_3_gram28_run0 := by decide +kernel

private theorem box30336_3_gram28_run : box30336_3_gram27_left.bind (run row30336Orientation.signs 7 0x728682a676a853b7ba87a687b387) = box30336_3_gram28_run0 :=
  box30336_3_gram28_run0_eq

private def box30336_3_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_3_gram28_run0 0 0 4 7 (-87492275760244) false).map Grid.toRows)
private def box30336_3_gram28_left : Option (Grid 12) := box30336_3_gram28_leftRows.map Grid.ofRows
private theorem box30336_3_gram28_left_eq : splitChild? row30336Orientation.signs box30336_3_gram28_run0 0 0 4 7 (-87492275760244) false = box30336_3_gram28_left := by decide +kernel

private def box30336_3_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_3_gram28_run0 0 0 4 7 (-87492275760244) true).map Grid.toRows)
private def box30336_3_gram28_right : Option (Grid 12) := box30336_3_gram28_rightRows.map Grid.ofRows
private theorem box30336_3_gram28_right_eq : splitChild? row30336Orientation.signs box30336_3_gram28_run0 0 0 4 7 (-87492275760244) true = box30336_3_gram28_right := by decide +kernel

private def box30336_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_3_gram28_left.bind (run row30336Orientation.signs 17 0x7291927172612130312031b772a632a6217671b491a471a4a69476846184a9748174))).map Grid.toRows)
private def box30336_3_gram29_run0 : Option (Grid 12) := box30336_3_gram29_run0Rows.map Grid.ofRows
private theorem box30336_3_gram29_run0_eq : (box30336_3_gram28_left.bind (run row30336Orientation.signs 17 0x7291927172612130312031b772a632a6217671b491a471a4a69476846184a9748174)) = box30336_3_gram29_run0 := by decide +kernel

private theorem box30336_3_gram29_run : box30336_3_gram28_left.bind (run row30336Orientation.signs 17 0x7291927172612130312031b772a632a6217671b491a471a4a69476846184a9748174) = box30336_3_gram29_run0 :=
  box30336_3_gram29_run0_eq

def box30336_3_gram29 : Tree 12 := .close 17 0x7291927172612130312031b772a632a6217671b491a471a4a69476846184a9748174
private theorem box30336_3_gram29_checked : box30336_3_gram29.checkToFrom row30336Orientation.signs (fun _ => false) box30336_3_gram28_left = true :=
  Tree.checkToFrom_close_eq box30336_3_gram29_run (by decide +kernel)

private def box30336_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_3_gram28_right.bind (run row30336Orientation.signs 32 0xa062607170a6a076708380a260a2a07671a460a3708380a670a66052a0515021213031b7a1972196b1a571a465a36130532031b7a1976052326071a4618465a381a2605250212130532031b7a19771a465a3502132602130532032a8a3b7ba7460325021213092a832a8a3b731b7a19771a4ba94a9749874))).map Grid.toRows)
private def box30336_3_gram30_run0 : Option (Grid 12) := box30336_3_gram30_run0Rows.map Grid.ofRows
private theorem box30336_3_gram30_run0_eq : (box30336_3_gram28_right.bind (run row30336Orientation.signs 32 0xa062607170a6a076708380a260a2a07671a460a3708380a670a66052a0515021213031b7a1972196b1a571a465a36130532031b7a1976052326071a4618465a381a2605250212130532031b7a19771a465a3502132602130532032a8a3b7ba7460325021213092a832a8a3b731b7a19771a4ba94a9749874)) = box30336_3_gram30_run0 := by decide +kernel

private def box30336_3_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_3_gram30_run0.bind (run row30336Orientation.signs 28 0xa062607170a6a076708380a260a2a07671a460a3708380a670a66052a0515021213031b7a1972196b1a571a465a36130532031b7a1976052))).map Grid.toRows)
private def box30336_3_gram30_run32 : Option (Grid 12) := box30336_3_gram30_run32Rows.map Grid.ofRows
private theorem box30336_3_gram30_run32_eq : (box30336_3_gram30_run0.bind (run row30336Orientation.signs 28 0xa062607170a6a076708380a260a2a07671a460a3708380a670a66052a0515021213031b7a1972196b1a571a465a36130532031b7a1976052)) = box30336_3_gram30_run32 := by decide +kernel

private theorem box30336_3_gram30_run : box30336_3_gram28_right.bind (run row30336Orientation.signs 60 0xa062607170a6a076708380a260a2a07671a460a3708380a670a66052a0515021213031b7a1972196b1a571a465a36130532031b7a1976052326071a4618465a381a2605250212130532031b7a19771a465a3502132602130532032a8a3b7ba7460325021213092a832a8a3b731b7a19771a4ba94a9749874) = box30336_3_gram30_run32 :=
  run_from_eq row30336Orientation.signs 32 28 0xa062607170a6a076708380a260a2a07671a460a3708380a670a66052a0515021213031b7a1972196b1a571a465a36130532031b7a1976052326071a4618465a381a2605250212130532031b7a19771a465a3502132602130532032a8a3b7ba7460325021213092a832a8a3b731b7a19771a4ba94a9749874 box30336_3_gram30_run0_eq (box30336_3_gram30_run32_eq)

def box30336_3_gram30 : Tree 12 := .close 60 0xa062607170a6a076708380a260a2a07671a460a3708380a670a66052a0515021213031b7a1972196b1a571a465a36130532031b7a1976052326071a4618465a381a2605250212130532031b7a19771a465a3502132602130532032a8a3b7ba7460325021213092a832a8a3b731b7a19771a4ba94a9749874
private theorem box30336_3_gram30_checked : box30336_3_gram30.checkToFrom row30336Orientation.signs (fun _ => false) box30336_3_gram28_right = true :=
  Tree.checkToFrom_close_eq box30336_3_gram30_run (by decide +kernel)

def box30336_3_gram28 : Tree 12 := .split 7 0x728682a676a853b7ba87a687b387 4 7 (-87492275760244) box30336_3_gram29 box30336_3_gram30
private theorem box30336_3_gram28_checked : box30336_3_gram28.checkToFrom row30336Orientation.signs (fun _ => false) box30336_3_gram27_left = true :=
  Tree.checkToFrom_split_eq box30336_3_gram28_run box30336_3_gram28_left_eq box30336_3_gram28_right_eq box30336_3_gram29_checked box30336_3_gram30_checked

private def box30336_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_3_gram27_right.bind (run row30336Orientation.signs 1 0x6487))).map Grid.toRows)
private def box30336_3_gram31_run0 : Option (Grid 12) := box30336_3_gram31_run0Rows.map Grid.ofRows
private theorem box30336_3_gram31_run0_eq : (box30336_3_gram27_right.bind (run row30336Orientation.signs 1 0x6487)) = box30336_3_gram31_run0 := by decide +kernel

private theorem box30336_3_gram31_run : box30336_3_gram27_right.bind (run row30336Orientation.signs 1 0x6487) = box30336_3_gram31_run0 :=
  box30336_3_gram31_run0_eq

def box30336_3_gram31 : Tree 12 := .close 1 0x6487
private theorem box30336_3_gram31_checked : box30336_3_gram31.checkToFrom row30336Orientation.signs (fun _ => false) box30336_3_gram27_right = true :=
  Tree.checkToFrom_close_eq box30336_3_gram31_run (by decide +kernel)

def box30336_3_gram27 : Tree 12 := .split 7 0xa19771a4a694a197648771b4a974 7 8 (140044625344391) box30336_3_gram28 box30336_3_gram31
private theorem box30336_3_gram27_checked : box30336_3_gram27.checkToFrom row30336Orientation.signs (fun _ => false) box30336_3_gram26_left = true :=
  Tree.checkToFrom_split_eq box30336_3_gram27_run box30336_3_gram27_left_eq box30336_3_gram27_right_eq box30336_3_gram28_checked box30336_3_gram31_checked

private def box30336_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_3_gram26_right.bind (run row30336Orientation.signs 32 0x74a992a8649882a6728671b4a694769481946184a974987474a9649882a6a694a974987474a96498a68787a6a694a974987474a9a97474a9a97474a96498a974987474a9a19771b4a97474a9a97474a9ba947194a974))).map Grid.toRows)
private def box30336_3_gram32_run0 : Option (Grid 12) := box30336_3_gram32_run0Rows.map Grid.ofRows
private theorem box30336_3_gram32_run0_eq : (box30336_3_gram26_right.bind (run row30336Orientation.signs 32 0x74a992a8649882a6728671b4a694769481946184a974987474a9649882a6a694a974987474a96498a68787a6a694a974987474a9a97474a9a97474a96498a974987474a9a19771b4a97474a9a97474a9ba947194a974)) = box30336_3_gram32_run0 := by decide +kernel

private def box30336_3_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_3_gram32_run0.bind (run row30336Orientation.signs 11 0x74a992a8649882a6728671b4a694769481946184a974))).map Grid.toRows)
private def box30336_3_gram32_run32 : Option (Grid 12) := box30336_3_gram32_run32Rows.map Grid.ofRows
private theorem box30336_3_gram32_run32_eq : (box30336_3_gram32_run0.bind (run row30336Orientation.signs 11 0x74a992a8649882a6728671b4a694769481946184a974)) = box30336_3_gram32_run32 := by decide +kernel

private theorem box30336_3_gram32_run : box30336_3_gram26_right.bind (run row30336Orientation.signs 43 0x74a992a8649882a6728671b4a694769481946184a974987474a9649882a6a694a974987474a96498a68787a6a694a974987474a9a97474a9a97474a96498a974987474a9a19771b4a97474a9a97474a9ba947194a974) = box30336_3_gram32_run32 :=
  run_from_eq row30336Orientation.signs 32 11 0x74a992a8649882a6728671b4a694769481946184a974987474a9649882a6a694a974987474a96498a68787a6a694a974987474a9a97474a9a97474a96498a974987474a9a19771b4a97474a9a97474a9ba947194a974 box30336_3_gram32_run0_eq (box30336_3_gram32_run32_eq)

private def box30336_3_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_3_gram32_run32 0 0 7 8 (140590212622411) false).map Grid.toRows)
private def box30336_3_gram32_left : Option (Grid 12) := box30336_3_gram32_leftRows.map Grid.ofRows
private theorem box30336_3_gram32_left_eq : splitChild? row30336Orientation.signs box30336_3_gram32_run32 0 0 7 8 (140590212622411) false = box30336_3_gram32_left := by decide +kernel

private def box30336_3_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_3_gram32_run32 0 0 7 8 (140590212622411) true).map Grid.toRows)
private def box30336_3_gram32_right : Option (Grid 12) := box30336_3_gram32_rightRows.map Grid.ofRows
private theorem box30336_3_gram32_right_eq : splitChild? row30336Orientation.signs box30336_3_gram32_run32 0 0 7 8 (140590212622411) true = box30336_3_gram32_right := by decide +kernel

private def box30336_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_3_gram32_left.bind (run row30336Orientation.signs 32 0x217421a371838173716381a261a231a261727162a14272b142b1b241423121303120321063a832a8a3b743b731b7b38782a642962176b1a571b4a69476946184ba74a1746174))).map Grid.toRows)
private def box30336_3_gram33_run0 : Option (Grid 12) := box30336_3_gram33_run0Rows.map Grid.ofRows
private theorem box30336_3_gram33_run0_eq : (box30336_3_gram32_left.bind (run row30336Orientation.signs 32 0x217421a371838173716381a261a231a261727162a14272b142b1b241423121303120321063a832a8a3b743b731b7b38782a642962176b1a571b4a69476946184ba74a1746174)) = box30336_3_gram33_run0 := by decide +kernel

private def box30336_3_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_3_gram33_run0.bind (run row30336Orientation.signs 3 0x217421a37183))).map Grid.toRows)
private def box30336_3_gram33_run32 : Option (Grid 12) := box30336_3_gram33_run32Rows.map Grid.ofRows
private theorem box30336_3_gram33_run32_eq : (box30336_3_gram33_run0.bind (run row30336Orientation.signs 3 0x217421a37183)) = box30336_3_gram33_run32 := by decide +kernel

private theorem box30336_3_gram33_run : box30336_3_gram32_left.bind (run row30336Orientation.signs 35 0x217421a371838173716381a261a231a261727162a14272b142b1b241423121303120321063a832a8a3b743b731b7b38782a642962176b1a571b4a69476946184ba74a1746174) = box30336_3_gram33_run32 :=
  run_from_eq row30336Orientation.signs 32 3 0x217421a371838173716381a261a231a261727162a14272b142b1b241423121303120321063a832a8a3b743b731b7b38782a642962176b1a571b4a69476946184ba74a1746174 box30336_3_gram33_run0_eq (box30336_3_gram33_run32_eq)

def box30336_3_gram33 : Tree 12 := .close 35 0x217421a371838173716381a261a231a261727162a14272b142b1b241423121303120321063a832a8a3b743b731b7b38782a642962176b1a571b4a69476946184ba74a1746174
private theorem box30336_3_gram33_checked : box30336_3_gram33.checkToFrom row30336Orientation.signs (fun _ => false) box30336_3_gram32_left = true :=
  Tree.checkToFrom_close_eq box30336_3_gram33_run (by decide +kernel)

private def box30336_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_3_gram32_right.bind (run row30336Orientation.signs 1 0x7684))).map Grid.toRows)
private def box30336_3_gram34_run0 : Option (Grid 12) := box30336_3_gram34_run0Rows.map Grid.ofRows
private theorem box30336_3_gram34_run0_eq : (box30336_3_gram32_right.bind (run row30336Orientation.signs 1 0x7684)) = box30336_3_gram34_run0 := by decide +kernel

private theorem box30336_3_gram34_run : box30336_3_gram32_right.bind (run row30336Orientation.signs 1 0x7684) = box30336_3_gram34_run0 :=
  box30336_3_gram34_run0_eq

def box30336_3_gram34 : Tree 12 := .close 1 0x7684
private theorem box30336_3_gram34_checked : box30336_3_gram34.checkToFrom row30336Orientation.signs (fun _ => false) box30336_3_gram32_right = true :=
  Tree.checkToFrom_close_eq box30336_3_gram34_run (by decide +kernel)

def box30336_3_gram32 : Tree 12 := .split 43 0x74a992a8649882a6728671b4a694769481946184a974987474a9649882a6a694a974987474a96498a68787a6a694a974987474a9a97474a9a97474a96498a974987474a9a19771b4a97474a9a97474a9ba947194a974 7 8 (140590212622411) box30336_3_gram33 box30336_3_gram34
private theorem box30336_3_gram32_checked : box30336_3_gram32.checkToFrom row30336Orientation.signs (fun _ => false) box30336_3_gram26_right = true :=
  Tree.checkToFrom_split_eq box30336_3_gram32_run box30336_3_gram32_left_eq box30336_3_gram32_right_eq box30336_3_gram33_checked box30336_3_gram34_checked

def box30336_3_gram26 : Tree 12 := .split 2 0x75a872a8 4 7 (-63937605559043) box30336_3_gram27 box30336_3_gram32
private theorem box30336_3_gram26_checked : box30336_3_gram26.checkToFrom row30336Orientation.signs (fun _ => false) box30336_3_gram10_right = true :=
  Tree.checkToFrom_split_eq box30336_3_gram26_run box30336_3_gram26_left_eq box30336_3_gram26_right_eq box30336_3_gram27_checked box30336_3_gram32_checked

def box30336_3_gram10 : Tree 12 := .split 1 0x7194 7 8 (111046945961443) box30336_3_gram11 box30336_3_gram26
private theorem box30336_3_gram10_checked : box30336_3_gram10.checkToFrom row30336Orientation.signs (fun _ => false) box30336_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box30336_3_gram10_run box30336_3_gram10_left_eq box30336_3_gram10_right_eq box30336_3_gram11_checked box30336_3_gram26_checked

def box30336_3_gram0 : Tree 12 := .split 4 0x3260603282a37263 4 7 (-111046945961444) box30336_3_gram1 box30336_3_gram10
private theorem box30336_3_gram0_checked : box30336_3_gram0.checkToFrom row30336Orientation.signs (fun _ => false) box30336_3_start = true :=
  Tree.checkToFrom_split_eq box30336_3_gram0_run box30336_3_gram0_left_eq box30336_3_gram0_right_eq box30336_3_gram1_checked box30336_3_gram10_checked

def box30336_3 : CoherenceTree 12 := .box box30336_3_gram0

theorem box30336_3_checked : box30336_3.withAngles row30336Pattern row30336Orientation.signs row30336Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30336Pattern) (s := row30336Orientation.signs) (cuts := row30336Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box30336_3_gram0)
    box30336_3_start_eq box30336_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
