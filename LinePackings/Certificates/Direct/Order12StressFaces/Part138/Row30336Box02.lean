module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30336 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30336_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30336Pattern row30336Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box30336_2_start : Option (Grid 12) := box30336_2_startRows.map Grid.ofRows
private theorem box30336_2_start_eq : (some (angleStart row30336Pattern row30336Cuts (204526754952379, 204896190859312))) = box30336_2_start := by decide +kernel

private def box30336_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_2_start.bind (run row30336Orientation.signs 4 0x3260603282a37263))).map Grid.toRows)
private def box30336_2_gram0_run0 : Option (Grid 12) := box30336_2_gram0_run0Rows.map Grid.ofRows
private theorem box30336_2_gram0_run0_eq : (box30336_2_start.bind (run row30336Orientation.signs 4 0x3260603282a37263)) = box30336_2_gram0_run0 := by decide +kernel

private theorem box30336_2_gram0_run : box30336_2_start.bind (run row30336Orientation.signs 4 0x3260603282a37263) = box30336_2_gram0_run0 :=
  box30336_2_gram0_run0_eq

private def box30336_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_2_gram0_run0 0 0 4 7 (-110324860391599) false).map Grid.toRows)
private def box30336_2_gram0_left : Option (Grid 12) := box30336_2_gram0_leftRows.map Grid.ofRows
private theorem box30336_2_gram0_left_eq : splitChild? row30336Orientation.signs box30336_2_gram0_run0 0 0 4 7 (-110324860391599) false = box30336_2_gram0_left := by decide +kernel

private def box30336_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_2_gram0_run0 0 0 4 7 (-110324860391599) true).map Grid.toRows)
private def box30336_2_gram0_right : Option (Grid 12) := box30336_2_gram0_rightRows.map Grid.ofRows
private theorem box30336_2_gram0_right_eq : splitChild? row30336Orientation.signs box30336_2_gram0_run0 0 0 4 7 (-110324860391599) true = box30336_2_gram0_right := by decide +kernel

private def box30336_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_2_gram0_left.bind (run row30336Orientation.signs 3 0x71b487a4b374))).map Grid.toRows)
private def box30336_2_gram1_run0 : Option (Grid 12) := box30336_2_gram1_run0Rows.map Grid.ofRows
private theorem box30336_2_gram1_run0_eq : (box30336_2_gram0_left.bind (run row30336Orientation.signs 3 0x71b487a4b374)) = box30336_2_gram1_run0 := by decide +kernel

private theorem box30336_2_gram1_run : box30336_2_gram0_left.bind (run row30336Orientation.signs 3 0x71b487a4b374) = box30336_2_gram1_run0 :=
  box30336_2_gram1_run0_eq

private def box30336_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_2_gram1_run0 0 0 7 8 (82005977891477) false).map Grid.toRows)
private def box30336_2_gram1_left : Option (Grid 12) := box30336_2_gram1_leftRows.map Grid.ofRows
private theorem box30336_2_gram1_left_eq : splitChild? row30336Orientation.signs box30336_2_gram1_run0 0 0 7 8 (82005977891477) false = box30336_2_gram1_left := by decide +kernel

private def box30336_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_2_gram1_run0 0 0 7 8 (82005977891477) true).map Grid.toRows)
private def box30336_2_gram1_right : Option (Grid 12) := box30336_2_gram1_rightRows.map Grid.ofRows
private theorem box30336_2_gram1_right_eq : splitChild? row30336Orientation.signs box30336_2_gram1_run0 0 0 7 8 (82005977891477) true = box30336_2_gram1_right := by decide +kernel

private def box30336_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_2_gram1_left.bind (run row30336Orientation.signs 3 0xa1b4ba83b387))).map Grid.toRows)
private def box30336_2_gram2_run0 : Option (Grid 12) := box30336_2_gram2_run0Rows.map Grid.ofRows
private theorem box30336_2_gram2_run0_eq : (box30336_2_gram1_left.bind (run row30336Orientation.signs 3 0xa1b4ba83b387)) = box30336_2_gram2_run0 := by decide +kernel

private theorem box30336_2_gram2_run : box30336_2_gram1_left.bind (run row30336Orientation.signs 3 0xa1b4ba83b387) = box30336_2_gram2_run0 :=
  box30336_2_gram2_run0_eq

private def box30336_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_2_gram2_run0 0 0 4 7 (-157610525625456) false).map Grid.toRows)
private def box30336_2_gram2_left : Option (Grid 12) := box30336_2_gram2_leftRows.map Grid.ofRows
private theorem box30336_2_gram2_left_eq : splitChild? row30336Orientation.signs box30336_2_gram2_run0 0 0 4 7 (-157610525625456) false = box30336_2_gram2_left := by decide +kernel

private def box30336_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_2_gram2_run0 0 0 4 7 (-157610525625456) true).map Grid.toRows)
private def box30336_2_gram2_right : Option (Grid 12) := box30336_2_gram2_rightRows.map Grid.ofRows
private theorem box30336_2_gram2_right_eq : splitChild? row30336Orientation.signs box30336_2_gram2_run0 0 0 4 7 (-157610525625456) true = box30336_2_gram2_right := by decide +kernel

private def box30336_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_2_gram2_left.bind (run row30336Orientation.signs 3 0x807487b3b374))).map Grid.toRows)
private def box30336_2_gram3_run0 : Option (Grid 12) := box30336_2_gram3_run0Rows.map Grid.ofRows
private theorem box30336_2_gram3_run0_eq : (box30336_2_gram2_left.bind (run row30336Orientation.signs 3 0x807487b3b374)) = box30336_2_gram3_run0 := by decide +kernel

private theorem box30336_2_gram3_run : box30336_2_gram2_left.bind (run row30336Orientation.signs 3 0x807487b3b374) = box30336_2_gram3_run0 :=
  box30336_2_gram3_run0_eq

def box30336_2_gram3 : Tree 12 := .close 3 0x807487b3b374
private theorem box30336_2_gram3_checked : box30336_2_gram3.checkToFrom row30336Orientation.signs (fun _ => false) box30336_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box30336_2_gram3_run (by decide +kernel)

private def box30336_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_2_gram2_right.bind (run row30336Orientation.signs 2 0xa1b771a4))).map Grid.toRows)
private def box30336_2_gram4_run0 : Option (Grid 12) := box30336_2_gram4_run0Rows.map Grid.ofRows
private theorem box30336_2_gram4_run0_eq : (box30336_2_gram2_right.bind (run row30336Orientation.signs 2 0xa1b771a4)) = box30336_2_gram4_run0 := by decide +kernel

private theorem box30336_2_gram4_run : box30336_2_gram2_right.bind (run row30336Orientation.signs 2 0xa1b771a4) = box30336_2_gram4_run0 :=
  box30336_2_gram4_run0_eq

private def box30336_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_2_gram4_run0 0 0 7 8 (48879753907681) false).map Grid.toRows)
private def box30336_2_gram4_left : Option (Grid 12) := box30336_2_gram4_leftRows.map Grid.ofRows
private theorem box30336_2_gram4_left_eq : splitChild? row30336Orientation.signs box30336_2_gram4_run0 0 0 7 8 (48879753907681) false = box30336_2_gram4_left := by decide +kernel

private def box30336_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_2_gram4_run0 0 0 7 8 (48879753907681) true).map Grid.toRows)
private def box30336_2_gram4_right : Option (Grid 12) := box30336_2_gram4_rightRows.map Grid.ofRows
private theorem box30336_2_gram4_right_eq : splitChild? row30336Orientation.signs box30336_2_gram4_run0 0 0 7 8 (48879753907681) true = box30336_2_gram4_right := by decide +kernel

private def box30336_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_2_gram4_left.bind (run row30336Orientation.signs 1 0xb873))).map Grid.toRows)
private def box30336_2_gram5_run0 : Option (Grid 12) := box30336_2_gram5_run0Rows.map Grid.ofRows
private theorem box30336_2_gram5_run0_eq : (box30336_2_gram4_left.bind (run row30336Orientation.signs 1 0xb873)) = box30336_2_gram5_run0 := by decide +kernel

private theorem box30336_2_gram5_run : box30336_2_gram4_left.bind (run row30336Orientation.signs 1 0xb873) = box30336_2_gram5_run0 :=
  box30336_2_gram5_run0_eq

def box30336_2_gram5 : Tree 12 := .close 1 0xb873
private theorem box30336_2_gram5_checked : box30336_2_gram5.checkToFrom row30336Orientation.signs (fun _ => false) box30336_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box30336_2_gram5_run (by decide +kernel)

private def box30336_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_2_gram4_right.bind (run row30336Orientation.signs 16 0x7691612082a3213032a6a6946184a9748174769481b731b7a6876487b38771a4))).map Grid.toRows)
private def box30336_2_gram6_run0 : Option (Grid 12) := box30336_2_gram6_run0Rows.map Grid.ofRows
private theorem box30336_2_gram6_run0_eq : (box30336_2_gram4_right.bind (run row30336Orientation.signs 16 0x7691612082a3213032a6a6946184a9748174769481b731b7a6876487b38771a4)) = box30336_2_gram6_run0 := by decide +kernel

private theorem box30336_2_gram6_run : box30336_2_gram4_right.bind (run row30336Orientation.signs 16 0x7691612082a3213032a6a6946184a9748174769481b731b7a6876487b38771a4) = box30336_2_gram6_run0 :=
  box30336_2_gram6_run0_eq

private def box30336_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_2_gram6_run0 0 0 4 7 (-133960315187403) false).map Grid.toRows)
private def box30336_2_gram6_left : Option (Grid 12) := box30336_2_gram6_leftRows.map Grid.ofRows
private theorem box30336_2_gram6_left_eq : splitChild? row30336Orientation.signs box30336_2_gram6_run0 0 0 4 7 (-133960315187403) false = box30336_2_gram6_left := by decide +kernel

private def box30336_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_2_gram6_run0 0 0 4 7 (-133960315187403) true).map Grid.toRows)
private def box30336_2_gram6_right : Option (Grid 12) := box30336_2_gram6_rightRows.map Grid.ofRows
private theorem box30336_2_gram6_right_eq : splitChild? row30336Orientation.signs box30336_2_gram6_run0 0 0 4 7 (-133960315187403) true = box30336_2_gram6_right := by decide +kernel

private def box30336_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_2_gram6_left.bind (run row30336Orientation.signs 9 0x5021213031b732a671b471a4a694a974b174))).map Grid.toRows)
private def box30336_2_gram7_run0 : Option (Grid 12) := box30336_2_gram7_run0Rows.map Grid.ofRows
private theorem box30336_2_gram7_run0_eq : (box30336_2_gram6_left.bind (run row30336Orientation.signs 9 0x5021213031b732a671b471a4a694a974b174)) = box30336_2_gram7_run0 := by decide +kernel

private theorem box30336_2_gram7_run : box30336_2_gram6_left.bind (run row30336Orientation.signs 9 0x5021213031b732a671b471a4a694a974b174) = box30336_2_gram7_run0 :=
  box30336_2_gram7_run0_eq

def box30336_2_gram7 : Tree 12 := .close 9 0x5021213031b732a671b471a4a694a974b174
private theorem box30336_2_gram7_checked : box30336_2_gram7.checkToFrom row30336Orientation.signs (fun _ => false) box30336_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box30336_2_gram7_run (by decide +kernel)

private def box30336_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_2_gram6_right.bind (run row30336Orientation.signs 13 0x729192717261213072a831b782a632a691a471a4a694a9746174))).map Grid.toRows)
private def box30336_2_gram8_run0 : Option (Grid 12) := box30336_2_gram8_run0Rows.map Grid.ofRows
private theorem box30336_2_gram8_run0_eq : (box30336_2_gram6_right.bind (run row30336Orientation.signs 13 0x729192717261213072a831b782a632a691a471a4a694a9746174)) = box30336_2_gram8_run0 := by decide +kernel

private theorem box30336_2_gram8_run : box30336_2_gram6_right.bind (run row30336Orientation.signs 13 0x729192717261213072a831b782a632a691a471a4a694a9746174) = box30336_2_gram8_run0 :=
  box30336_2_gram8_run0_eq

def box30336_2_gram8 : Tree 12 := .close 13 0x729192717261213072a831b782a632a691a471a4a694a9746174
private theorem box30336_2_gram8_checked : box30336_2_gram8.checkToFrom row30336Orientation.signs (fun _ => false) box30336_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box30336_2_gram8_run (by decide +kernel)

def box30336_2_gram6 : Tree 12 := .split 16 0x7691612082a3213032a6a6946184a9748174769481b731b7a6876487b38771a4 4 7 (-133960315187403) box30336_2_gram7 box30336_2_gram8
private theorem box30336_2_gram6_checked : box30336_2_gram6.checkToFrom row30336Orientation.signs (fun _ => false) box30336_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box30336_2_gram6_run box30336_2_gram6_left_eq box30336_2_gram6_right_eq box30336_2_gram7_checked box30336_2_gram8_checked

def box30336_2_gram4 : Tree 12 := .split 2 0xa1b771a4 7 8 (48879753907681) box30336_2_gram5 box30336_2_gram6
private theorem box30336_2_gram4_checked : box30336_2_gram4.checkToFrom row30336Orientation.signs (fun _ => false) box30336_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box30336_2_gram4_run box30336_2_gram4_left_eq box30336_2_gram4_right_eq box30336_2_gram5_checked box30336_2_gram6_checked

def box30336_2_gram2 : Tree 12 := .split 3 0xa1b4ba83b387 4 7 (-157610525625456) box30336_2_gram3 box30336_2_gram4
private theorem box30336_2_gram2_checked : box30336_2_gram2.checkToFrom row30336Orientation.signs (fun _ => false) box30336_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box30336_2_gram2_run box30336_2_gram2_left_eq box30336_2_gram2_right_eq box30336_2_gram3_checked box30336_2_gram4_checked

private def box30336_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_2_gram1_right.bind (run row30336Orientation.signs 2 0xa6876487))).map Grid.toRows)
private def box30336_2_gram9_run0 : Option (Grid 12) := box30336_2_gram9_run0Rows.map Grid.ofRows
private theorem box30336_2_gram9_run0_eq : (box30336_2_gram1_right.bind (run row30336Orientation.signs 2 0xa6876487)) = box30336_2_gram9_run0 := by decide +kernel

private theorem box30336_2_gram9_run : box30336_2_gram1_right.bind (run row30336Orientation.signs 2 0xa6876487) = box30336_2_gram9_run0 :=
  box30336_2_gram9_run0_eq

private def box30336_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_2_gram9_run0 0 0 4 7 (-146834602059458) false).map Grid.toRows)
private def box30336_2_gram9_left : Option (Grid 12) := box30336_2_gram9_leftRows.map Grid.ofRows
private theorem box30336_2_gram9_left_eq : splitChild? row30336Orientation.signs box30336_2_gram9_run0 0 0 4 7 (-146834602059458) false = box30336_2_gram9_left := by decide +kernel

private def box30336_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_2_gram9_run0 0 0 4 7 (-146834602059458) true).map Grid.toRows)
private def box30336_2_gram9_right : Option (Grid 12) := box30336_2_gram9_rightRows.map Grid.ofRows
private theorem box30336_2_gram9_right_eq : splitChild? row30336Orientation.signs box30336_2_gram9_run0 0 0 4 7 (-146834602059458) true = box30336_2_gram9_right := by decide +kernel

private def box30336_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_2_gram9_left.bind (run row30336Orientation.signs 1 0x8074))).map Grid.toRows)
private def box30336_2_gram10_run0 : Option (Grid 12) := box30336_2_gram10_run0Rows.map Grid.ofRows
private theorem box30336_2_gram10_run0_eq : (box30336_2_gram9_left.bind (run row30336Orientation.signs 1 0x8074)) = box30336_2_gram10_run0 := by decide +kernel

private theorem box30336_2_gram10_run : box30336_2_gram9_left.bind (run row30336Orientation.signs 1 0x8074) = box30336_2_gram10_run0 :=
  box30336_2_gram10_run0_eq

def box30336_2_gram10 : Tree 12 := .close 1 0x8074
private theorem box30336_2_gram10_checked : box30336_2_gram10.checkToFrom row30336Orientation.signs (fun _ => false) box30336_2_gram9_left = true :=
  Tree.checkToFrom_close_eq box30336_2_gram10_run (by decide +kernel)

private def box30336_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_2_gram9_right.bind (run row30336Orientation.signs 22 0x218481a242b142a1b2412130a1b731b74296b1a571a4ba9192a8a19782a632a671a4ba94a694a194a9749874))).map Grid.toRows)
private def box30336_2_gram11_run0 : Option (Grid 12) := box30336_2_gram11_run0Rows.map Grid.ofRows
private theorem box30336_2_gram11_run0_eq : (box30336_2_gram9_right.bind (run row30336Orientation.signs 22 0x218481a242b142a1b2412130a1b731b74296b1a571a4ba9192a8a19782a632a671a4ba94a694a194a9749874)) = box30336_2_gram11_run0 := by decide +kernel

private theorem box30336_2_gram11_run : box30336_2_gram9_right.bind (run row30336Orientation.signs 22 0x218481a242b142a1b2412130a1b731b74296b1a571a4ba9192a8a19782a632a671a4ba94a694a194a9749874) = box30336_2_gram11_run0 :=
  box30336_2_gram11_run0_eq

def box30336_2_gram11 : Tree 12 := .close 22 0x218481a242b142a1b2412130a1b731b74296b1a571a4ba9192a8a19782a632a671a4ba94a694a194a9749874
private theorem box30336_2_gram11_checked : box30336_2_gram11.checkToFrom row30336Orientation.signs (fun _ => false) box30336_2_gram9_right = true :=
  Tree.checkToFrom_close_eq box30336_2_gram11_run (by decide +kernel)

def box30336_2_gram9 : Tree 12 := .split 2 0xa6876487 4 7 (-146834602059458) box30336_2_gram10 box30336_2_gram11
private theorem box30336_2_gram9_checked : box30336_2_gram9.checkToFrom row30336Orientation.signs (fun _ => false) box30336_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box30336_2_gram9_run box30336_2_gram9_left_eq box30336_2_gram9_right_eq box30336_2_gram10_checked box30336_2_gram11_checked

def box30336_2_gram1 : Tree 12 := .split 3 0x71b487a4b374 7 8 (82005977891477) box30336_2_gram2 box30336_2_gram9
private theorem box30336_2_gram1_checked : box30336_2_gram1.checkToFrom row30336Orientation.signs (fun _ => false) box30336_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box30336_2_gram1_run box30336_2_gram1_left_eq box30336_2_gram1_right_eq box30336_2_gram2_checked box30336_2_gram9_checked

private theorem box30336_2_gram12_run : box30336_2_gram0_right.bind (run row30336Orientation.signs 0 0x0) = box30336_2_gram0_right :=
  run_from_zero row30336Orientation.signs 0 box30336_2_gram0_right

private def box30336_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_2_gram0_right 0 0 7 8 (110324860391599) false).map Grid.toRows)
private def box30336_2_gram12_left : Option (Grid 12) := box30336_2_gram12_leftRows.map Grid.ofRows
private theorem box30336_2_gram12_left_eq : splitChild? row30336Orientation.signs box30336_2_gram0_right 0 0 7 8 (110324860391599) false = box30336_2_gram12_left := by decide +kernel

private def box30336_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_2_gram0_right 0 0 7 8 (110324860391599) true).map Grid.toRows)
private def box30336_2_gram12_right : Option (Grid 12) := box30336_2_gram12_rightRows.map Grid.ofRows
private theorem box30336_2_gram12_right_eq : splitChild? row30336Orientation.signs box30336_2_gram0_right 0 0 7 8 (110324860391599) true = box30336_2_gram12_right := by decide +kernel

private theorem box30336_2_gram13_run : box30336_2_gram12_left.bind (run row30336Orientation.signs 0 0x0) = box30336_2_gram12_left :=
  run_from_zero row30336Orientation.signs 0 box30336_2_gram12_left

private def box30336_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_2_gram12_left 0 0 4 7 (-63039195157743) false).map Grid.toRows)
private def box30336_2_gram13_left : Option (Grid 12) := box30336_2_gram13_leftRows.map Grid.ofRows
private theorem box30336_2_gram13_left_eq : splitChild? row30336Orientation.signs box30336_2_gram12_left 0 0 4 7 (-63039195157743) false = box30336_2_gram13_left := by decide +kernel

private def box30336_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_2_gram12_left 0 0 4 7 (-63039195157743) true).map Grid.toRows)
private def box30336_2_gram13_right : Option (Grid 12) := box30336_2_gram13_rightRows.map Grid.ofRows
private theorem box30336_2_gram13_right_eq : splitChild? row30336Orientation.signs box30336_2_gram12_left 0 0 4 7 (-63039195157743) true = box30336_2_gram13_right := by decide +kernel

private def box30336_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_2_gram13_left.bind (run row30336Orientation.signs 4 0xa1b471b4ba94a974))).map Grid.toRows)
private def box30336_2_gram14_run0 : Option (Grid 12) := box30336_2_gram14_run0Rows.map Grid.ofRows
private theorem box30336_2_gram14_run0_eq : (box30336_2_gram13_left.bind (run row30336Orientation.signs 4 0xa1b471b4ba94a974)) = box30336_2_gram14_run0 := by decide +kernel

private theorem box30336_2_gram14_run : box30336_2_gram13_left.bind (run row30336Orientation.signs 4 0xa1b471b4ba94a974) = box30336_2_gram14_run0 :=
  box30336_2_gram14_run0_eq

private def box30336_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_2_gram14_run0 0 0 7 8 (63039195157742) false).map Grid.toRows)
private def box30336_2_gram14_left : Option (Grid 12) := box30336_2_gram14_leftRows.map Grid.ofRows
private theorem box30336_2_gram14_left_eq : splitChild? row30336Orientation.signs box30336_2_gram14_run0 0 0 7 8 (63039195157742) false = box30336_2_gram14_left := by decide +kernel

private def box30336_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_2_gram14_run0 0 0 7 8 (63039195157742) true).map Grid.toRows)
private def box30336_2_gram14_right : Option (Grid 12) := box30336_2_gram14_rightRows.map Grid.ofRows
private theorem box30336_2_gram14_right_eq : splitChild? row30336Orientation.signs box30336_2_gram14_run0 0 0 7 8 (63039195157742) true = box30336_2_gram14_right := by decide +kernel

private def box30336_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_2_gram14_left.bind (run row30336Orientation.signs 32 0x8174718381a231a22130312032a8829621b5b1a5a89492b1b251213031b932a8a3b7a1b781b7b9a798a7ba87b2878296b1a5a89487b392a372a832a8a3b7a1b798a7ba87b3879387829671a4a89487b392a3a3b7a1b798a7ba87b387938771a4a894987487b3b38787b398a7b387))).map Grid.toRows)
private def box30336_2_gram15_run0 : Option (Grid 12) := box30336_2_gram15_run0Rows.map Grid.ofRows
private theorem box30336_2_gram15_run0_eq : (box30336_2_gram14_left.bind (run row30336Orientation.signs 32 0x8174718381a231a22130312032a8829621b5b1a5a89492b1b251213031b932a8a3b7a1b781b7b9a798a7ba87b2878296b1a5a89487b392a372a832a8a3b7a1b798a7ba87b3879387829671a4a89487b392a3a3b7a1b798a7ba87b387938771a4a894987487b3b38787b398a7b387)) = box30336_2_gram15_run0 := by decide +kernel

private def box30336_2_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_2_gram15_run0.bind (run row30336Orientation.signs 23 0x8174718381a231a22130312032a8829621b5b1a5a89492b1b251213031b932a8a3b7a1b781b7b9a798a7ba87b287))).map Grid.toRows)
private def box30336_2_gram15_run32 : Option (Grid 12) := box30336_2_gram15_run32Rows.map Grid.ofRows
private theorem box30336_2_gram15_run32_eq : (box30336_2_gram15_run0.bind (run row30336Orientation.signs 23 0x8174718381a231a22130312032a8829621b5b1a5a89492b1b251213031b932a8a3b7a1b781b7b9a798a7ba87b287)) = box30336_2_gram15_run32 := by decide +kernel

private theorem box30336_2_gram15_run : box30336_2_gram14_left.bind (run row30336Orientation.signs 55 0x8174718381a231a22130312032a8829621b5b1a5a89492b1b251213031b932a8a3b7a1b781b7b9a798a7ba87b2878296b1a5a89487b392a372a832a8a3b7a1b798a7ba87b3879387829671a4a89487b392a3a3b7a1b798a7ba87b387938771a4a894987487b3b38787b398a7b387) = box30336_2_gram15_run32 :=
  run_from_eq row30336Orientation.signs 32 23 0x8174718381a231a22130312032a8829621b5b1a5a89492b1b251213031b932a8a3b7a1b781b7b9a798a7ba87b2878296b1a5a89487b392a372a832a8a3b7a1b798a7ba87b3879387829671a4a89487b392a3a3b7a1b798a7ba87b387938771a4a894987487b3b38787b398a7b387 box30336_2_gram15_run0_eq (box30336_2_gram15_run32_eq)

def box30336_2_gram15 : Tree 12 := .close 55 0x8174718381a231a22130312032a8829621b5b1a5a89492b1b251213031b932a8a3b7a1b781b7b9a798a7ba87b2878296b1a5a89487b392a372a832a8a3b7a1b798a7ba87b3879387829671a4a89487b392a3a3b7a1b798a7ba87b387938771a4a894987487b3b38787b398a7b387
private theorem box30336_2_gram15_checked : box30336_2_gram15.checkToFrom row30336Orientation.signs (fun _ => false) box30336_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box30336_2_gram15_run (by decide +kernel)

private def box30336_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_2_gram14_right.bind (run row30336Orientation.signs 1 0x6487))).map Grid.toRows)
private def box30336_2_gram16_run0 : Option (Grid 12) := box30336_2_gram16_run0Rows.map Grid.ofRows
private theorem box30336_2_gram16_run0_eq : (box30336_2_gram14_right.bind (run row30336Orientation.signs 1 0x6487)) = box30336_2_gram16_run0 := by decide +kernel

private theorem box30336_2_gram16_run : box30336_2_gram14_right.bind (run row30336Orientation.signs 1 0x6487) = box30336_2_gram16_run0 :=
  box30336_2_gram16_run0_eq

private def box30336_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_2_gram16_run0 0 0 7 8 (86682027774670) false).map Grid.toRows)
private def box30336_2_gram16_left : Option (Grid 12) := box30336_2_gram16_leftRows.map Grid.ofRows
private theorem box30336_2_gram16_left_eq : splitChild? row30336Orientation.signs box30336_2_gram16_run0 0 0 7 8 (86682027774670) false = box30336_2_gram16_left := by decide +kernel

private def box30336_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_2_gram16_run0 0 0 7 8 (86682027774670) true).map Grid.toRows)
private def box30336_2_gram16_right : Option (Grid 12) := box30336_2_gram16_rightRows.map Grid.ofRows
private theorem box30336_2_gram16_right_eq : splitChild? row30336Orientation.signs box30336_2_gram16_run0 0 0 7 8 (86682027774670) true = box30336_2_gram16_right := by decide +kernel

private def box30336_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_2_gram16_left.bind (run row30336Orientation.signs 4 0xa3b7ba87a687b387))).map Grid.toRows)
private def box30336_2_gram17_run0 : Option (Grid 12) := box30336_2_gram17_run0Rows.map Grid.ofRows
private theorem box30336_2_gram17_run0_eq : (box30336_2_gram16_left.bind (run row30336Orientation.signs 4 0xa3b7ba87a687b387)) = box30336_2_gram17_run0 := by decide +kernel

private theorem box30336_2_gram17_run : box30336_2_gram16_left.bind (run row30336Orientation.signs 4 0xa3b7ba87a687b387) = box30336_2_gram17_run0 :=
  box30336_2_gram17_run0_eq

private def box30336_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_2_gram17_run0 0 0 4 7 (-86682027774671) false).map Grid.toRows)
private def box30336_2_gram17_left : Option (Grid 12) := box30336_2_gram17_leftRows.map Grid.ofRows
private theorem box30336_2_gram17_left_eq : splitChild? row30336Orientation.signs box30336_2_gram17_run0 0 0 4 7 (-86682027774671) false = box30336_2_gram17_left := by decide +kernel

private def box30336_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_2_gram17_run0 0 0 4 7 (-86682027774671) true).map Grid.toRows)
private def box30336_2_gram17_right : Option (Grid 12) := box30336_2_gram17_rightRows.map Grid.ofRows
private theorem box30336_2_gram17_right_eq : splitChild? row30336Orientation.signs box30336_2_gram17_run0 0 0 4 7 (-86682027774671) true = box30336_2_gram17_right := by decide +kernel

private def box30336_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_2_gram17_left.bind (run row30336Orientation.signs 32 0x7231713021303120321032a882a670a6317621767263a6326032769132a06120618460a3708381a280a260a2a0515021213072a881b731b782a632a6b1a591a471a4a694a17482a3a197648732a671b471a4a694a974a874))).map Grid.toRows)
private def box30336_2_gram18_run0 : Option (Grid 12) := box30336_2_gram18_run0Rows.map Grid.ofRows
private theorem box30336_2_gram18_run0_eq : (box30336_2_gram17_left.bind (run row30336Orientation.signs 32 0x7231713021303120321032a882a670a6317621767263a6326032769132a06120618460a3708381a280a260a2a0515021213072a881b731b782a632a6b1a591a471a4a694a17482a3a197648732a671b471a4a694a974a874)) = box30336_2_gram18_run0 := by decide +kernel

private def box30336_2_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_2_gram18_run0.bind (run row30336Orientation.signs 12 0x7231713021303120321032a882a670a6317621767263a632))).map Grid.toRows)
private def box30336_2_gram18_run32 : Option (Grid 12) := box30336_2_gram18_run32Rows.map Grid.ofRows
private theorem box30336_2_gram18_run32_eq : (box30336_2_gram18_run0.bind (run row30336Orientation.signs 12 0x7231713021303120321032a882a670a6317621767263a632)) = box30336_2_gram18_run32 := by decide +kernel

private theorem box30336_2_gram18_run : box30336_2_gram17_left.bind (run row30336Orientation.signs 44 0x7231713021303120321032a882a670a6317621767263a6326032769132a06120618460a3708381a280a260a2a0515021213072a881b731b782a632a6b1a591a471a4a694a17482a3a197648732a671b471a4a694a974a874) = box30336_2_gram18_run32 :=
  run_from_eq row30336Orientation.signs 32 12 0x7231713021303120321032a882a670a6317621767263a6326032769132a06120618460a3708381a280a260a2a0515021213072a881b731b782a632a6b1a591a471a4a694a17482a3a197648732a671b471a4a694a974a874 box30336_2_gram18_run0_eq (box30336_2_gram18_run32_eq)

def box30336_2_gram18 : Tree 12 := .close 44 0x7231713021303120321032a882a670a6317621767263a6326032769132a06120618460a3708381a280a260a2a0515021213072a881b731b782a632a6b1a591a471a4a694a17482a3a197648732a671b471a4a694a974a874
private theorem box30336_2_gram18_checked : box30336_2_gram18.checkToFrom row30336Orientation.signs (fun _ => false) box30336_2_gram17_left = true :=
  Tree.checkToFrom_close_eq box30336_2_gram18_run (by decide +kernel)

private def box30336_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_2_gram17_right.bind (run row30336Orientation.signs 21 0xa19771a492a3326032a8a197829671a492a360329384438771b4a894987443b798a7a197b48771a4a974))).map Grid.toRows)
private def box30336_2_gram19_run0 : Option (Grid 12) := box30336_2_gram19_run0Rows.map Grid.ofRows
private theorem box30336_2_gram19_run0_eq : (box30336_2_gram17_right.bind (run row30336Orientation.signs 21 0xa19771a492a3326032a8a197829671a492a360329384438771b4a894987443b798a7a197b48771a4a974)) = box30336_2_gram19_run0 := by decide +kernel

private theorem box30336_2_gram19_run : box30336_2_gram17_right.bind (run row30336Orientation.signs 21 0xa19771a492a3326032a8a197829671a492a360329384438771b4a894987443b798a7a197b48771a4a974) = box30336_2_gram19_run0 :=
  box30336_2_gram19_run0_eq

private def box30336_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_2_gram19_run0 0 0 4 7 (-74860611466207) false).map Grid.toRows)
private def box30336_2_gram19_left : Option (Grid 12) := box30336_2_gram19_leftRows.map Grid.ofRows
private theorem box30336_2_gram19_left_eq : splitChild? row30336Orientation.signs box30336_2_gram19_run0 0 0 4 7 (-74860611466207) false = box30336_2_gram19_left := by decide +kernel

private def box30336_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_2_gram19_run0 0 0 4 7 (-74860611466207) true).map Grid.toRows)
private def box30336_2_gram19_right : Option (Grid 12) := box30336_2_gram19_rightRows.map Grid.ofRows
private theorem box30336_2_gram19_right_eq : splitChild? row30336Orientation.signs box30336_2_gram19_run0 0 0 4 7 (-74860611466207) true = box30336_2_gram19_right := by decide +kernel

private def box30336_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_2_gram19_left.bind (run row30336Orientation.signs 13 0x321032a821a88296a174817492a831b771b471a4a894a9749874))).map Grid.toRows)
private def box30336_2_gram20_run0 : Option (Grid 12) := box30336_2_gram20_run0Rows.map Grid.ofRows
private theorem box30336_2_gram20_run0_eq : (box30336_2_gram19_left.bind (run row30336Orientation.signs 13 0x321032a821a88296a174817492a831b771b471a4a894a9749874)) = box30336_2_gram20_run0 := by decide +kernel

private theorem box30336_2_gram20_run : box30336_2_gram19_left.bind (run row30336Orientation.signs 13 0x321032a821a88296a174817492a831b771b471a4a894a9749874) = box30336_2_gram20_run0 :=
  box30336_2_gram20_run0_eq

def box30336_2_gram20 : Tree 12 := .close 13 0x321032a821a88296a174817492a831b771b471a4a894a9749874
private theorem box30336_2_gram20_checked : box30336_2_gram20.checkToFrom row30336Orientation.signs (fun _ => false) box30336_2_gram19_left = true :=
  Tree.checkToFrom_close_eq box30336_2_gram20_run (by decide +kernel)

private def box30336_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_2_gram19_right.bind (run row30336Orientation.signs 25 0x21878296928671848174718381a2a132923121303120321031b972a832a821a8a3b7b9a78296b1a5a8949384ba7498748174))).map Grid.toRows)
private def box30336_2_gram21_run0 : Option (Grid 12) := box30336_2_gram21_run0Rows.map Grid.ofRows
private theorem box30336_2_gram21_run0_eq : (box30336_2_gram19_right.bind (run row30336Orientation.signs 25 0x21878296928671848174718381a2a132923121303120321031b972a832a821a8a3b7b9a78296b1a5a8949384ba7498748174)) = box30336_2_gram21_run0 := by decide +kernel

private theorem box30336_2_gram21_run : box30336_2_gram19_right.bind (run row30336Orientation.signs 25 0x21878296928671848174718381a2a132923121303120321031b972a832a821a8a3b7b9a78296b1a5a8949384ba7498748174) = box30336_2_gram21_run0 :=
  box30336_2_gram21_run0_eq

def box30336_2_gram21 : Tree 12 := .close 25 0x21878296928671848174718381a2a132923121303120321031b972a832a821a8a3b7b9a78296b1a5a8949384ba7498748174
private theorem box30336_2_gram21_checked : box30336_2_gram21.checkToFrom row30336Orientation.signs (fun _ => false) box30336_2_gram19_right = true :=
  Tree.checkToFrom_close_eq box30336_2_gram21_run (by decide +kernel)

def box30336_2_gram19 : Tree 12 := .split 21 0xa19771a492a3326032a8a197829671a492a360329384438771b4a894987443b798a7a197b48771a4a974 4 7 (-74860611466207) box30336_2_gram20 box30336_2_gram21
private theorem box30336_2_gram19_checked : box30336_2_gram19.checkToFrom row30336Orientation.signs (fun _ => false) box30336_2_gram17_right = true :=
  Tree.checkToFrom_split_eq box30336_2_gram19_run box30336_2_gram19_left_eq box30336_2_gram19_right_eq box30336_2_gram20_checked box30336_2_gram21_checked

def box30336_2_gram17 : Tree 12 := .split 4 0xa3b7ba87a687b387 4 7 (-86682027774671) box30336_2_gram18 box30336_2_gram19
private theorem box30336_2_gram17_checked : box30336_2_gram17.checkToFrom row30336Orientation.signs (fun _ => false) box30336_2_gram16_left = true :=
  Tree.checkToFrom_split_eq box30336_2_gram17_run box30336_2_gram17_left_eq box30336_2_gram17_right_eq box30336_2_gram18_checked box30336_2_gram19_checked

private def box30336_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_2_gram16_right.bind (run row30336Orientation.signs 7 0xa69482a3a3b7ba87a6876487b387))).map Grid.toRows)
private def box30336_2_gram22_run0 : Option (Grid 12) := box30336_2_gram22_run0Rows.map Grid.ofRows
private theorem box30336_2_gram22_run0_eq : (box30336_2_gram16_right.bind (run row30336Orientation.signs 7 0xa69482a3a3b7ba87a6876487b387)) = box30336_2_gram22_run0 := by decide +kernel

private theorem box30336_2_gram22_run : box30336_2_gram16_right.bind (run row30336Orientation.signs 7 0xa69482a3a3b7ba87a6876487b387) = box30336_2_gram22_run0 :=
  box30336_2_gram22_run0_eq

private def box30336_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_2_gram22_run0 0 0 4 7 (-86682027774671) false).map Grid.toRows)
private def box30336_2_gram22_left : Option (Grid 12) := box30336_2_gram22_leftRows.map Grid.ofRows
private theorem box30336_2_gram22_left_eq : splitChild? row30336Orientation.signs box30336_2_gram22_run0 0 0 4 7 (-86682027774671) false = box30336_2_gram22_left := by decide +kernel

private def box30336_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_2_gram22_run0 0 0 4 7 (-86682027774671) true).map Grid.toRows)
private def box30336_2_gram22_right : Option (Grid 12) := box30336_2_gram22_rightRows.map Grid.ofRows
private theorem box30336_2_gram22_right_eq : splitChild? row30336Orientation.signs box30336_2_gram22_run0 0 0 4 7 (-86682027774671) true = box30336_2_gram22_right := by decide +kernel

private def box30336_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_2_gram22_left.bind (run row30336Orientation.signs 15 0x632032a6a69460a3a0515021213031b7a197648732a671b471a4a694a974))).map Grid.toRows)
private def box30336_2_gram23_run0 : Option (Grid 12) := box30336_2_gram23_run0Rows.map Grid.ofRows
private theorem box30336_2_gram23_run0_eq : (box30336_2_gram22_left.bind (run row30336Orientation.signs 15 0x632032a6a69460a3a0515021213031b7a197648732a671b471a4a694a974)) = box30336_2_gram23_run0 := by decide +kernel

private theorem box30336_2_gram23_run : box30336_2_gram22_left.bind (run row30336Orientation.signs 15 0x632032a6a69460a3a0515021213031b7a197648732a671b471a4a694a974) = box30336_2_gram23_run0 :=
  box30336_2_gram23_run0_eq

def box30336_2_gram23 : Tree 12 := .close 15 0x632032a6a69460a3a0515021213031b7a197648732a671b471a4a694a974
private theorem box30336_2_gram23_checked : box30336_2_gram23.checkToFrom row30336Orientation.signs (fun _ => false) box30336_2_gram22_left = true :=
  Tree.checkToFrom_close_eq box30336_2_gram23_run (by decide +kernel)

private def box30336_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_2_gram22_right.bind (run row30336Orientation.signs 6 0x71a4a19771a4a19771a4a974))).map Grid.toRows)
private def box30336_2_gram24_run0 : Option (Grid 12) := box30336_2_gram24_run0Rows.map Grid.ofRows
private theorem box30336_2_gram24_run0_eq : (box30336_2_gram22_right.bind (run row30336Orientation.signs 6 0x71a4a19771a4a19771a4a974)) = box30336_2_gram24_run0 := by decide +kernel

private theorem box30336_2_gram24_run : box30336_2_gram22_right.bind (run row30336Orientation.signs 6 0x71a4a19771a4a19771a4a974) = box30336_2_gram24_run0 :=
  box30336_2_gram24_run0_eq

private def box30336_2_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_2_gram24_run0 0 0 7 8 (98503444083134) false).map Grid.toRows)
private def box30336_2_gram24_left : Option (Grid 12) := box30336_2_gram24_leftRows.map Grid.ofRows
private theorem box30336_2_gram24_left_eq : splitChild? row30336Orientation.signs box30336_2_gram24_run0 0 0 7 8 (98503444083134) false = box30336_2_gram24_left := by decide +kernel

private def box30336_2_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_2_gram24_run0 0 0 7 8 (98503444083134) true).map Grid.toRows)
private def box30336_2_gram24_right : Option (Grid 12) := box30336_2_gram24_rightRows.map Grid.ofRows
private theorem box30336_2_gram24_right_eq : splitChild? row30336Orientation.signs box30336_2_gram24_run0 0 0 7 8 (98503444083134) true = box30336_2_gram24_right := by decide +kernel

private def box30336_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_2_gram24_left.bind (run row30336Orientation.signs 21 0x632032a860a88296987480a39271a0515021213092a872a832a8a3b7a1b731b798a7ba87b38782a6a874))).map Grid.toRows)
private def box30336_2_gram25_run0 : Option (Grid 12) := box30336_2_gram25_run0Rows.map Grid.ofRows
private theorem box30336_2_gram25_run0_eq : (box30336_2_gram24_left.bind (run row30336Orientation.signs 21 0x632032a860a88296987480a39271a0515021213092a872a832a8a3b7a1b731b798a7ba87b38782a6a874)) = box30336_2_gram25_run0 := by decide +kernel

private theorem box30336_2_gram25_run : box30336_2_gram24_left.bind (run row30336Orientation.signs 21 0x632032a860a88296987480a39271a0515021213092a872a832a8a3b7a1b731b798a7ba87b38782a6a874) = box30336_2_gram25_run0 :=
  box30336_2_gram25_run0_eq

def box30336_2_gram25 : Tree 12 := .close 21 0x632032a860a88296987480a39271a0515021213092a872a832a8a3b7a1b731b798a7ba87b38782a6a874
private theorem box30336_2_gram25_checked : box30336_2_gram25.checkToFrom row30336Orientation.signs (fun _ => false) box30336_2_gram24_left = true :=
  Tree.checkToFrom_close_eq box30336_2_gram25_run (by decide +kernel)

private def box30336_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_2_gram24_right.bind (run row30336Orientation.signs 25 0x632032a882a6a2b560a3b251a0515021213063b832a831b7a19782a6b1a571b4b694a694a3b7b9a7ba87a687b4876487b387))).map Grid.toRows)
private def box30336_2_gram26_run0 : Option (Grid 12) := box30336_2_gram26_run0Rows.map Grid.ofRows
private theorem box30336_2_gram26_run0_eq : (box30336_2_gram24_right.bind (run row30336Orientation.signs 25 0x632032a882a6a2b560a3b251a0515021213063b832a831b7a19782a6b1a571b4b694a694a3b7b9a7ba87a687b4876487b387)) = box30336_2_gram26_run0 := by decide +kernel

private theorem box30336_2_gram26_run : box30336_2_gram24_right.bind (run row30336Orientation.signs 25 0x632032a882a6a2b560a3b251a0515021213063b832a831b7a19782a6b1a571b4b694a694a3b7b9a7ba87a687b4876487b387) = box30336_2_gram26_run0 :=
  box30336_2_gram26_run0_eq

def box30336_2_gram26 : Tree 12 := .close 25 0x632032a882a6a2b560a3b251a0515021213063b832a831b7a19782a6b1a571b4b694a694a3b7b9a7ba87a687b4876487b387
private theorem box30336_2_gram26_checked : box30336_2_gram26.checkToFrom row30336Orientation.signs (fun _ => false) box30336_2_gram24_right = true :=
  Tree.checkToFrom_close_eq box30336_2_gram26_run (by decide +kernel)

def box30336_2_gram24 : Tree 12 := .split 6 0x71a4a19771a4a19771a4a974 7 8 (98503444083134) box30336_2_gram25 box30336_2_gram26
private theorem box30336_2_gram24_checked : box30336_2_gram24.checkToFrom row30336Orientation.signs (fun _ => false) box30336_2_gram22_right = true :=
  Tree.checkToFrom_split_eq box30336_2_gram24_run box30336_2_gram24_left_eq box30336_2_gram24_right_eq box30336_2_gram25_checked box30336_2_gram26_checked

def box30336_2_gram22 : Tree 12 := .split 7 0xa69482a3a3b7ba87a6876487b387 4 7 (-86682027774671) box30336_2_gram23 box30336_2_gram24
private theorem box30336_2_gram22_checked : box30336_2_gram22.checkToFrom row30336Orientation.signs (fun _ => false) box30336_2_gram16_right = true :=
  Tree.checkToFrom_split_eq box30336_2_gram22_run box30336_2_gram22_left_eq box30336_2_gram22_right_eq box30336_2_gram23_checked box30336_2_gram24_checked

def box30336_2_gram16 : Tree 12 := .split 1 0x6487 7 8 (86682027774670) box30336_2_gram17 box30336_2_gram22
private theorem box30336_2_gram16_checked : box30336_2_gram16.checkToFrom row30336Orientation.signs (fun _ => false) box30336_2_gram14_right = true :=
  Tree.checkToFrom_split_eq box30336_2_gram16_run box30336_2_gram16_left_eq box30336_2_gram16_right_eq box30336_2_gram17_checked box30336_2_gram22_checked

def box30336_2_gram14 : Tree 12 := .split 4 0xa1b471b4ba94a974 7 8 (63039195157742) box30336_2_gram15 box30336_2_gram16
private theorem box30336_2_gram14_checked : box30336_2_gram14.checkToFrom row30336Orientation.signs (fun _ => false) box30336_2_gram13_left = true :=
  Tree.checkToFrom_split_eq box30336_2_gram14_run box30336_2_gram14_left_eq box30336_2_gram14_right_eq box30336_2_gram15_checked box30336_2_gram16_checked

private def box30336_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_2_gram13_right.bind (run row30336Orientation.signs 12 0x74a9a97474a9a19771b4a97474a9a97474a9ba947194a974))).map Grid.toRows)
private def box30336_2_gram27_run0 : Option (Grid 12) := box30336_2_gram27_run0Rows.map Grid.ofRows
private theorem box30336_2_gram27_run0_eq : (box30336_2_gram13_right.bind (run row30336Orientation.signs 12 0x74a9a97474a9a19771b4a97474a9a97474a9ba947194a974)) = box30336_2_gram27_run0 := by decide +kernel

private theorem box30336_2_gram27_run : box30336_2_gram13_right.bind (run row30336Orientation.signs 12 0x74a9a97474a9a19771b4a97474a9a97474a9ba947194a974) = box30336_2_gram27_run0 :=
  box30336_2_gram27_run0_eq

private def box30336_2_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_2_gram27_run0 0 0 7 8 (63039195157742) false).map Grid.toRows)
private def box30336_2_gram27_left : Option (Grid 12) := box30336_2_gram27_leftRows.map Grid.ofRows
private theorem box30336_2_gram27_left_eq : splitChild? row30336Orientation.signs box30336_2_gram27_run0 0 0 7 8 (63039195157742) false = box30336_2_gram27_left := by decide +kernel

private def box30336_2_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_2_gram27_run0 0 0 7 8 (63039195157742) true).map Grid.toRows)
private def box30336_2_gram27_right : Option (Grid 12) := box30336_2_gram27_rightRows.map Grid.ofRows
private theorem box30336_2_gram27_right_eq : splitChild? row30336Orientation.signs box30336_2_gram27_run0 0 0 7 8 (63039195157742) true = box30336_2_gram27_right := by decide +kernel

private def box30336_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_2_gram27_left.bind (run row30336Orientation.signs 16 0x321031b993a832a821a8a3b7ba878296a8749874817487b392a393a898a7b387))).map Grid.toRows)
private def box30336_2_gram28_run0 : Option (Grid 12) := box30336_2_gram28_run0Rows.map Grid.ofRows
private theorem box30336_2_gram28_run0_eq : (box30336_2_gram27_left.bind (run row30336Orientation.signs 16 0x321031b993a832a821a8a3b7ba878296a8749874817487b392a393a898a7b387)) = box30336_2_gram28_run0 := by decide +kernel

private theorem box30336_2_gram28_run : box30336_2_gram27_left.bind (run row30336Orientation.signs 16 0x321031b993a832a821a8a3b7ba878296a8749874817487b392a393a898a7b387) = box30336_2_gram28_run0 :=
  box30336_2_gram28_run0_eq

def box30336_2_gram28 : Tree 12 := .close 16 0x321031b993a832a821a8a3b7ba878296a8749874817487b392a393a898a7b387
private theorem box30336_2_gram28_checked : box30336_2_gram28.checkToFrom row30336Orientation.signs (fun _ => false) box30336_2_gram27_left = true :=
  Tree.checkToFrom_close_eq box30336_2_gram28_run (by decide +kernel)

private def box30336_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_2_gram27_right.bind (run row30336Orientation.signs 32 0x21988296928691a49874a174817482a3718381a2923121303120321074a993a832a821a8a3b731b78296b1a571b4a894ba74a9749874a174817492a374a993a871b4a894a974987474a9a3b798a7b387ba74a974a874))).map Grid.toRows)
private def box30336_2_gram29_run0 : Option (Grid 12) := box30336_2_gram29_run0Rows.map Grid.ofRows
private theorem box30336_2_gram29_run0_eq : (box30336_2_gram27_right.bind (run row30336Orientation.signs 32 0x21988296928691a49874a174817482a3718381a2923121303120321074a993a832a821a8a3b731b78296b1a571b4a894ba74a9749874a174817492a374a993a871b4a894a974987474a9a3b798a7b387ba74a974a874)) = box30336_2_gram29_run0 := by decide +kernel

private def box30336_2_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_2_gram29_run0.bind (run row30336Orientation.signs 11 0x21988296928691a49874a174817482a3718381a29231))).map Grid.toRows)
private def box30336_2_gram29_run32 : Option (Grid 12) := box30336_2_gram29_run32Rows.map Grid.ofRows
private theorem box30336_2_gram29_run32_eq : (box30336_2_gram29_run0.bind (run row30336Orientation.signs 11 0x21988296928691a49874a174817482a3718381a29231)) = box30336_2_gram29_run32 := by decide +kernel

private theorem box30336_2_gram29_run : box30336_2_gram27_right.bind (run row30336Orientation.signs 43 0x21988296928691a49874a174817482a3718381a2923121303120321074a993a832a821a8a3b731b78296b1a571b4a894ba74a9749874a174817492a374a993a871b4a894a974987474a9a3b798a7b387ba74a974a874) = box30336_2_gram29_run32 :=
  run_from_eq row30336Orientation.signs 32 11 0x21988296928691a49874a174817482a3718381a2923121303120321074a993a832a821a8a3b731b78296b1a571b4a894ba74a9749874a174817492a374a993a871b4a894a974987474a9a3b798a7b387ba74a974a874 box30336_2_gram29_run0_eq (box30336_2_gram29_run32_eq)

def box30336_2_gram29 : Tree 12 := .close 43 0x21988296928691a49874a174817482a3718381a2923121303120321074a993a832a821a8a3b731b78296b1a571b4a894ba74a9749874a174817492a374a993a871b4a894a974987474a9a3b798a7b387ba74a974a874
private theorem box30336_2_gram29_checked : box30336_2_gram29.checkToFrom row30336Orientation.signs (fun _ => false) box30336_2_gram27_right = true :=
  Tree.checkToFrom_close_eq box30336_2_gram29_run (by decide +kernel)

def box30336_2_gram27 : Tree 12 := .split 12 0x74a9a97474a9a19771b4a97474a9a97474a9ba947194a974 7 8 (63039195157742) box30336_2_gram28 box30336_2_gram29
private theorem box30336_2_gram27_checked : box30336_2_gram27.checkToFrom row30336Orientation.signs (fun _ => false) box30336_2_gram13_right = true :=
  Tree.checkToFrom_split_eq box30336_2_gram27_run box30336_2_gram27_left_eq box30336_2_gram27_right_eq box30336_2_gram28_checked box30336_2_gram29_checked

def box30336_2_gram13 : Tree 12 := .split 0 0x0 4 7 (-63039195157743) box30336_2_gram14 box30336_2_gram27
private theorem box30336_2_gram13_checked : box30336_2_gram13.checkToFrom row30336Orientation.signs (fun _ => false) box30336_2_gram12_left = true :=
  Tree.checkToFrom_split_eq box30336_2_gram13_run box30336_2_gram13_left_eq box30336_2_gram13_right_eq box30336_2_gram14_checked box30336_2_gram27_checked

private def box30336_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_2_gram12_right.bind (run row30336Orientation.signs 2 0x75a872a8))).map Grid.toRows)
private def box30336_2_gram30_run0 : Option (Grid 12) := box30336_2_gram30_run0Rows.map Grid.ofRows
private theorem box30336_2_gram30_run0_eq : (box30336_2_gram12_right.bind (run row30336Orientation.signs 2 0x75a872a8)) = box30336_2_gram30_run0 := by decide +kernel

private theorem box30336_2_gram30_run : box30336_2_gram12_right.bind (run row30336Orientation.signs 2 0x75a872a8) = box30336_2_gram30_run0 :=
  box30336_2_gram30_run0_eq

private def box30336_2_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_2_gram30_run0 0 0 4 7 (-63039195157743) false).map Grid.toRows)
private def box30336_2_gram30_left : Option (Grid 12) := box30336_2_gram30_leftRows.map Grid.ofRows
private theorem box30336_2_gram30_left_eq : splitChild? row30336Orientation.signs box30336_2_gram30_run0 0 0 4 7 (-63039195157743) false = box30336_2_gram30_left := by decide +kernel

private def box30336_2_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_2_gram30_run0 0 0 4 7 (-63039195157743) true).map Grid.toRows)
private def box30336_2_gram30_right : Option (Grid 12) := box30336_2_gram30_rightRows.map Grid.ofRows
private theorem box30336_2_gram30_right_eq : splitChild? row30336Orientation.signs box30336_2_gram30_run0 0 0 4 7 (-63039195157743) true = box30336_2_gram30_right := by decide +kernel

private def box30336_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_2_gram30_left.bind (run row30336Orientation.signs 8 0xa19771a4a6946487a1b471b4ba94a974))).map Grid.toRows)
private def box30336_2_gram31_run0 : Option (Grid 12) := box30336_2_gram31_run0Rows.map Grid.ofRows
private theorem box30336_2_gram31_run0_eq : (box30336_2_gram30_left.bind (run row30336Orientation.signs 8 0xa19771a4a6946487a1b471b4ba94a974)) = box30336_2_gram31_run0 := by decide +kernel

private theorem box30336_2_gram31_run : box30336_2_gram30_left.bind (run row30336Orientation.signs 8 0xa19771a4a6946487a1b471b4ba94a974) = box30336_2_gram31_run0 :=
  box30336_2_gram31_run0_eq

private def box30336_2_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_2_gram31_run0 0 0 7 8 (141017471124645) false).map Grid.toRows)
private def box30336_2_gram31_left : Option (Grid 12) := box30336_2_gram31_leftRows.map Grid.ofRows
private theorem box30336_2_gram31_left_eq : splitChild? row30336Orientation.signs box30336_2_gram31_run0 0 0 7 8 (141017471124645) false = box30336_2_gram31_left := by decide +kernel

private def box30336_2_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_2_gram31_run0 0 0 7 8 (141017471124645) true).map Grid.toRows)
private def box30336_2_gram31_right : Option (Grid 12) := box30336_2_gram31_rightRows.map Grid.ofRows
private theorem box30336_2_gram31_right_eq : splitChild? row30336Orientation.signs box30336_2_gram31_run0 0 0 7 8 (141017471124645) true = box30336_2_gram31_right := by decide +kernel

private def box30336_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_2_gram31_left.bind (run row30336Orientation.signs 4 0x82a653b7a687b387))).map Grid.toRows)
private def box30336_2_gram32_run0 : Option (Grid 12) := box30336_2_gram32_run0Rows.map Grid.ofRows
private theorem box30336_2_gram32_run0_eq : (box30336_2_gram31_left.bind (run row30336Orientation.signs 4 0x82a653b7a687b387)) = box30336_2_gram32_run0 := by decide +kernel

private theorem box30336_2_gram32_run : box30336_2_gram31_left.bind (run row30336Orientation.signs 4 0x82a653b7a687b387) = box30336_2_gram32_run0 :=
  box30336_2_gram32_run0_eq

private def box30336_2_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_2_gram32_run0 0 0 4 7 (-86682027774671) false).map Grid.toRows)
private def box30336_2_gram32_left : Option (Grid 12) := box30336_2_gram32_leftRows.map Grid.ofRows
private theorem box30336_2_gram32_left_eq : splitChild? row30336Orientation.signs box30336_2_gram32_run0 0 0 4 7 (-86682027774671) false = box30336_2_gram32_left := by decide +kernel

private def box30336_2_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_2_gram32_run0 0 0 4 7 (-86682027774671) true).map Grid.toRows)
private def box30336_2_gram32_right : Option (Grid 12) := box30336_2_gram32_rightRows.map Grid.ofRows
private theorem box30336_2_gram32_right_eq : splitChild? row30336Orientation.signs box30336_2_gram32_run0 0 0 4 7 (-86682027774671) true = box30336_2_gram32_right := by decide +kernel

private def box30336_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_2_gram32_left.bind (run row30336Orientation.signs 21 0x10767694618460a3708381a280a260a2a0515021213031b7a197648782a632a671b491a471a4a694a974))).map Grid.toRows)
private def box30336_2_gram33_run0 : Option (Grid 12) := box30336_2_gram33_run0Rows.map Grid.ofRows
private theorem box30336_2_gram33_run0_eq : (box30336_2_gram32_left.bind (run row30336Orientation.signs 21 0x10767694618460a3708381a280a260a2a0515021213031b7a197648782a632a671b491a471a4a694a974)) = box30336_2_gram33_run0 := by decide +kernel

private theorem box30336_2_gram33_run : box30336_2_gram32_left.bind (run row30336Orientation.signs 21 0x10767694618460a3708381a280a260a2a0515021213031b7a197648782a632a671b491a471a4a694a974) = box30336_2_gram33_run0 :=
  box30336_2_gram33_run0_eq

def box30336_2_gram33 : Tree 12 := .close 21 0x10767694618460a3708381a280a260a2a0515021213031b7a197648782a632a671b491a471a4a694a974
private theorem box30336_2_gram33_checked : box30336_2_gram33.checkToFrom row30336Orientation.signs (fun _ => false) box30336_2_gram32_left = true :=
  Tree.checkToFrom_close_eq box30336_2_gram33_run (by decide +kernel)

private def box30336_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_2_gram32_right.bind (run row30336Orientation.signs 30 0x761070a6708380a260a276916130a0636052a051618465a381a250212130532032a8a3b731b771a4ba745021213032a8a3b731b7a19771a4ba94a974))).map Grid.toRows)
private def box30336_2_gram34_run0 : Option (Grid 12) := box30336_2_gram34_run0Rows.map Grid.ofRows
private theorem box30336_2_gram34_run0_eq : (box30336_2_gram32_right.bind (run row30336Orientation.signs 30 0x761070a6708380a260a276916130a0636052a051618465a381a250212130532032a8a3b731b771a4ba745021213032a8a3b731b7a19771a4ba94a974)) = box30336_2_gram34_run0 := by decide +kernel

private theorem box30336_2_gram34_run : box30336_2_gram32_right.bind (run row30336Orientation.signs 30 0x761070a6708380a260a276916130a0636052a051618465a381a250212130532032a8a3b731b771a4ba745021213032a8a3b731b7a19771a4ba94a974) = box30336_2_gram34_run0 :=
  box30336_2_gram34_run0_eq

def box30336_2_gram34 : Tree 12 := .close 30 0x761070a6708380a260a276916130a0636052a051618465a381a250212130532032a8a3b731b771a4ba745021213032a8a3b731b7a19771a4ba94a974
private theorem box30336_2_gram34_checked : box30336_2_gram34.checkToFrom row30336Orientation.signs (fun _ => false) box30336_2_gram32_right = true :=
  Tree.checkToFrom_close_eq box30336_2_gram34_run (by decide +kernel)

def box30336_2_gram32 : Tree 12 := .split 4 0x82a653b7a687b387 4 7 (-86682027774671) box30336_2_gram33 box30336_2_gram34
private theorem box30336_2_gram32_checked : box30336_2_gram32.checkToFrom row30336Orientation.signs (fun _ => false) box30336_2_gram31_left = true :=
  Tree.checkToFrom_split_eq box30336_2_gram32_run box30336_2_gram32_left_eq box30336_2_gram32_right_eq box30336_2_gram33_checked box30336_2_gram34_checked

private def box30336_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_2_gram31_right.bind (run row30336Orientation.signs 1 0x6487))).map Grid.toRows)
private def box30336_2_gram35_run0 : Option (Grid 12) := box30336_2_gram35_run0Rows.map Grid.ofRows
private theorem box30336_2_gram35_run0_eq : (box30336_2_gram31_right.bind (run row30336Orientation.signs 1 0x6487)) = box30336_2_gram35_run0 := by decide +kernel

private theorem box30336_2_gram35_run : box30336_2_gram31_right.bind (run row30336Orientation.signs 1 0x6487) = box30336_2_gram35_run0 :=
  box30336_2_gram35_run0_eq

def box30336_2_gram35 : Tree 12 := .close 1 0x6487
private theorem box30336_2_gram35_checked : box30336_2_gram35.checkToFrom row30336Orientation.signs (fun _ => false) box30336_2_gram31_right = true :=
  Tree.checkToFrom_close_eq box30336_2_gram35_run (by decide +kernel)

def box30336_2_gram31 : Tree 12 := .split 8 0xa19771a4a6946487a1b471b4ba94a974 7 8 (141017471124645) box30336_2_gram32 box30336_2_gram35
private theorem box30336_2_gram31_checked : box30336_2_gram31.checkToFrom row30336Orientation.signs (fun _ => false) box30336_2_gram30_left = true :=
  Tree.checkToFrom_split_eq box30336_2_gram31_run box30336_2_gram31_left_eq box30336_2_gram31_right_eq box30336_2_gram32_checked box30336_2_gram35_checked

private def box30336_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_2_gram30_right.bind (run row30336Orientation.signs 23 0x429675ba74a992a8649882a6a694ba74a974987474a9a197648771b4a97474a9a97474a9a97474a9ba947194a974))).map Grid.toRows)
private def box30336_2_gram36_run0 : Option (Grid 12) := box30336_2_gram36_run0Rows.map Grid.ofRows
private theorem box30336_2_gram36_run0_eq : (box30336_2_gram30_right.bind (run row30336Orientation.signs 23 0x429675ba74a992a8649882a6a694ba74a974987474a9a197648771b4a97474a9a97474a9a97474a9ba947194a974)) = box30336_2_gram36_run0 := by decide +kernel

private theorem box30336_2_gram36_run : box30336_2_gram30_right.bind (run row30336Orientation.signs 23 0x429675ba74a992a8649882a6a694ba74a974987474a9a197648771b4a97474a9a97474a9a97474a9ba947194a974) = box30336_2_gram36_run0 :=
  box30336_2_gram36_run0_eq

private def box30336_2_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_2_gram36_run0 0 0 7 8 (141497658363194) false).map Grid.toRows)
private def box30336_2_gram36_left : Option (Grid 12) := box30336_2_gram36_leftRows.map Grid.ofRows
private theorem box30336_2_gram36_left_eq : splitChild? row30336Orientation.signs box30336_2_gram36_run0 0 0 7 8 (141497658363194) false = box30336_2_gram36_left := by decide +kernel

private def box30336_2_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_2_gram36_run0 0 0 7 8 (141497658363194) true).map Grid.toRows)
private def box30336_2_gram36_right : Option (Grid 12) := box30336_2_gram36_rightRows.map Grid.ofRows
private theorem box30336_2_gram36_right_eq : splitChild? row30336Orientation.signs box30336_2_gram36_run0 0 0 7 8 (141497658363194) true = box30336_2_gram36_right := by decide +kernel

private def box30336_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_2_gram36_left.bind (run row30336Orientation.signs 28 0x219691a461846174718381a2a14242b14271b25142512130312032a8a3b731b754a7b38782a6b1a571b421a4a69476946184ba74a1745471))).map Grid.toRows)
private def box30336_2_gram37_run0 : Option (Grid 12) := box30336_2_gram37_run0Rows.map Grid.ofRows
private theorem box30336_2_gram37_run0_eq : (box30336_2_gram36_left.bind (run row30336Orientation.signs 28 0x219691a461846174718381a2a14242b14271b25142512130312032a8a3b731b754a7b38782a6b1a571b421a4a69476946184ba74a1745471)) = box30336_2_gram37_run0 := by decide +kernel

private theorem box30336_2_gram37_run : box30336_2_gram36_left.bind (run row30336Orientation.signs 28 0x219691a461846174718381a2a14242b14271b25142512130312032a8a3b731b754a7b38782a6b1a571b421a4a69476946184ba74a1745471) = box30336_2_gram37_run0 :=
  box30336_2_gram37_run0_eq

def box30336_2_gram37 : Tree 12 := .close 28 0x219691a461846174718381a2a14242b14271b25142512130312032a8a3b731b754a7b38782a6b1a571b421a4a69476946184ba74a1745471
private theorem box30336_2_gram37_checked : box30336_2_gram37.checkToFrom row30336Orientation.signs (fun _ => false) box30336_2_gram36_left = true :=
  Tree.checkToFrom_close_eq box30336_2_gram37_run (by decide +kernel)

private def box30336_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_2_gram36_right.bind (run row30336Orientation.signs 1 0x7684))).map Grid.toRows)
private def box30336_2_gram38_run0 : Option (Grid 12) := box30336_2_gram38_run0Rows.map Grid.ofRows
private theorem box30336_2_gram38_run0_eq : (box30336_2_gram36_right.bind (run row30336Orientation.signs 1 0x7684)) = box30336_2_gram38_run0 := by decide +kernel

private theorem box30336_2_gram38_run : box30336_2_gram36_right.bind (run row30336Orientation.signs 1 0x7684) = box30336_2_gram38_run0 :=
  box30336_2_gram38_run0_eq

def box30336_2_gram38 : Tree 12 := .close 1 0x7684
private theorem box30336_2_gram38_checked : box30336_2_gram38.checkToFrom row30336Orientation.signs (fun _ => false) box30336_2_gram36_right = true :=
  Tree.checkToFrom_close_eq box30336_2_gram38_run (by decide +kernel)

def box30336_2_gram36 : Tree 12 := .split 23 0x429675ba74a992a8649882a6a694ba74a974987474a9a197648771b4a97474a9a97474a9a97474a9ba947194a974 7 8 (141497658363194) box30336_2_gram37 box30336_2_gram38
private theorem box30336_2_gram36_checked : box30336_2_gram36.checkToFrom row30336Orientation.signs (fun _ => false) box30336_2_gram30_right = true :=
  Tree.checkToFrom_split_eq box30336_2_gram36_run box30336_2_gram36_left_eq box30336_2_gram36_right_eq box30336_2_gram37_checked box30336_2_gram38_checked

def box30336_2_gram30 : Tree 12 := .split 2 0x75a872a8 4 7 (-63039195157743) box30336_2_gram31 box30336_2_gram36
private theorem box30336_2_gram30_checked : box30336_2_gram30.checkToFrom row30336Orientation.signs (fun _ => false) box30336_2_gram12_right = true :=
  Tree.checkToFrom_split_eq box30336_2_gram30_run box30336_2_gram30_left_eq box30336_2_gram30_right_eq box30336_2_gram31_checked box30336_2_gram36_checked

def box30336_2_gram12 : Tree 12 := .split 0 0x0 7 8 (110324860391599) box30336_2_gram13 box30336_2_gram30
private theorem box30336_2_gram12_checked : box30336_2_gram12.checkToFrom row30336Orientation.signs (fun _ => false) box30336_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box30336_2_gram12_run box30336_2_gram12_left_eq box30336_2_gram12_right_eq box30336_2_gram13_checked box30336_2_gram30_checked

def box30336_2_gram0 : Tree 12 := .split 4 0x3260603282a37263 4 7 (-110324860391599) box30336_2_gram1 box30336_2_gram12
private theorem box30336_2_gram0_checked : box30336_2_gram0.checkToFrom row30336Orientation.signs (fun _ => false) box30336_2_start = true :=
  Tree.checkToFrom_split_eq box30336_2_gram0_run box30336_2_gram0_left_eq box30336_2_gram0_right_eq box30336_2_gram1_checked box30336_2_gram12_checked

def box30336_2 : CoherenceTree 12 := .box box30336_2_gram0

theorem box30336_2_checked : box30336_2.withAngles row30336Pattern row30336Orientation.signs row30336Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30336Pattern) (s := row30336Orientation.signs) (cuts := row30336Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box30336_2_gram0)
    box30336_2_start_eq box30336_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
