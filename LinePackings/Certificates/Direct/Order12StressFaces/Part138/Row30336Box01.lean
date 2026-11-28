module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30336 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30336_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30336Pattern row30336Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box30336_1_start : Option (Grid 12) := box30336_1_startRows.map Grid.ofRows
private theorem box30336_1_start_eq : (some (angleStart row30336Pattern row30336Cuts (204157319045446, 204526754952379))) = box30336_1_start := by decide +kernel

private def box30336_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_1_start.bind (run row30336Orientation.signs 5 0x32606032326082a37263))).map Grid.toRows)
private def box30336_1_gram0_run0 : Option (Grid 12) := box30336_1_gram0_run0Rows.map Grid.ofRows
private theorem box30336_1_gram0_run0_eq : (box30336_1_start.bind (run row30336Orientation.signs 5 0x32606032326082a37263)) = box30336_1_gram0_run0 := by decide +kernel

private theorem box30336_1_gram0_run : box30336_1_start.bind (run row30336Orientation.signs 5 0x32606032326082a37263) = box30336_1_gram0_run0 :=
  box30336_1_gram0_run0_eq

private def box30336_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_1_gram0_run0 0 0 4 7 (-109603744591010) false).map Grid.toRows)
private def box30336_1_gram0_left : Option (Grid 12) := box30336_1_gram0_leftRows.map Grid.ofRows
private theorem box30336_1_gram0_left_eq : splitChild? row30336Orientation.signs box30336_1_gram0_run0 0 0 4 7 (-109603744591010) false = box30336_1_gram0_left := by decide +kernel

private def box30336_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_1_gram0_run0 0 0 4 7 (-109603744591010) true).map Grid.toRows)
private def box30336_1_gram0_right : Option (Grid 12) := box30336_1_gram0_rightRows.map Grid.ofRows
private theorem box30336_1_gram0_right_eq : splitChild? row30336Orientation.signs box30336_1_gram0_run0 0 0 4 7 (-109603744591010) true = box30336_1_gram0_right := by decide +kernel

private def box30336_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_1_gram0_left.bind (run row30336Orientation.signs 3 0x71b487a4b374))).map Grid.toRows)
private def box30336_1_gram1_run0 : Option (Grid 12) := box30336_1_gram1_run0Rows.map Grid.ofRows
private theorem box30336_1_gram1_run0_eq : (box30336_1_gram0_left.bind (run row30336Orientation.signs 3 0x71b487a4b374)) = box30336_1_gram1_run0 := by decide +kernel

private theorem box30336_1_gram1_run : box30336_1_gram0_left.bind (run row30336Orientation.signs 3 0x71b487a4b374) = box30336_1_gram1_run0 :=
  box30336_1_gram1_run0_eq

private def box30336_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_1_gram1_run0 0 0 7 8 (82113814793138) false).map Grid.toRows)
private def box30336_1_gram1_left : Option (Grid 12) := box30336_1_gram1_leftRows.map Grid.ofRows
private theorem box30336_1_gram1_left_eq : splitChild? row30336Orientation.signs box30336_1_gram1_run0 0 0 7 8 (82113814793138) false = box30336_1_gram1_left := by decide +kernel

private def box30336_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_1_gram1_run0 0 0 7 8 (82113814793138) true).map Grid.toRows)
private def box30336_1_gram1_right : Option (Grid 12) := box30336_1_gram1_rightRows.map Grid.ofRows
private theorem box30336_1_gram1_right_eq : splitChild? row30336Orientation.signs box30336_1_gram1_run0 0 0 7 8 (82113814793138) true = box30336_1_gram1_right := by decide +kernel

private def box30336_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_1_gram1_left.bind (run row30336Orientation.signs 7 0xa1b771a4a1b771a4a1b4ba83b387))).map Grid.toRows)
private def box30336_1_gram2_run0 : Option (Grid 12) := box30336_1_gram2_run0Rows.map Grid.ofRows
private theorem box30336_1_gram2_run0_eq : (box30336_1_gram1_left.bind (run row30336Orientation.signs 7 0xa1b771a4a1b771a4a1b4ba83b387)) = box30336_1_gram2_run0 := by decide +kernel

private theorem box30336_1_gram2_run : box30336_1_gram1_left.bind (run row30336Orientation.signs 7 0xa1b771a4a1b771a4a1b4ba83b387) = box30336_1_gram2_run0 :=
  box30336_1_gram2_run0_eq

private def box30336_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_1_gram2_run0 0 0 7 8 (48397274511389) false).map Grid.toRows)
private def box30336_1_gram2_left : Option (Grid 12) := box30336_1_gram2_leftRows.map Grid.ofRows
private theorem box30336_1_gram2_left_eq : splitChild? row30336Orientation.signs box30336_1_gram2_run0 0 0 7 8 (48397274511389) false = box30336_1_gram2_left := by decide +kernel

private def box30336_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_1_gram2_run0 0 0 7 8 (48397274511389) true).map Grid.toRows)
private def box30336_1_gram2_right : Option (Grid 12) := box30336_1_gram2_rightRows.map Grid.ofRows
private theorem box30336_1_gram2_right_eq : splitChild? row30336Orientation.signs box30336_1_gram2_run0 0 0 7 8 (48397274511389) true = box30336_1_gram2_right := by decide +kernel

private def box30336_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_1_gram2_left.bind (run row30336Orientation.signs 1 0xb873))).map Grid.toRows)
private def box30336_1_gram3_run0 : Option (Grid 12) := box30336_1_gram3_run0Rows.map Grid.ofRows
private theorem box30336_1_gram3_run0_eq : (box30336_1_gram2_left.bind (run row30336Orientation.signs 1 0xb873)) = box30336_1_gram3_run0 := by decide +kernel

private theorem box30336_1_gram3_run : box30336_1_gram2_left.bind (run row30336Orientation.signs 1 0xb873) = box30336_1_gram3_run0 :=
  box30336_1_gram3_run0_eq

def box30336_1_gram3 : Tree 12 := .close 1 0xb873
private theorem box30336_1_gram3_checked : box30336_1_gram3.checkToFrom row30336Orientation.signs (fun _ => false) box30336_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box30336_1_gram3_run (by decide +kernel)

private def box30336_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_1_gram2_right.bind (run row30336Orientation.signs 22 0x32a671a4a694a97474b171a474b171a474b171a474b171a474b171a474b171a474b1a6876487b38771a474b1))).map Grid.toRows)
private def box30336_1_gram4_run0 : Option (Grid 12) := box30336_1_gram4_run0Rows.map Grid.ofRows
private theorem box30336_1_gram4_run0_eq : (box30336_1_gram2_right.bind (run row30336Orientation.signs 22 0x32a671a4a694a97474b171a474b171a474b171a474b171a474b171a474b171a474b1a6876487b38771a474b1)) = box30336_1_gram4_run0 := by decide +kernel

private theorem box30336_1_gram4_run : box30336_1_gram2_right.bind (run row30336Orientation.signs 22 0x32a671a4a694a97474b171a474b171a474b171a474b171a474b171a474b171a474b1a6876487b38771a474b1) = box30336_1_gram4_run0 :=
  box30336_1_gram4_run0_eq

private def box30336_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_1_gram4_run0 0 0 4 7 (-135173988327222) false).map Grid.toRows)
private def box30336_1_gram4_left : Option (Grid 12) := box30336_1_gram4_leftRows.map Grid.ofRows
private theorem box30336_1_gram4_left_eq : splitChild? row30336Orientation.signs box30336_1_gram4_run0 0 0 4 7 (-135173988327222) false = box30336_1_gram4_left := by decide +kernel

private def box30336_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_1_gram4_run0 0 0 4 7 (-135173988327222) true).map Grid.toRows)
private def box30336_1_gram4_right : Option (Grid 12) := box30336_1_gram4_rightRows.map Grid.ofRows
private theorem box30336_1_gram4_right_eq : splitChild? row30336Orientation.signs box30336_1_gram4_run0 0 0 4 7 (-135173988327222) true = box30336_1_gram4_right := by decide +kernel

private def box30336_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_1_gram4_left.bind (run row30336Orientation.signs 11 0x5021213031b732a671b471a4a694a974b17474b1b471))).map Grid.toRows)
private def box30336_1_gram5_run0 : Option (Grid 12) := box30336_1_gram5_run0Rows.map Grid.ofRows
private theorem box30336_1_gram5_run0_eq : (box30336_1_gram4_left.bind (run row30336Orientation.signs 11 0x5021213031b732a671b471a4a694a974b17474b1b471)) = box30336_1_gram5_run0 := by decide +kernel

private theorem box30336_1_gram5_run : box30336_1_gram4_left.bind (run row30336Orientation.signs 11 0x5021213031b732a671b471a4a694a974b17474b1b471) = box30336_1_gram5_run0 :=
  box30336_1_gram5_run0_eq

def box30336_1_gram5 : Tree 12 := .close 11 0x5021213031b732a671b471a4a694a974b17474b1b471
private theorem box30336_1_gram5_checked : box30336_1_gram5.checkToFrom row30336Orientation.signs (fun _ => false) box30336_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box30336_1_gram5_run (by decide +kernel)

private def box30336_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_1_gram4_right.bind (run row30336Orientation.signs 29 0x716471826472617242b17691b291729142917281b471b27192716130213072a881b731b782a632a691a471a4a6946184a974a174817482a36032))).map Grid.toRows)
private def box30336_1_gram6_run0 : Option (Grid 12) := box30336_1_gram6_run0Rows.map Grid.ofRows
private theorem box30336_1_gram6_run0_eq : (box30336_1_gram4_right.bind (run row30336Orientation.signs 29 0x716471826472617242b17691b291729142917281b471b27192716130213072a881b731b782a632a691a471a4a6946184a974a174817482a36032)) = box30336_1_gram6_run0 := by decide +kernel

private theorem box30336_1_gram6_run : box30336_1_gram4_right.bind (run row30336Orientation.signs 29 0x716471826472617242b17691b291729142917281b471b27192716130213072a881b731b782a632a691a471a4a6946184a974a174817482a36032) = box30336_1_gram6_run0 :=
  box30336_1_gram6_run0_eq

def box30336_1_gram6 : Tree 12 := .close 29 0x716471826472617242b17691b291729142917281b471b27192716130213072a881b731b782a632a691a471a4a6946184a974a174817482a36032
private theorem box30336_1_gram6_checked : box30336_1_gram6.checkToFrom row30336Orientation.signs (fun _ => false) box30336_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box30336_1_gram6_run (by decide +kernel)

def box30336_1_gram4 : Tree 12 := .split 22 0x32a671a4a694a97474b171a474b171a474b171a474b171a474b171a474b171a474b1a6876487b38771a474b1 4 7 (-135173988327222) box30336_1_gram5 box30336_1_gram6
private theorem box30336_1_gram4_checked : box30336_1_gram4.checkToFrom row30336Orientation.signs (fun _ => false) box30336_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box30336_1_gram4_run box30336_1_gram4_left_eq box30336_1_gram4_right_eq box30336_1_gram5_checked box30336_1_gram6_checked

def box30336_1_gram2 : Tree 12 := .split 7 0xa1b771a4a1b771a4a1b4ba83b387 7 8 (48397274511389) box30336_1_gram3 box30336_1_gram4
private theorem box30336_1_gram2_checked : box30336_1_gram2.checkToFrom row30336Orientation.signs (fun _ => false) box30336_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box30336_1_gram2_run box30336_1_gram2_left_eq box30336_1_gram2_right_eq box30336_1_gram3_checked box30336_1_gram4_checked

private def box30336_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_1_gram1_right.bind (run row30336Orientation.signs 3 0x72a8a6876487))).map Grid.toRows)
private def box30336_1_gram7_run0 : Option (Grid 12) := box30336_1_gram7_run0Rows.map Grid.ofRows
private theorem box30336_1_gram7_run0_eq : (box30336_1_gram1_right.bind (run row30336Orientation.signs 3 0x72a8a6876487)) = box30336_1_gram7_run0 := by decide +kernel

private theorem box30336_1_gram7_run : box30336_1_gram1_right.bind (run row30336Orientation.signs 3 0x72a8a6876487) = box30336_1_gram7_run0 :=
  box30336_1_gram7_run0_eq

private def box30336_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_1_gram7_run0 0 0 4 7 (-146486031589158) false).map Grid.toRows)
private def box30336_1_gram7_left : Option (Grid 12) := box30336_1_gram7_leftRows.map Grid.ofRows
private theorem box30336_1_gram7_left_eq : splitChild? row30336Orientation.signs box30336_1_gram7_run0 0 0 4 7 (-146486031589158) false = box30336_1_gram7_left := by decide +kernel

private def box30336_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_1_gram7_run0 0 0 4 7 (-146486031589158) true).map Grid.toRows)
private def box30336_1_gram7_right : Option (Grid 12) := box30336_1_gram7_rightRows.map Grid.ofRows
private theorem box30336_1_gram7_right_eq : splitChild? row30336Orientation.signs box30336_1_gram7_run0 0 0 4 7 (-146486031589158) true = box30336_1_gram7_right := by decide +kernel

private def box30336_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_1_gram7_left.bind (run row30336Orientation.signs 1 0x8074))).map Grid.toRows)
private def box30336_1_gram8_run0 : Option (Grid 12) := box30336_1_gram8_run0Rows.map Grid.ofRows
private theorem box30336_1_gram8_run0_eq : (box30336_1_gram7_left.bind (run row30336Orientation.signs 1 0x8074)) = box30336_1_gram8_run0 := by decide +kernel

private theorem box30336_1_gram8_run : box30336_1_gram7_left.bind (run row30336Orientation.signs 1 0x8074) = box30336_1_gram8_run0 :=
  box30336_1_gram8_run0_eq

def box30336_1_gram8 : Tree 12 := .close 1 0x8074
private theorem box30336_1_gram8_checked : box30336_1_gram8.checkToFrom row30336Orientation.signs (fun _ => false) box30336_1_gram7_left = true :=
  Tree.checkToFrom_close_eq box30336_1_gram8_run (by decide +kernel)

private def box30336_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_1_gram7_right.bind (run row30336Orientation.signs 26 0x7162769172916130213031b77296b1a571a4618481a26032ba912130312092a831b7a19782a632a671a4ba94a694a194a9749874))).map Grid.toRows)
private def box30336_1_gram9_run0 : Option (Grid 12) := box30336_1_gram9_run0Rows.map Grid.ofRows
private theorem box30336_1_gram9_run0_eq : (box30336_1_gram7_right.bind (run row30336Orientation.signs 26 0x7162769172916130213031b77296b1a571a4618481a26032ba912130312092a831b7a19782a632a671a4ba94a694a194a9749874)) = box30336_1_gram9_run0 := by decide +kernel

private theorem box30336_1_gram9_run : box30336_1_gram7_right.bind (run row30336Orientation.signs 26 0x7162769172916130213031b77296b1a571a4618481a26032ba912130312092a831b7a19782a632a671a4ba94a694a194a9749874) = box30336_1_gram9_run0 :=
  box30336_1_gram9_run0_eq

def box30336_1_gram9 : Tree 12 := .close 26 0x7162769172916130213031b77296b1a571a4618481a26032ba912130312092a831b7a19782a632a671a4ba94a694a194a9749874
private theorem box30336_1_gram9_checked : box30336_1_gram9.checkToFrom row30336Orientation.signs (fun _ => false) box30336_1_gram7_right = true :=
  Tree.checkToFrom_close_eq box30336_1_gram9_run (by decide +kernel)

def box30336_1_gram7 : Tree 12 := .split 3 0x72a8a6876487 4 7 (-146486031589158) box30336_1_gram8 box30336_1_gram9
private theorem box30336_1_gram7_checked : box30336_1_gram7.checkToFrom row30336Orientation.signs (fun _ => false) box30336_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box30336_1_gram7_run box30336_1_gram7_left_eq box30336_1_gram7_right_eq box30336_1_gram8_checked box30336_1_gram9_checked

def box30336_1_gram1 : Tree 12 := .split 3 0x71b487a4b374 7 8 (82113814793138) box30336_1_gram2 box30336_1_gram7
private theorem box30336_1_gram1_checked : box30336_1_gram1.checkToFrom row30336Orientation.signs (fun _ => false) box30336_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box30336_1_gram1_run box30336_1_gram1_left_eq box30336_1_gram1_right_eq box30336_1_gram2_checked box30336_1_gram7_checked

private theorem box30336_1_gram10_run : box30336_1_gram0_right.bind (run row30336Orientation.signs 0 0x0) = box30336_1_gram0_right :=
  run_from_zero row30336Orientation.signs 0 box30336_1_gram0_right

private def box30336_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_1_gram0_right 0 0 7 8 (109603744591009) false).map Grid.toRows)
private def box30336_1_gram10_left : Option (Grid 12) := box30336_1_gram10_leftRows.map Grid.ofRows
private theorem box30336_1_gram10_left_eq : splitChild? row30336Orientation.signs box30336_1_gram0_right 0 0 7 8 (109603744591009) false = box30336_1_gram10_left := by decide +kernel

private def box30336_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_1_gram0_right 0 0 7 8 (109603744591009) true).map Grid.toRows)
private def box30336_1_gram10_right : Option (Grid 12) := box30336_1_gram10_rightRows.map Grid.ofRows
private theorem box30336_1_gram10_right_eq : splitChild? row30336Orientation.signs box30336_1_gram0_right 0 0 7 8 (109603744591009) true = box30336_1_gram10_right := by decide +kernel

private def box30336_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_1_gram10_left.bind (run row30336Orientation.signs 1 0xb387))).map Grid.toRows)
private def box30336_1_gram11_run0 : Option (Grid 12) := box30336_1_gram11_run0Rows.map Grid.ofRows
private theorem box30336_1_gram11_run0_eq : (box30336_1_gram10_left.bind (run row30336Orientation.signs 1 0xb387)) = box30336_1_gram11_run0 := by decide +kernel

private theorem box30336_1_gram11_run : box30336_1_gram10_left.bind (run row30336Orientation.signs 1 0xb387) = box30336_1_gram11_run0 :=
  box30336_1_gram11_run0_eq

private def box30336_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_1_gram11_run0 0 0 4 7 (-62142239410325) false).map Grid.toRows)
private def box30336_1_gram11_left : Option (Grid 12) := box30336_1_gram11_leftRows.map Grid.ofRows
private theorem box30336_1_gram11_left_eq : splitChild? row30336Orientation.signs box30336_1_gram11_run0 0 0 4 7 (-62142239410325) false = box30336_1_gram11_left := by decide +kernel

private def box30336_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_1_gram11_run0 0 0 4 7 (-62142239410325) true).map Grid.toRows)
private def box30336_1_gram11_right : Option (Grid 12) := box30336_1_gram11_rightRows.map Grid.ofRows
private theorem box30336_1_gram11_right_eq : splitChild? row30336Orientation.signs box30336_1_gram11_run0 0 0 4 7 (-62142239410325) true = box30336_1_gram11_right := by decide +kernel

private def box30336_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_1_gram11_left.bind (run row30336Orientation.signs 5 0x71a4a1b471b4ba94a974))).map Grid.toRows)
private def box30336_1_gram12_run0 : Option (Grid 12) := box30336_1_gram12_run0Rows.map Grid.ofRows
private theorem box30336_1_gram12_run0_eq : (box30336_1_gram11_left.bind (run row30336Orientation.signs 5 0x71a4a1b471b4ba94a974)) = box30336_1_gram12_run0 := by decide +kernel

private theorem box30336_1_gram12_run : box30336_1_gram11_left.bind (run row30336Orientation.signs 5 0x71a4a1b471b4ba94a974) = box30336_1_gram12_run0 :=
  box30336_1_gram12_run0_eq

private def box30336_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_1_gram12_run0 0 0 7 8 (62142239410324) false).map Grid.toRows)
private def box30336_1_gram12_left : Option (Grid 12) := box30336_1_gram12_leftRows.map Grid.ofRows
private theorem box30336_1_gram12_left_eq : splitChild? row30336Orientation.signs box30336_1_gram12_run0 0 0 7 8 (62142239410324) false = box30336_1_gram12_left := by decide +kernel

private def box30336_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_1_gram12_run0 0 0 7 8 (62142239410324) true).map Grid.toRows)
private def box30336_1_gram12_right : Option (Grid 12) := box30336_1_gram12_rightRows.map Grid.ofRows
private theorem box30336_1_gram12_right_eq : splitChild? row30336Orientation.signs box30336_1_gram12_run0 0 0 7 8 (62142239410324) true = box30336_1_gram12_right := by decide +kernel

private def box30336_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_1_gram12_left.bind (run row30336Orientation.signs 32 0x32919231932132602130312031b932a8829621b5b1a5a894603292b1213031b932a8a3b7a1b7b9a798a7ba87b3879387b2878296b1a5a89487b392a372a832a8a3b7a1b798a7ba87b3879387829671a4a894987487b392a3a3b7a1b7ba87b3879387987487b398a7b387))).map Grid.toRows)
private def box30336_1_gram13_run0 : Option (Grid 12) := box30336_1_gram13_run0Rows.map Grid.ofRows
private theorem box30336_1_gram13_run0_eq : (box30336_1_gram12_left.bind (run row30336Orientation.signs 32 0x32919231932132602130312031b932a8829621b5b1a5a894603292b1213031b932a8a3b7a1b7b9a798a7ba87b3879387b2878296b1a5a89487b392a372a832a8a3b7a1b798a7ba87b3879387829671a4a894987487b392a3a3b7a1b7ba87b3879387987487b398a7b387)) = box30336_1_gram13_run0 := by decide +kernel

private def box30336_1_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_1_gram13_run0.bind (run row30336Orientation.signs 21 0x32919231932132602130312031b932a8829621b5b1a5a894603292b1213031b932a8a3b7a1b7b9a798a7))).map Grid.toRows)
private def box30336_1_gram13_run32 : Option (Grid 12) := box30336_1_gram13_run32Rows.map Grid.ofRows
private theorem box30336_1_gram13_run32_eq : (box30336_1_gram13_run0.bind (run row30336Orientation.signs 21 0x32919231932132602130312031b932a8829621b5b1a5a894603292b1213031b932a8a3b7a1b7b9a798a7)) = box30336_1_gram13_run32 := by decide +kernel

private theorem box30336_1_gram13_run : box30336_1_gram12_left.bind (run row30336Orientation.signs 53 0x32919231932132602130312031b932a8829621b5b1a5a894603292b1213031b932a8a3b7a1b7b9a798a7ba87b3879387b2878296b1a5a89487b392a372a832a8a3b7a1b798a7ba87b3879387829671a4a894987487b392a3a3b7a1b7ba87b3879387987487b398a7b387) = box30336_1_gram13_run32 :=
  run_from_eq row30336Orientation.signs 32 21 0x32919231932132602130312031b932a8829621b5b1a5a894603292b1213031b932a8a3b7a1b7b9a798a7ba87b3879387b2878296b1a5a89487b392a372a832a8a3b7a1b798a7ba87b3879387829671a4a894987487b392a3a3b7a1b7ba87b3879387987487b398a7b387 box30336_1_gram13_run0_eq (box30336_1_gram13_run32_eq)

def box30336_1_gram13 : Tree 12 := .close 53 0x32919231932132602130312031b932a8829621b5b1a5a894603292b1213031b932a8a3b7a1b7b9a798a7ba87b3879387b2878296b1a5a89487b392a372a832a8a3b7a1b798a7ba87b3879387829671a4a894987487b392a3a3b7a1b7ba87b3879387987487b398a7b387
private theorem box30336_1_gram13_checked : box30336_1_gram13.checkToFrom row30336Orientation.signs (fun _ => false) box30336_1_gram12_left = true :=
  Tree.checkToFrom_close_eq box30336_1_gram13_run (by decide +kernel)

private def box30336_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_1_gram12_right.bind (run row30336Orientation.signs 2 0xa6876487))).map Grid.toRows)
private def box30336_1_gram14_run0 : Option (Grid 12) := box30336_1_gram14_run0Rows.map Grid.ofRows
private theorem box30336_1_gram14_run0_eq : (box30336_1_gram12_right.bind (run row30336Orientation.signs 2 0xa6876487)) = box30336_1_gram14_run0 := by decide +kernel

private theorem box30336_1_gram14_run : box30336_1_gram12_right.bind (run row30336Orientation.signs 2 0xa6876487) = box30336_1_gram14_run0 :=
  box30336_1_gram14_run0_eq

private def box30336_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_1_gram14_run0 0 0 4 7 (-85872992000668) false).map Grid.toRows)
private def box30336_1_gram14_left : Option (Grid 12) := box30336_1_gram14_leftRows.map Grid.ofRows
private theorem box30336_1_gram14_left_eq : splitChild? row30336Orientation.signs box30336_1_gram14_run0 0 0 4 7 (-85872992000668) false = box30336_1_gram14_left := by decide +kernel

private def box30336_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_1_gram14_run0 0 0 4 7 (-85872992000668) true).map Grid.toRows)
private def box30336_1_gram14_right : Option (Grid 12) := box30336_1_gram14_rightRows.map Grid.ofRows
private theorem box30336_1_gram14_right_eq : splitChild? row30336Orientation.signs box30336_1_gram14_run0 0 0 4 7 (-85872992000668) true = box30336_1_gram14_right := by decide +kernel

private def box30336_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_1_gram14_left.bind (run row30336Orientation.signs 25 0x632032a860a882a680a680a3a06363a2a062a632603232a060a3a0515021213031b732a671a4a694a174a197648771b4a974))).map Grid.toRows)
private def box30336_1_gram15_run0 : Option (Grid 12) := box30336_1_gram15_run0Rows.map Grid.ofRows
private theorem box30336_1_gram15_run0_eq : (box30336_1_gram14_left.bind (run row30336Orientation.signs 25 0x632032a860a882a680a680a3a06363a2a062a632603232a060a3a0515021213031b732a671a4a694a174a197648771b4a974)) = box30336_1_gram15_run0 := by decide +kernel

private theorem box30336_1_gram15_run : box30336_1_gram14_left.bind (run row30336Orientation.signs 25 0x632032a860a882a680a680a3a06363a2a062a632603232a060a3a0515021213031b732a671a4a694a174a197648771b4a974) = box30336_1_gram15_run0 :=
  box30336_1_gram15_run0_eq

def box30336_1_gram15 : Tree 12 := .close 25 0x632032a860a882a680a680a3a06363a2a062a632603232a060a3a0515021213031b732a671a4a694a174a197648771b4a974
private theorem box30336_1_gram15_checked : box30336_1_gram15.checkToFrom row30336Orientation.signs (fun _ => false) box30336_1_gram14_left = true :=
  Tree.checkToFrom_close_eq box30336_1_gram15_run (by decide +kernel)

private def box30336_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_1_gram14_right.bind (run row30336Orientation.signs 5 0xa19771a4a19771a4a974))).map Grid.toRows)
private def box30336_1_gram16_run0 : Option (Grid 12) := box30336_1_gram16_run0Rows.map Grid.ofRows
private theorem box30336_1_gram16_run0_eq : (box30336_1_gram14_right.bind (run row30336Orientation.signs 5 0xa19771a4a19771a4a974)) = box30336_1_gram16_run0 := by decide +kernel

private theorem box30336_1_gram16_run : box30336_1_gram14_right.bind (run row30336Orientation.signs 5 0xa19771a4a19771a4a974) = box30336_1_gram16_run0 :=
  box30336_1_gram16_run0_eq

private def box30336_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_1_gram16_run0 0 0 7 8 (85872992000666) false).map Grid.toRows)
private def box30336_1_gram16_left : Option (Grid 12) := box30336_1_gram16_leftRows.map Grid.ofRows
private theorem box30336_1_gram16_left_eq : splitChild? row30336Orientation.signs box30336_1_gram16_run0 0 0 7 8 (85872992000666) false = box30336_1_gram16_left := by decide +kernel

private def box30336_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_1_gram16_run0 0 0 7 8 (85872992000666) true).map Grid.toRows)
private def box30336_1_gram16_right : Option (Grid 12) := box30336_1_gram16_rightRows.map Grid.ofRows
private theorem box30336_1_gram16_right_eq : splitChild? row30336Orientation.signs box30336_1_gram16_run0 0 0 7 8 (85872992000666) true = box30336_1_gram16_right := by decide +kernel

private def box30336_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_1_gram16_left.bind (run row30336Orientation.signs 16 0x92a332a8a197829671a4938492a39387438771b4a894987443b798a7b487b387))).map Grid.toRows)
private def box30336_1_gram17_run0 : Option (Grid 12) := box30336_1_gram17_run0Rows.map Grid.ofRows
private theorem box30336_1_gram17_run0_eq : (box30336_1_gram16_left.bind (run row30336Orientation.signs 16 0x92a332a8a197829671a4938492a39387438771b4a894987443b798a7b487b387)) = box30336_1_gram17_run0 := by decide +kernel

private theorem box30336_1_gram17_run : box30336_1_gram16_left.bind (run row30336Orientation.signs 16 0x92a332a8a197829671a4938492a39387438771b4a894987443b798a7b487b387) = box30336_1_gram17_run0 :=
  box30336_1_gram17_run0_eq

private def box30336_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_1_gram17_run0 0 0 4 7 (-74007615705497) false).map Grid.toRows)
private def box30336_1_gram17_left : Option (Grid 12) := box30336_1_gram17_leftRows.map Grid.ofRows
private theorem box30336_1_gram17_left_eq : splitChild? row30336Orientation.signs box30336_1_gram17_run0 0 0 4 7 (-74007615705497) false = box30336_1_gram17_left := by decide +kernel

private def box30336_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_1_gram17_run0 0 0 4 7 (-74007615705497) true).map Grid.toRows)
private def box30336_1_gram17_right : Option (Grid 12) := box30336_1_gram17_rightRows.map Grid.ofRows
private theorem box30336_1_gram17_right_eq : splitChild? row30336Orientation.signs box30336_1_gram17_run0 0 0 4 7 (-74007615705497) true = box30336_1_gram17_right := by decide +kernel

private def box30336_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_1_gram17_left.bind (run row30336Orientation.signs 25 0xa86363a2a63232919231932121303120321032a821a8a69831b7a1978296928671b491a471a4a894a6949384a97498748174))).map Grid.toRows)
private def box30336_1_gram18_run0 : Option (Grid 12) := box30336_1_gram18_run0Rows.map Grid.ofRows
private theorem box30336_1_gram18_run0_eq : (box30336_1_gram17_left.bind (run row30336Orientation.signs 25 0xa86363a2a63232919231932121303120321032a821a8a69831b7a1978296928671b491a471a4a894a6949384a97498748174)) = box30336_1_gram18_run0 := by decide +kernel

private theorem box30336_1_gram18_run : box30336_1_gram17_left.bind (run row30336Orientation.signs 25 0xa86363a2a63232919231932121303120321032a821a8a69831b7a1978296928671b491a471a4a894a6949384a97498748174) = box30336_1_gram18_run0 :=
  box30336_1_gram18_run0_eq

def box30336_1_gram18 : Tree 12 := .close 25 0xa86363a2a63232919231932121303120321032a821a8a69831b7a1978296928671b491a471a4a894a6949384a97498748174
private theorem box30336_1_gram18_checked : box30336_1_gram18.checkToFrom row30336Orientation.signs (fun _ => false) box30336_1_gram17_left = true :=
  Tree.checkToFrom_close_eq box30336_1_gram18_run (by decide +kernel)

private def box30336_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_1_gram17_right.bind (run row30336Orientation.signs 12 0xa23121303120321031b932a821a88296a894938498748174))).map Grid.toRows)
private def box30336_1_gram19_run0 : Option (Grid 12) := box30336_1_gram19_run0Rows.map Grid.ofRows
private theorem box30336_1_gram19_run0_eq : (box30336_1_gram17_right.bind (run row30336Orientation.signs 12 0xa23121303120321031b932a821a88296a894938498748174)) = box30336_1_gram19_run0 := by decide +kernel

private theorem box30336_1_gram19_run : box30336_1_gram17_right.bind (run row30336Orientation.signs 12 0xa23121303120321031b932a821a88296a894938498748174) = box30336_1_gram19_run0 :=
  box30336_1_gram19_run0_eq

def box30336_1_gram19 : Tree 12 := .close 12 0xa23121303120321031b932a821a88296a894938498748174
private theorem box30336_1_gram19_checked : box30336_1_gram19.checkToFrom row30336Orientation.signs (fun _ => false) box30336_1_gram17_right = true :=
  Tree.checkToFrom_close_eq box30336_1_gram19_run (by decide +kernel)

def box30336_1_gram17 : Tree 12 := .split 16 0x92a332a8a197829671a4938492a39387438771b4a894987443b798a7b487b387 4 7 (-74007615705497) box30336_1_gram18 box30336_1_gram19
private theorem box30336_1_gram17_checked : box30336_1_gram17.checkToFrom row30336Orientation.signs (fun _ => false) box30336_1_gram16_left = true :=
  Tree.checkToFrom_split_eq box30336_1_gram17_run box30336_1_gram17_left_eq box30336_1_gram17_right_eq box30336_1_gram18_checked box30336_1_gram19_checked

private def box30336_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_1_gram16_right.bind (run row30336Orientation.signs 17 0x6120618481a2213032a882a682a332a6a69475a8a3b731b7ba87a6876487b387a874))).map Grid.toRows)
private def box30336_1_gram20_run0 : Option (Grid 12) := box30336_1_gram20_run0Rows.map Grid.ofRows
private theorem box30336_1_gram20_run0_eq : (box30336_1_gram16_right.bind (run row30336Orientation.signs 17 0x6120618481a2213032a882a682a332a6a69475a8a3b731b7ba87a6876487b387a874)) = box30336_1_gram20_run0 := by decide +kernel

private theorem box30336_1_gram20_run : box30336_1_gram16_right.bind (run row30336Orientation.signs 17 0x6120618481a2213032a882a682a332a6a69475a8a3b731b7ba87a6876487b387a874) = box30336_1_gram20_run0 :=
  box30336_1_gram20_run0_eq

private def box30336_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_1_gram20_run0 0 0 4 7 (-74007615705497) false).map Grid.toRows)
private def box30336_1_gram20_left : Option (Grid 12) := box30336_1_gram20_leftRows.map Grid.ofRows
private theorem box30336_1_gram20_left_eq : splitChild? row30336Orientation.signs box30336_1_gram20_run0 0 0 4 7 (-74007615705497) false = box30336_1_gram20_left := by decide +kernel

private def box30336_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_1_gram20_run0 0 0 4 7 (-74007615705497) true).map Grid.toRows)
private def box30336_1_gram20_right : Option (Grid 12) := box30336_1_gram20_rightRows.map Grid.ofRows
private theorem box30336_1_gram20_right_eq : splitChild? row30336Orientation.signs box30336_1_gram20_run0 0 0 4 7 (-74007615705497) true = box30336_1_gram20_right := by decide +kernel

private def box30336_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_1_gram20_left.bind (run row30336Orientation.signs 25 0x91869184987481747164817261727291927172512130312076a872a832a831b798a7648782a671b491a471a4a694a974a874))).map Grid.toRows)
private def box30336_1_gram21_run0 : Option (Grid 12) := box30336_1_gram21_run0Rows.map Grid.ofRows
private theorem box30336_1_gram21_run0_eq : (box30336_1_gram20_left.bind (run row30336Orientation.signs 25 0x91869184987481747164817261727291927172512130312076a872a832a831b798a7648782a671b491a471a4a694a974a874)) = box30336_1_gram21_run0 := by decide +kernel

private theorem box30336_1_gram21_run : box30336_1_gram20_left.bind (run row30336Orientation.signs 25 0x91869184987481747164817261727291927172512130312076a872a832a831b798a7648782a671b491a471a4a694a974a874) = box30336_1_gram21_run0 :=
  box30336_1_gram21_run0_eq

def box30336_1_gram21 : Tree 12 := .close 25 0x91869184987481747164817261727291927172512130312076a872a832a831b798a7648782a671b491a471a4a694a974a874
private theorem box30336_1_gram21_checked : box30336_1_gram21.checkToFrom row30336Orientation.signs (fun _ => false) box30336_1_gram20_left = true :=
  Tree.checkToFrom_close_eq box30336_1_gram21_run (by decide +kernel)

private def box30336_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_1_gram20_right.bind (run row30336Orientation.signs 23 0x632032a860a88296a894987480a39271a0515021213092a872a832a8a3b731b798a7a19782a671a4ba74a974a874))).map Grid.toRows)
private def box30336_1_gram22_run0 : Option (Grid 12) := box30336_1_gram22_run0Rows.map Grid.ofRows
private theorem box30336_1_gram22_run0_eq : (box30336_1_gram20_right.bind (run row30336Orientation.signs 23 0x632032a860a88296a894987480a39271a0515021213092a872a832a8a3b731b798a7a19782a671a4ba74a974a874)) = box30336_1_gram22_run0 := by decide +kernel

private theorem box30336_1_gram22_run : box30336_1_gram20_right.bind (run row30336Orientation.signs 23 0x632032a860a88296a894987480a39271a0515021213092a872a832a8a3b731b798a7a19782a671a4ba74a974a874) = box30336_1_gram22_run0 :=
  box30336_1_gram22_run0_eq

def box30336_1_gram22 : Tree 12 := .close 23 0x632032a860a88296a894987480a39271a0515021213092a872a832a8a3b731b798a7a19782a671a4ba74a974a874
private theorem box30336_1_gram22_checked : box30336_1_gram22.checkToFrom row30336Orientation.signs (fun _ => false) box30336_1_gram20_right = true :=
  Tree.checkToFrom_close_eq box30336_1_gram22_run (by decide +kernel)

def box30336_1_gram20 : Tree 12 := .split 17 0x6120618481a2213032a882a682a332a6a69475a8a3b731b7ba87a6876487b387a874 4 7 (-74007615705497) box30336_1_gram21 box30336_1_gram22
private theorem box30336_1_gram20_checked : box30336_1_gram20.checkToFrom row30336Orientation.signs (fun _ => false) box30336_1_gram16_right = true :=
  Tree.checkToFrom_split_eq box30336_1_gram20_run box30336_1_gram20_left_eq box30336_1_gram20_right_eq box30336_1_gram21_checked box30336_1_gram22_checked

def box30336_1_gram16 : Tree 12 := .split 5 0xa19771a4a19771a4a974 7 8 (85872992000666) box30336_1_gram17 box30336_1_gram20
private theorem box30336_1_gram16_checked : box30336_1_gram16.checkToFrom row30336Orientation.signs (fun _ => false) box30336_1_gram14_right = true :=
  Tree.checkToFrom_split_eq box30336_1_gram16_run box30336_1_gram16_left_eq box30336_1_gram16_right_eq box30336_1_gram17_checked box30336_1_gram20_checked

def box30336_1_gram14 : Tree 12 := .split 2 0xa6876487 4 7 (-85872992000668) box30336_1_gram15 box30336_1_gram16
private theorem box30336_1_gram14_checked : box30336_1_gram14.checkToFrom row30336Orientation.signs (fun _ => false) box30336_1_gram12_right = true :=
  Tree.checkToFrom_split_eq box30336_1_gram14_run box30336_1_gram14_left_eq box30336_1_gram14_right_eq box30336_1_gram15_checked box30336_1_gram16_checked

def box30336_1_gram12 : Tree 12 := .split 5 0x71a4a1b471b4ba94a974 7 8 (62142239410324) box30336_1_gram13 box30336_1_gram14
private theorem box30336_1_gram12_checked : box30336_1_gram12.checkToFrom row30336Orientation.signs (fun _ => false) box30336_1_gram11_left = true :=
  Tree.checkToFrom_split_eq box30336_1_gram12_run box30336_1_gram12_left_eq box30336_1_gram12_right_eq box30336_1_gram13_checked box30336_1_gram14_checked

private def box30336_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_1_gram11_right.bind (run row30336Orientation.signs 25 0x74a9a97474a9a97474a943b7a97474a9a97474a9a97474a9a19771b4a97474a9a97474a9a97474a9a97474a9ba947194a974))).map Grid.toRows)
private def box30336_1_gram23_run0 : Option (Grid 12) := box30336_1_gram23_run0Rows.map Grid.ofRows
private theorem box30336_1_gram23_run0_eq : (box30336_1_gram11_right.bind (run row30336Orientation.signs 25 0x74a9a97474a9a97474a943b7a97474a9a97474a9a97474a9a19771b4a97474a9a97474a9a97474a9a97474a9ba947194a974)) = box30336_1_gram23_run0 := by decide +kernel

private theorem box30336_1_gram23_run : box30336_1_gram11_right.bind (run row30336Orientation.signs 25 0x74a9a97474a9a97474a943b7a97474a9a97474a9a97474a9a19771b4a97474a9a97474a9a97474a9a97474a9ba947194a974) = box30336_1_gram23_run0 :=
  box30336_1_gram23_run0_eq

private def box30336_1_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_1_gram23_run0 0 0 7 8 (62142239410324) false).map Grid.toRows)
private def box30336_1_gram23_left : Option (Grid 12) := box30336_1_gram23_leftRows.map Grid.ofRows
private theorem box30336_1_gram23_left_eq : splitChild? row30336Orientation.signs box30336_1_gram23_run0 0 0 7 8 (62142239410324) false = box30336_1_gram23_left := by decide +kernel

private def box30336_1_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_1_gram23_run0 0 0 7 8 (62142239410324) true).map Grid.toRows)
private def box30336_1_gram23_right : Option (Grid 12) := box30336_1_gram23_rightRows.map Grid.ofRows
private theorem box30336_1_gram23_right_eq : splitChild? row30336Orientation.signs box30336_1_gram23_run0 0 0 7 8 (62142239410324) true = box30336_1_gram23_right := by decide +kernel

private def box30336_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_1_gram23_left.bind (run row30336Orientation.signs 14 0x321031b932a821a88296a89493849874817487b392a393a898a7b387))).map Grid.toRows)
private def box30336_1_gram24_run0 : Option (Grid 12) := box30336_1_gram24_run0Rows.map Grid.ofRows
private theorem box30336_1_gram24_run0_eq : (box30336_1_gram23_left.bind (run row30336Orientation.signs 14 0x321031b932a821a88296a89493849874817487b392a393a898a7b387)) = box30336_1_gram24_run0 := by decide +kernel

private theorem box30336_1_gram24_run : box30336_1_gram23_left.bind (run row30336Orientation.signs 14 0x321031b932a821a88296a89493849874817487b392a393a898a7b387) = box30336_1_gram24_run0 :=
  box30336_1_gram24_run0_eq

def box30336_1_gram24 : Tree 12 := .close 14 0x321031b932a821a88296a89493849874817487b392a393a898a7b387
private theorem box30336_1_gram24_checked : box30336_1_gram24.checkToFrom row30336Orientation.signs (fun _ => false) box30336_1_gram23_left = true :=
  Tree.checkToFrom_close_eq box30336_1_gram24_run (by decide +kernel)

private def box30336_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_1_gram23_right.bind (run row30336Orientation.signs 31 0x31a2a152a231a32121303120321032a821a831b78296b1a5a174817492a393a832a8a3b7829671b4a894ba74987492a374a9a3b798a7ba74a974a8749374))).map Grid.toRows)
private def box30336_1_gram25_run0 : Option (Grid 12) := box30336_1_gram25_run0Rows.map Grid.ofRows
private theorem box30336_1_gram25_run0_eq : (box30336_1_gram23_right.bind (run row30336Orientation.signs 31 0x31a2a152a231a32121303120321032a821a831b78296b1a5a174817492a393a832a8a3b7829671b4a894ba74987492a374a9a3b798a7ba74a974a8749374)) = box30336_1_gram25_run0 := by decide +kernel

private theorem box30336_1_gram25_run : box30336_1_gram23_right.bind (run row30336Orientation.signs 31 0x31a2a152a231a32121303120321032a821a831b78296b1a5a174817492a393a832a8a3b7829671b4a894ba74987492a374a9a3b798a7ba74a974a8749374) = box30336_1_gram25_run0 :=
  box30336_1_gram25_run0_eq

def box30336_1_gram25 : Tree 12 := .close 31 0x31a2a152a231a32121303120321032a821a831b78296b1a5a174817492a393a832a8a3b7829671b4a894ba74987492a374a9a3b798a7ba74a974a8749374
private theorem box30336_1_gram25_checked : box30336_1_gram25.checkToFrom row30336Orientation.signs (fun _ => false) box30336_1_gram23_right = true :=
  Tree.checkToFrom_close_eq box30336_1_gram25_run (by decide +kernel)

def box30336_1_gram23 : Tree 12 := .split 25 0x74a9a97474a9a97474a943b7a97474a9a97474a9a97474a9a19771b4a97474a9a97474a9a97474a9a97474a9ba947194a974 7 8 (62142239410324) box30336_1_gram24 box30336_1_gram25
private theorem box30336_1_gram23_checked : box30336_1_gram23.checkToFrom row30336Orientation.signs (fun _ => false) box30336_1_gram11_right = true :=
  Tree.checkToFrom_split_eq box30336_1_gram23_run box30336_1_gram23_left_eq box30336_1_gram23_right_eq box30336_1_gram24_checked box30336_1_gram25_checked

def box30336_1_gram11 : Tree 12 := .split 1 0xb387 4 7 (-62142239410325) box30336_1_gram12 box30336_1_gram23
private theorem box30336_1_gram11_checked : box30336_1_gram11.checkToFrom row30336Orientation.signs (fun _ => false) box30336_1_gram10_left = true :=
  Tree.checkToFrom_split_eq box30336_1_gram11_run box30336_1_gram11_left_eq box30336_1_gram11_right_eq box30336_1_gram12_checked box30336_1_gram23_checked

private def box30336_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_1_gram10_right.bind (run row30336Orientation.signs 2 0x75a872a8))).map Grid.toRows)
private def box30336_1_gram26_run0 : Option (Grid 12) := box30336_1_gram26_run0Rows.map Grid.ofRows
private theorem box30336_1_gram26_run0_eq : (box30336_1_gram10_right.bind (run row30336Orientation.signs 2 0x75a872a8)) = box30336_1_gram26_run0 := by decide +kernel

private theorem box30336_1_gram26_run : box30336_1_gram10_right.bind (run row30336Orientation.signs 2 0x75a872a8) = box30336_1_gram26_run0 :=
  box30336_1_gram26_run0_eq

private def box30336_1_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_1_gram26_run0 0 0 4 7 (-62142239410325) false).map Grid.toRows)
private def box30336_1_gram26_left : Option (Grid 12) := box30336_1_gram26_leftRows.map Grid.ofRows
private theorem box30336_1_gram26_left_eq : splitChild? row30336Orientation.signs box30336_1_gram26_run0 0 0 4 7 (-62142239410325) false = box30336_1_gram26_left := by decide +kernel

private def box30336_1_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_1_gram26_run0 0 0 4 7 (-62142239410325) true).map Grid.toRows)
private def box30336_1_gram26_right : Option (Grid 12) := box30336_1_gram26_rightRows.map Grid.ofRows
private theorem box30336_1_gram26_right_eq : splitChild? row30336Orientation.signs box30336_1_gram26_run0 0 0 4 7 (-62142239410325) true = box30336_1_gram26_right := by decide +kernel

private def box30336_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_1_gram26_left.bind (run row30336Orientation.signs 9 0x71a4a19771a4a6946487a1b471b4ba94a974))).map Grid.toRows)
private def box30336_1_gram27_run0 : Option (Grid 12) := box30336_1_gram27_run0Rows.map Grid.ofRows
private theorem box30336_1_gram27_run0_eq : (box30336_1_gram26_left.bind (run row30336Orientation.signs 9 0x71a4a19771a4a6946487a1b471b4ba94a974)) = box30336_1_gram27_run0 := by decide +kernel

private theorem box30336_1_gram27_run : box30336_1_gram26_left.bind (run row30336Orientation.signs 9 0x71a4a19771a4a6946487a1b471b4ba94a974) = box30336_1_gram27_run0 :=
  box30336_1_gram27_run0_eq

private def box30336_1_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_1_gram27_run0 0 0 7 8 (142095346154694) false).map Grid.toRows)
private def box30336_1_gram27_left : Option (Grid 12) := box30336_1_gram27_leftRows.map Grid.ofRows
private theorem box30336_1_gram27_left_eq : splitChild? row30336Orientation.signs box30336_1_gram27_run0 0 0 7 8 (142095346154694) false = box30336_1_gram27_left := by decide +kernel

private def box30336_1_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_1_gram27_run0 0 0 7 8 (142095346154694) true).map Grid.toRows)
private def box30336_1_gram27_right : Option (Grid 12) := box30336_1_gram27_rightRows.map Grid.ofRows
private theorem box30336_1_gram27_right_eq : splitChild? row30336Orientation.signs box30336_1_gram27_run0 0 0 7 8 (142095346154694) true = box30336_1_gram27_right := by decide +kernel

private def box30336_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_1_gram27_left.bind (run row30336Orientation.signs 5 0x82a676a853b7a687b387))).map Grid.toRows)
private def box30336_1_gram28_run0 : Option (Grid 12) := box30336_1_gram28_run0Rows.map Grid.ofRows
private theorem box30336_1_gram28_run0_eq : (box30336_1_gram27_left.bind (run row30336Orientation.signs 5 0x82a676a853b7a687b387)) = box30336_1_gram28_run0 := by decide +kernel

private theorem box30336_1_gram28_run : box30336_1_gram27_left.bind (run row30336Orientation.signs 5 0x82a676a853b7a687b387) = box30336_1_gram28_run0 :=
  box30336_1_gram28_run0_eq

private def box30336_1_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_1_gram28_run0 0 0 4 7 (-85872992000668) false).map Grid.toRows)
private def box30336_1_gram28_left : Option (Grid 12) := box30336_1_gram28_leftRows.map Grid.ofRows
private theorem box30336_1_gram28_left_eq : splitChild? row30336Orientation.signs box30336_1_gram28_run0 0 0 4 7 (-85872992000668) false = box30336_1_gram28_left := by decide +kernel

private def box30336_1_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_1_gram28_run0 0 0 4 7 (-85872992000668) true).map Grid.toRows)
private def box30336_1_gram28_right : Option (Grid 12) := box30336_1_gram28_rightRows.map Grid.ofRows
private theorem box30336_1_gram28_right_eq : splitChild? row30336Orientation.signs box30336_1_gram28_run0 0 0 4 7 (-85872992000668) true = box30336_1_gram28_right := by decide +kernel

private def box30336_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_1_gram28_left.bind (run row30336Orientation.signs 28 0x10767694618460a3708380a260a2617272b1b2917291a0515021213092a831b7a197648782a632a671b471a4a69476846184a97498748174))).map Grid.toRows)
private def box30336_1_gram29_run0 : Option (Grid 12) := box30336_1_gram29_run0Rows.map Grid.ofRows
private theorem box30336_1_gram29_run0_eq : (box30336_1_gram28_left.bind (run row30336Orientation.signs 28 0x10767694618460a3708380a260a2617272b1b2917291a0515021213092a831b7a197648782a632a671b471a4a69476846184a97498748174)) = box30336_1_gram29_run0 := by decide +kernel

private theorem box30336_1_gram29_run : box30336_1_gram28_left.bind (run row30336Orientation.signs 28 0x10767694618460a3708380a260a2617272b1b2917291a0515021213092a831b7a197648782a632a671b471a4a69476846184a97498748174) = box30336_1_gram29_run0 :=
  box30336_1_gram29_run0_eq

def box30336_1_gram29 : Tree 12 := .close 28 0x10767694618460a3708380a260a2617272b1b2917291a0515021213092a831b7a197648782a632a671b471a4a69476846184a97498748174
private theorem box30336_1_gram29_checked : box30336_1_gram29.checkToFrom row30336Orientation.signs (fun _ => false) box30336_1_gram28_left = true :=
  Tree.checkToFrom_close_eq box30336_1_gram29_run (by decide +kernel)

private def box30336_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_1_gram28_right.bind (run row30336Orientation.signs 32 0x40a770a6a076407660a3708380a260a2a051a1606130a0636052a05140515021618465a381a22130532032a8a3b731b7a19771a4ba745021213032a831b7a19771a4ba94a974))).map Grid.toRows)
private def box30336_1_gram30_run0 : Option (Grid 12) := box30336_1_gram30_run0Rows.map Grid.ofRows
private theorem box30336_1_gram30_run0_eq : (box30336_1_gram28_right.bind (run row30336Orientation.signs 32 0x40a770a6a076407660a3708380a260a2a051a1606130a0636052a05140515021618465a381a22130532032a8a3b731b7a19771a4ba745021213032a831b7a19771a4ba94a974)) = box30336_1_gram30_run0 := by decide +kernel

private def box30336_1_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_1_gram30_run0.bind (run row30336Orientation.signs 3 0x40a770a6a076))).map Grid.toRows)
private def box30336_1_gram30_run32 : Option (Grid 12) := box30336_1_gram30_run32Rows.map Grid.ofRows
private theorem box30336_1_gram30_run32_eq : (box30336_1_gram30_run0.bind (run row30336Orientation.signs 3 0x40a770a6a076)) = box30336_1_gram30_run32 := by decide +kernel

private theorem box30336_1_gram30_run : box30336_1_gram28_right.bind (run row30336Orientation.signs 35 0x40a770a6a076407660a3708380a260a2a051a1606130a0636052a05140515021618465a381a22130532032a8a3b731b7a19771a4ba745021213032a831b7a19771a4ba94a974) = box30336_1_gram30_run32 :=
  run_from_eq row30336Orientation.signs 32 3 0x40a770a6a076407660a3708380a260a2a051a1606130a0636052a05140515021618465a381a22130532032a8a3b731b7a19771a4ba745021213032a831b7a19771a4ba94a974 box30336_1_gram30_run0_eq (box30336_1_gram30_run32_eq)

def box30336_1_gram30 : Tree 12 := .close 35 0x40a770a6a076407660a3708380a260a2a051a1606130a0636052a05140515021618465a381a22130532032a8a3b731b7a19771a4ba745021213032a831b7a19771a4ba94a974
private theorem box30336_1_gram30_checked : box30336_1_gram30.checkToFrom row30336Orientation.signs (fun _ => false) box30336_1_gram28_right = true :=
  Tree.checkToFrom_close_eq box30336_1_gram30_run (by decide +kernel)

def box30336_1_gram28 : Tree 12 := .split 5 0x82a676a853b7a687b387 4 7 (-85872992000668) box30336_1_gram29 box30336_1_gram30
private theorem box30336_1_gram28_checked : box30336_1_gram28.checkToFrom row30336Orientation.signs (fun _ => false) box30336_1_gram27_left = true :=
  Tree.checkToFrom_split_eq box30336_1_gram28_run box30336_1_gram28_left_eq box30336_1_gram28_right_eq box30336_1_gram29_checked box30336_1_gram30_checked

private def box30336_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_1_gram27_right.bind (run row30336Orientation.signs 1 0x6487))).map Grid.toRows)
private def box30336_1_gram31_run0 : Option (Grid 12) := box30336_1_gram31_run0Rows.map Grid.ofRows
private theorem box30336_1_gram31_run0_eq : (box30336_1_gram27_right.bind (run row30336Orientation.signs 1 0x6487)) = box30336_1_gram31_run0 := by decide +kernel

private theorem box30336_1_gram31_run : box30336_1_gram27_right.bind (run row30336Orientation.signs 1 0x6487) = box30336_1_gram31_run0 :=
  box30336_1_gram31_run0_eq

def box30336_1_gram31 : Tree 12 := .close 1 0x6487
private theorem box30336_1_gram31_checked : box30336_1_gram31.checkToFrom row30336Orientation.signs (fun _ => false) box30336_1_gram27_right = true :=
  Tree.checkToFrom_close_eq box30336_1_gram31_run (by decide +kernel)

def box30336_1_gram27 : Tree 12 := .split 9 0x71a4a19771a4a6946487a1b471b4ba94a974 7 8 (142095346154694) box30336_1_gram28 box30336_1_gram31
private theorem box30336_1_gram27_checked : box30336_1_gram27.checkToFrom row30336Orientation.signs (fun _ => false) box30336_1_gram26_left = true :=
  Tree.checkToFrom_split_eq box30336_1_gram27_run box30336_1_gram27_left_eq box30336_1_gram27_right_eq box30336_1_gram28_checked box30336_1_gram31_checked

private def box30336_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_1_gram26_right.bind (run row30336Orientation.signs 32 0x75ba74a992a8649882a64296a694ba74a974987474a992a86498a974987474a9a19782a671b4a694a97474a96498a974987474a9a97474a9a97474a9ba947194a974))).map Grid.toRows)
private def box30336_1_gram32_run0 : Option (Grid 12) := box30336_1_gram32_run0Rows.map Grid.ofRows
private theorem box30336_1_gram32_run0_eq : (box30336_1_gram26_right.bind (run row30336Orientation.signs 32 0x75ba74a992a8649882a64296a694ba74a974987474a992a86498a974987474a9a19782a671b4a694a97474a96498a974987474a9a97474a9a97474a9ba947194a974)) = box30336_1_gram32_run0 := by decide +kernel

private def box30336_1_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_1_gram32_run0.bind (run row30336Orientation.signs 1 0x75ba))).map Grid.toRows)
private def box30336_1_gram32_run32 : Option (Grid 12) := box30336_1_gram32_run32Rows.map Grid.ofRows
private theorem box30336_1_gram32_run32_eq : (box30336_1_gram32_run0.bind (run row30336Orientation.signs 1 0x75ba)) = box30336_1_gram32_run32 := by decide +kernel

private theorem box30336_1_gram32_run : box30336_1_gram26_right.bind (run row30336Orientation.signs 33 0x75ba74a992a8649882a64296a694ba74a974987474a992a86498a974987474a9a19782a671b4a694a97474a96498a974987474a9a97474a9a97474a9ba947194a974) = box30336_1_gram32_run32 :=
  run_from_eq row30336Orientation.signs 32 1 0x75ba74a992a8649882a64296a694ba74a974987474a992a86498a974987474a9a19782a671b4a694a97474a96498a974987474a9a97474a9a97474a9ba947194a974 box30336_1_gram32_run0_eq (box30336_1_gram32_run32_eq)

private def box30336_1_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_1_gram32_run32 0 0 7 8 (142446357695196) false).map Grid.toRows)
private def box30336_1_gram32_left : Option (Grid 12) := box30336_1_gram32_leftRows.map Grid.ofRows
private theorem box30336_1_gram32_left_eq : splitChild? row30336Orientation.signs box30336_1_gram32_run32 0 0 7 8 (142446357695196) false = box30336_1_gram32_left := by decide +kernel

private def box30336_1_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_1_gram32_run32 0 0 7 8 (142446357695196) true).map Grid.toRows)
private def box30336_1_gram32_right : Option (Grid 12) := box30336_1_gram32_rightRows.map Grid.ofRows
private theorem box30336_1_gram32_right_eq : splitChild? row30336Orientation.signs box30336_1_gram32_run32 0 0 7 8 (142446357695196) true = box30336_1_gram32_right := by decide +kernel

private def box30336_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_1_gram32_left.bind (run row30336Orientation.signs 27 0x217421a37183726381a2a14242b14271b251425121303120321032a8a3b731b754a7b38782a64296b1a571b421a4a694ba74a1745471))).map Grid.toRows)
private def box30336_1_gram33_run0 : Option (Grid 12) := box30336_1_gram33_run0Rows.map Grid.ofRows
private theorem box30336_1_gram33_run0_eq : (box30336_1_gram32_left.bind (run row30336Orientation.signs 27 0x217421a37183726381a2a14242b14271b251425121303120321032a8a3b731b754a7b38782a64296b1a571b421a4a694ba74a1745471)) = box30336_1_gram33_run0 := by decide +kernel

private theorem box30336_1_gram33_run : box30336_1_gram32_left.bind (run row30336Orientation.signs 27 0x217421a37183726381a2a14242b14271b251425121303120321032a8a3b731b754a7b38782a64296b1a571b421a4a694ba74a1745471) = box30336_1_gram33_run0 :=
  box30336_1_gram33_run0_eq

def box30336_1_gram33 : Tree 12 := .close 27 0x217421a37183726381a2a14242b14271b251425121303120321032a8a3b731b754a7b38782a64296b1a571b421a4a694ba74a1745471
private theorem box30336_1_gram33_checked : box30336_1_gram33.checkToFrom row30336Orientation.signs (fun _ => false) box30336_1_gram32_left = true :=
  Tree.checkToFrom_close_eq box30336_1_gram33_run (by decide +kernel)

private def box30336_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_1_gram32_right.bind (run row30336Orientation.signs 1 0x7684))).map Grid.toRows)
private def box30336_1_gram34_run0 : Option (Grid 12) := box30336_1_gram34_run0Rows.map Grid.ofRows
private theorem box30336_1_gram34_run0_eq : (box30336_1_gram32_right.bind (run row30336Orientation.signs 1 0x7684)) = box30336_1_gram34_run0 := by decide +kernel

private theorem box30336_1_gram34_run : box30336_1_gram32_right.bind (run row30336Orientation.signs 1 0x7684) = box30336_1_gram34_run0 :=
  box30336_1_gram34_run0_eq

def box30336_1_gram34 : Tree 12 := .close 1 0x7684
private theorem box30336_1_gram34_checked : box30336_1_gram34.checkToFrom row30336Orientation.signs (fun _ => false) box30336_1_gram32_right = true :=
  Tree.checkToFrom_close_eq box30336_1_gram34_run (by decide +kernel)

def box30336_1_gram32 : Tree 12 := .split 33 0x75ba74a992a8649882a64296a694ba74a974987474a992a86498a974987474a9a19782a671b4a694a97474a96498a974987474a9a97474a9a97474a9ba947194a974 7 8 (142446357695196) box30336_1_gram33 box30336_1_gram34
private theorem box30336_1_gram32_checked : box30336_1_gram32.checkToFrom row30336Orientation.signs (fun _ => false) box30336_1_gram26_right = true :=
  Tree.checkToFrom_split_eq box30336_1_gram32_run box30336_1_gram32_left_eq box30336_1_gram32_right_eq box30336_1_gram33_checked box30336_1_gram34_checked

def box30336_1_gram26 : Tree 12 := .split 2 0x75a872a8 4 7 (-62142239410325) box30336_1_gram27 box30336_1_gram32
private theorem box30336_1_gram26_checked : box30336_1_gram26.checkToFrom row30336Orientation.signs (fun _ => false) box30336_1_gram10_right = true :=
  Tree.checkToFrom_split_eq box30336_1_gram26_run box30336_1_gram26_left_eq box30336_1_gram26_right_eq box30336_1_gram27_checked box30336_1_gram32_checked

def box30336_1_gram10 : Tree 12 := .split 0 0x0 7 8 (109603744591009) box30336_1_gram11 box30336_1_gram26
private theorem box30336_1_gram10_checked : box30336_1_gram10.checkToFrom row30336Orientation.signs (fun _ => false) box30336_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box30336_1_gram10_run box30336_1_gram10_left_eq box30336_1_gram10_right_eq box30336_1_gram11_checked box30336_1_gram26_checked

def box30336_1_gram0 : Tree 12 := .split 5 0x32606032326082a37263 4 7 (-109603744591010) box30336_1_gram1 box30336_1_gram10
private theorem box30336_1_gram0_checked : box30336_1_gram0.checkToFrom row30336Orientation.signs (fun _ => false) box30336_1_start = true :=
  Tree.checkToFrom_split_eq box30336_1_gram0_run box30336_1_gram0_left_eq box30336_1_gram0_right_eq box30336_1_gram1_checked box30336_1_gram10_checked

def box30336_1 : CoherenceTree 12 := .box box30336_1_gram0

theorem box30336_1_checked : box30336_1.withAngles row30336Pattern row30336Orientation.signs row30336Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30336Pattern) (s := row30336Orientation.signs) (cuts := row30336Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box30336_1_gram0)
    box30336_1_start_eq box30336_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
