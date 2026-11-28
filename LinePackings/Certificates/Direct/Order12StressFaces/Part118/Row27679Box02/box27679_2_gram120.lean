module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box02.Bounds

/-! # Gram checks for row 27679 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27679_2_gram120_run : box27679_2_gram68_right.bind (run row27679Orientation.signs 0 0x0) = box27679_2_gram68_right :=
  run_from_zero row27679Orientation.signs 0 box27679_2_gram68_right

private def box27679_2_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram68_right 0 0 3 4 (164235345501353) false).map Grid.toRows)
private def box27679_2_gram120_left : Option (Grid 12) := box27679_2_gram120_leftRows.map Grid.ofRows
private theorem box27679_2_gram120_left_eq : splitChild? row27679Orientation.signs box27679_2_gram68_right 0 0 3 4 (164235345501353) false = box27679_2_gram120_left := by decide +kernel

private def box27679_2_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram68_right 0 0 3 4 (164235345501353) true).map Grid.toRows)
private def box27679_2_gram120_right : Option (Grid 12) := box27679_2_gram120_rightRows.map Grid.ofRows
private theorem box27679_2_gram120_right_eq : splitChild? row27679Orientation.signs box27679_2_gram68_right 0 0 3 4 (164235345501353) true = box27679_2_gram120_right := by decide +kernel

private def box27679_2_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram120_left.bind (run row27679Orientation.signs 4 0xb184b19391434031))).map Grid.toRows)
private def box27679_2_gram121_run0 : Option (Grid 12) := box27679_2_gram121_run0Rows.map Grid.ofRows
private theorem box27679_2_gram121_run0_eq : (box27679_2_gram120_left.bind (run row27679Orientation.signs 4 0xb184b19391434031)) = box27679_2_gram121_run0 := by decide +kernel

private theorem box27679_2_gram121_run : box27679_2_gram120_left.bind (run row27679Orientation.signs 4 0xb184b19391434031) = box27679_2_gram121_run0 :=
  box27679_2_gram121_run0_eq

private def box27679_2_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram121_run0 0 0 1 7 (-37206777352498) false).map Grid.toRows)
private def box27679_2_gram121_left : Option (Grid 12) := box27679_2_gram121_leftRows.map Grid.ofRows
private theorem box27679_2_gram121_left_eq : splitChild? row27679Orientation.signs box27679_2_gram121_run0 0 0 1 7 (-37206777352498) false = box27679_2_gram121_left := by decide +kernel

private def box27679_2_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram121_run0 0 0 1 7 (-37206777352498) true).map Grid.toRows)
private def box27679_2_gram121_right : Option (Grid 12) := box27679_2_gram121_rightRows.map Grid.ofRows
private theorem box27679_2_gram121_right_eq : splitChild? row27679Orientation.signs box27679_2_gram121_run0 0 0 1 7 (-37206777352498) true = box27679_2_gram121_right := by decide +kernel

private def box27679_2_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram121_left.bind (run row27679Orientation.signs 3 0xa8b7b781b741))).map Grid.toRows)
private def box27679_2_gram122_run0 : Option (Grid 12) := box27679_2_gram122_run0Rows.map Grid.ofRows
private theorem box27679_2_gram122_run0_eq : (box27679_2_gram121_left.bind (run row27679Orientation.signs 3 0xa8b7b781b741)) = box27679_2_gram122_run0 := by decide +kernel

private theorem box27679_2_gram122_run : box27679_2_gram121_left.bind (run row27679Orientation.signs 3 0xa8b7b781b741) = box27679_2_gram122_run0 :=
  box27679_2_gram122_run0_eq

private def box27679_2_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram122_run0 0 0 3 4 (143904922822373) false).map Grid.toRows)
private def box27679_2_gram122_left : Option (Grid 12) := box27679_2_gram122_leftRows.map Grid.ofRows
private theorem box27679_2_gram122_left_eq : splitChild? row27679Orientation.signs box27679_2_gram122_run0 0 0 3 4 (143904922822373) false = box27679_2_gram122_left := by decide +kernel

private def box27679_2_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram122_run0 0 0 3 4 (143904922822373) true).map Grid.toRows)
private def box27679_2_gram122_right : Option (Grid 12) := box27679_2_gram122_rightRows.map Grid.ofRows
private theorem box27679_2_gram122_right_eq : splitChild? row27679Orientation.signs box27679_2_gram122_run0 0 0 3 4 (143904922822373) true = box27679_2_gram122_right := by decide +kernel

private def box27679_2_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram122_left.bind (run row27679Orientation.signs 1 0x9143))).map Grid.toRows)
private def box27679_2_gram123_run0 : Option (Grid 12) := box27679_2_gram123_run0Rows.map Grid.ofRows
private theorem box27679_2_gram123_run0_eq : (box27679_2_gram122_left.bind (run row27679Orientation.signs 1 0x9143)) = box27679_2_gram123_run0 := by decide +kernel

private theorem box27679_2_gram123_run : box27679_2_gram122_left.bind (run row27679Orientation.signs 1 0x9143) = box27679_2_gram123_run0 :=
  box27679_2_gram123_run0_eq

private def box27679_2_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram123_run0 0 0 1 7 (-47933401066804) false).map Grid.toRows)
private def box27679_2_gram123_left : Option (Grid 12) := box27679_2_gram123_leftRows.map Grid.ofRows
private theorem box27679_2_gram123_left_eq : splitChild? row27679Orientation.signs box27679_2_gram123_run0 0 0 1 7 (-47933401066804) false = box27679_2_gram123_left := by decide +kernel

private def box27679_2_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram123_run0 0 0 1 7 (-47933401066804) true).map Grid.toRows)
private def box27679_2_gram123_right : Option (Grid 12) := box27679_2_gram123_rightRows.map Grid.ofRows
private theorem box27679_2_gram123_right_eq : splitChild? row27679Orientation.signs box27679_2_gram123_run0 0 0 1 7 (-47933401066804) true = box27679_2_gram123_right := by decide +kernel

private def box27679_2_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram123_left.bind (run row27679Orientation.signs 2 0x54719741))).map Grid.toRows)
private def box27679_2_gram124_run0 : Option (Grid 12) := box27679_2_gram124_run0Rows.map Grid.ofRows
private theorem box27679_2_gram124_run0_eq : (box27679_2_gram123_left.bind (run row27679Orientation.signs 2 0x54719741)) = box27679_2_gram124_run0 := by decide +kernel

private theorem box27679_2_gram124_run : box27679_2_gram123_left.bind (run row27679Orientation.signs 2 0x54719741) = box27679_2_gram124_run0 :=
  box27679_2_gram124_run0_eq

private def box27679_2_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram124_run0 0 0 3 4 (133739711482883) false).map Grid.toRows)
private def box27679_2_gram124_left : Option (Grid 12) := box27679_2_gram124_leftRows.map Grid.ofRows
private theorem box27679_2_gram124_left_eq : splitChild? row27679Orientation.signs box27679_2_gram124_run0 0 0 3 4 (133739711482883) false = box27679_2_gram124_left := by decide +kernel

private def box27679_2_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram124_run0 0 0 3 4 (133739711482883) true).map Grid.toRows)
private def box27679_2_gram124_right : Option (Grid 12) := box27679_2_gram124_rightRows.map Grid.ofRows
private theorem box27679_2_gram124_right_eq : splitChild? row27679Orientation.signs box27679_2_gram124_run0 0 0 3 4 (133739711482883) true = box27679_2_gram124_right := by decide +kernel

private def box27679_2_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram124_left.bind (run row27679Orientation.signs 32 0x70838063706360727681867186b9617575a3b6739843763275a1b781847132707620a397a187819398436043974170319840a3879143614380437341704164314031))).map Grid.toRows)
private def box27679_2_gram125_run0 : Option (Grid 12) := box27679_2_gram125_run0Rows.map Grid.ofRows
private theorem box27679_2_gram125_run0_eq : (box27679_2_gram124_left.bind (run row27679Orientation.signs 32 0x70838063706360727681867186b9617575a3b6739843763275a1b781847132707620a397a187819398436043974170319840a3879143614380437341704164314031)) = box27679_2_gram125_run0 := by decide +kernel

private def box27679_2_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram125_run0.bind (run row27679Orientation.signs 1 0x7083))).map Grid.toRows)
private def box27679_2_gram125_run32 : Option (Grid 12) := box27679_2_gram125_run32Rows.map Grid.ofRows
private theorem box27679_2_gram125_run32_eq : (box27679_2_gram125_run0.bind (run row27679Orientation.signs 1 0x7083)) = box27679_2_gram125_run32 := by decide +kernel

private theorem box27679_2_gram125_run : box27679_2_gram124_left.bind (run row27679Orientation.signs 33 0x70838063706360727681867186b9617575a3b6739843763275a1b781847132707620a397a187819398436043974170319840a3879143614380437341704164314031) = box27679_2_gram125_run32 :=
  run_from_eq row27679Orientation.signs 32 1 0x70838063706360727681867186b9617575a3b6739843763275a1b781847132707620a397a187819398436043974170319840a3879143614380437341704164314031 box27679_2_gram125_run0_eq (box27679_2_gram125_run32_eq)

def box27679_2_gram125 : Tree 12 := .close 33 0x70838063706360727681867186b9617575a3b6739843763275a1b781847132707620a397a187819398436043974170319840a3879143614380437341704164314031
private theorem box27679_2_gram125_checked : box27679_2_gram125.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram124_left = true :=
  Tree.checkToFrom_close_eq box27679_2_gram125_run (by decide +kernel)

private def box27679_2_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram124_right.bind (run row27679Orientation.signs 22 0x61a7a176a175617575a361737563a36276323270a397a653974170417031a397a38776539143734153414031))).map Grid.toRows)
private def box27679_2_gram126_run0 : Option (Grid 12) := box27679_2_gram126_run0Rows.map Grid.ofRows
private theorem box27679_2_gram126_run0_eq : (box27679_2_gram124_right.bind (run row27679Orientation.signs 22 0x61a7a176a175617575a361737563a36276323270a397a653974170417031a397a38776539143734153414031)) = box27679_2_gram126_run0 := by decide +kernel

private theorem box27679_2_gram126_run : box27679_2_gram124_right.bind (run row27679Orientation.signs 22 0x61a7a176a175617575a361737563a36276323270a397a653974170417031a397a38776539143734153414031) = box27679_2_gram126_run0 :=
  box27679_2_gram126_run0_eq

def box27679_2_gram126 : Tree 12 := .close 22 0x61a7a176a175617575a361737563a36276323270a397a653974170417031a397a38776539143734153414031
private theorem box27679_2_gram126_checked : box27679_2_gram126.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram124_right = true :=
  Tree.checkToFrom_close_eq box27679_2_gram126_run (by decide +kernel)

def box27679_2_gram124 : Tree 12 := .split 2 0x54719741 3 4 (133739711482883) box27679_2_gram125 box27679_2_gram126
private theorem box27679_2_gram124_checked : box27679_2_gram124.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram123_left = true :=
  Tree.checkToFrom_split_eq box27679_2_gram124_run box27679_2_gram124_left_eq box27679_2_gram124_right_eq box27679_2_gram125_checked box27679_2_gram126_checked

private def box27679_2_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram123_right.bind (run row27679Orientation.signs 28 0x7632327121307385326552737653758185baa871b57185713270a8b7a17575a375a1b78153417031a397a387a187a175b174547197417341))).map Grid.toRows)
private def box27679_2_gram127_run0 : Option (Grid 12) := box27679_2_gram127_run0Rows.map Grid.ofRows
private theorem box27679_2_gram127_run0_eq : (box27679_2_gram123_right.bind (run row27679Orientation.signs 28 0x7632327121307385326552737653758185baa871b57185713270a8b7a17575a375a1b78153417031a397a387a187a175b174547197417341)) = box27679_2_gram127_run0 := by decide +kernel

private theorem box27679_2_gram127_run : box27679_2_gram123_right.bind (run row27679Orientation.signs 28 0x7632327121307385326552737653758185baa871b57185713270a8b7a17575a375a1b78153417031a397a387a187a175b174547197417341) = box27679_2_gram127_run0 :=
  box27679_2_gram127_run0_eq

def box27679_2_gram127 : Tree 12 := .close 28 0x7632327121307385326552737653758185baa871b57185713270a8b7a17575a375a1b78153417031a397a387a187a175b174547197417341
private theorem box27679_2_gram127_checked : box27679_2_gram127.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram123_right = true :=
  Tree.checkToFrom_close_eq box27679_2_gram127_run (by decide +kernel)

def box27679_2_gram123 : Tree 12 := .split 1 0x9143 1 7 (-47933401066804) box27679_2_gram124 box27679_2_gram127
private theorem box27679_2_gram123_checked : box27679_2_gram123.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram122_left = true :=
  Tree.checkToFrom_split_eq box27679_2_gram123_run box27679_2_gram123_left_eq box27679_2_gram123_right_eq box27679_2_gram124_checked box27679_2_gram127_checked

private def box27679_2_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram122_right.bind (run row27679Orientation.signs 2 0x73414031))).map Grid.toRows)
private def box27679_2_gram128_run0 : Option (Grid 12) := box27679_2_gram128_run0Rows.map Grid.ofRows
private theorem box27679_2_gram128_run0_eq : (box27679_2_gram122_right.bind (run row27679Orientation.signs 2 0x73414031)) = box27679_2_gram128_run0 := by decide +kernel

private theorem box27679_2_gram128_run : box27679_2_gram122_right.bind (run row27679Orientation.signs 2 0x73414031) = box27679_2_gram128_run0 :=
  box27679_2_gram128_run0_eq

private def box27679_2_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram128_run0 0 0 1 7 (-47933401066804) false).map Grid.toRows)
private def box27679_2_gram128_left : Option (Grid 12) := box27679_2_gram128_leftRows.map Grid.ofRows
private theorem box27679_2_gram128_left_eq : splitChild? row27679Orientation.signs box27679_2_gram128_run0 0 0 1 7 (-47933401066804) false = box27679_2_gram128_left := by decide +kernel

private def box27679_2_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram128_run0 0 0 1 7 (-47933401066804) true).map Grid.toRows)
private def box27679_2_gram128_right : Option (Grid 12) := box27679_2_gram128_rightRows.map Grid.ofRows
private theorem box27679_2_gram128_right_eq : splitChild? row27679Orientation.signs box27679_2_gram128_run0 0 0 1 7 (-47933401066804) true = box27679_2_gram128_right := by decide +kernel

private def box27679_2_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram128_left.bind (run row27679Orientation.signs 32 0x71a57532a1875263a871a851534185a775a3756385715471a371a3415341a17575a37563a47154718541a3415341a17575a1a4715471a1757563763253413270a18776535471734170417031))).map Grid.toRows)
private def box27679_2_gram129_run0 : Option (Grid 12) := box27679_2_gram129_run0Rows.map Grid.ofRows
private theorem box27679_2_gram129_run0_eq : (box27679_2_gram128_left.bind (run row27679Orientation.signs 32 0x71a57532a1875263a871a851534185a775a3756385715471a371a3415341a17575a37563a47154718541a3415341a17575a1a4715471a1757563763253413270a18776535471734170417031)) = box27679_2_gram129_run0 := by decide +kernel

private def box27679_2_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram129_run0.bind (run row27679Orientation.signs 6 0x71a57532a1875263a871a851))).map Grid.toRows)
private def box27679_2_gram129_run32 : Option (Grid 12) := box27679_2_gram129_run32Rows.map Grid.ofRows
private theorem box27679_2_gram129_run32_eq : (box27679_2_gram129_run0.bind (run row27679Orientation.signs 6 0x71a57532a1875263a871a851)) = box27679_2_gram129_run32 := by decide +kernel

private theorem box27679_2_gram129_run : box27679_2_gram128_left.bind (run row27679Orientation.signs 38 0x71a57532a1875263a871a851534185a775a3756385715471a371a3415341a17575a37563a47154718541a3415341a17575a1a4715471a1757563763253413270a18776535471734170417031) = box27679_2_gram129_run32 :=
  run_from_eq row27679Orientation.signs 32 6 0x71a57532a1875263a871a851534185a775a3756385715471a371a3415341a17575a37563a47154718541a3415341a17575a1a4715471a1757563763253413270a18776535471734170417031 box27679_2_gram129_run0_eq (box27679_2_gram129_run32_eq)

def box27679_2_gram129 : Tree 12 := .close 38 0x71a57532a1875263a871a851534185a775a3756385715471a371a3415341a17575a37563a47154718541a3415341a17575a1a4715471a1757563763253413270a18776535471734170417031
private theorem box27679_2_gram129_checked : box27679_2_gram129.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram128_left = true :=
  Tree.checkToFrom_close_eq box27679_2_gram129_run (by decide +kernel)

private def box27679_2_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram128_right.bind (run row27679Orientation.signs 23 0xa17575a375637632a371a34153413210a187a1752173765375a1a4713270a8b7a187a175b7815471734170417031))).map Grid.toRows)
private def box27679_2_gram130_run0 : Option (Grid 12) := box27679_2_gram130_run0Rows.map Grid.ofRows
private theorem box27679_2_gram130_run0_eq : (box27679_2_gram128_right.bind (run row27679Orientation.signs 23 0xa17575a375637632a371a34153413210a187a1752173765375a1a4713270a8b7a187a175b7815471734170417031)) = box27679_2_gram130_run0 := by decide +kernel

private theorem box27679_2_gram130_run : box27679_2_gram128_right.bind (run row27679Orientation.signs 23 0xa17575a375637632a371a34153413210a187a1752173765375a1a4713270a8b7a187a175b7815471734170417031) = box27679_2_gram130_run0 :=
  box27679_2_gram130_run0_eq

def box27679_2_gram130 : Tree 12 := .close 23 0xa17575a375637632a371a34153413210a187a1752173765375a1a4713270a8b7a187a175b7815471734170417031
private theorem box27679_2_gram130_checked : box27679_2_gram130.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram128_right = true :=
  Tree.checkToFrom_close_eq box27679_2_gram130_run (by decide +kernel)

def box27679_2_gram128 : Tree 12 := .split 2 0x73414031 1 7 (-47933401066804) box27679_2_gram129 box27679_2_gram130
private theorem box27679_2_gram128_checked : box27679_2_gram128.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram122_right = true :=
  Tree.checkToFrom_split_eq box27679_2_gram128_run box27679_2_gram128_left_eq box27679_2_gram128_right_eq box27679_2_gram129_checked box27679_2_gram130_checked

def box27679_2_gram122 : Tree 12 := .split 3 0xa8b7b781b741 3 4 (143904922822373) box27679_2_gram123 box27679_2_gram128
private theorem box27679_2_gram122_checked : box27679_2_gram122.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram121_left = true :=
  Tree.checkToFrom_split_eq box27679_2_gram122_run box27679_2_gram122_left_eq box27679_2_gram122_right_eq box27679_2_gram123_checked box27679_2_gram128_checked

private def box27679_2_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram121_right.bind (run row27679Orientation.signs 32 0x312021873265528382718230213085ba32a6b583b573a65375a1a341803185baa3b8a487a187b3848043a871a4718471b54185415341a8b7a187a8b4b174a1748174b781a4715471b7417341))).map Grid.toRows)
private def box27679_2_gram131_run0 : Option (Grid 12) := box27679_2_gram131_run0Rows.map Grid.ofRows
private theorem box27679_2_gram131_run0_eq : (box27679_2_gram121_right.bind (run row27679Orientation.signs 32 0x312021873265528382718230213085ba32a6b583b573a65375a1a341803185baa3b8a487a187b3848043a871a4718471b54185415341a8b7a187a8b4b174a1748174b781a4715471b7417341)) = box27679_2_gram131_run0 := by decide +kernel

private def box27679_2_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram131_run0.bind (run row27679Orientation.signs 6 0x312021873265528382718230))).map Grid.toRows)
private def box27679_2_gram131_run32 : Option (Grid 12) := box27679_2_gram131_run32Rows.map Grid.ofRows
private theorem box27679_2_gram131_run32_eq : (box27679_2_gram131_run0.bind (run row27679Orientation.signs 6 0x312021873265528382718230)) = box27679_2_gram131_run32 := by decide +kernel

private theorem box27679_2_gram131_run : box27679_2_gram121_right.bind (run row27679Orientation.signs 38 0x312021873265528382718230213085ba32a6b583b573a65375a1a341803185baa3b8a487a187b3848043a871a4718471b54185415341a8b7a187a8b4b174a1748174b781a4715471b7417341) = box27679_2_gram131_run32 :=
  run_from_eq row27679Orientation.signs 32 6 0x312021873265528382718230213085ba32a6b583b573a65375a1a341803185baa3b8a487a187b3848043a871a4718471b54185415341a8b7a187a8b4b174a1748174b781a4715471b7417341 box27679_2_gram131_run0_eq (box27679_2_gram131_run32_eq)

def box27679_2_gram131 : Tree 12 := .close 38 0x312021873265528382718230213085ba32a6b583b573a65375a1a341803185baa3b8a487a187b3848043a871a4718471b54185415341a8b7a187a8b4b174a1748174b781a4715471b7417341
private theorem box27679_2_gram131_checked : box27679_2_gram131.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram121_right = true :=
  Tree.checkToFrom_close_eq box27679_2_gram131_run (by decide +kernel)

def box27679_2_gram121 : Tree 12 := .split 4 0xb184b19391434031 1 7 (-37206777352498) box27679_2_gram122 box27679_2_gram131
private theorem box27679_2_gram121_checked : box27679_2_gram121.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram120_left = true :=
  Tree.checkToFrom_split_eq box27679_2_gram121_run box27679_2_gram121_left_eq box27679_2_gram121_right_eq box27679_2_gram122_checked box27679_2_gram131_checked

private def box27679_2_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram120_right.bind (run row27679Orientation.signs 9 0x70323270703232707031b184b19391437341))).map Grid.toRows)
private def box27679_2_gram132_run0 : Option (Grid 12) := box27679_2_gram132_run0Rows.map Grid.ofRows
private theorem box27679_2_gram132_run0_eq : (box27679_2_gram120_right.bind (run row27679Orientation.signs 9 0x70323270703232707031b184b19391437341)) = box27679_2_gram132_run0 := by decide +kernel

private theorem box27679_2_gram132_run : box27679_2_gram120_right.bind (run row27679Orientation.signs 9 0x70323270703232707031b184b19391437341) = box27679_2_gram132_run0 :=
  box27679_2_gram132_run0_eq

private def box27679_2_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram132_run0 0 0 1 7 (-37206777352498) false).map Grid.toRows)
private def box27679_2_gram132_left : Option (Grid 12) := box27679_2_gram132_leftRows.map Grid.ofRows
private theorem box27679_2_gram132_left_eq : splitChild? row27679Orientation.signs box27679_2_gram132_run0 0 0 1 7 (-37206777352498) false = box27679_2_gram132_left := by decide +kernel

private def box27679_2_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram132_run0 0 0 1 7 (-37206777352498) true).map Grid.toRows)
private def box27679_2_gram132_right : Option (Grid 12) := box27679_2_gram132_rightRows.map Grid.ofRows
private theorem box27679_2_gram132_right_eq : splitChild? row27679Orientation.signs box27679_2_gram132_run0 0 0 1 7 (-37206777352498) true = box27679_2_gram132_right := by decide +kernel

private def box27679_2_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram132_left.bind (run row27679Orientation.signs 16 0x71a5a175756376323210a187217321303210a8b72173b781b741734132702130))).map Grid.toRows)
private def box27679_2_gram133_run0 : Option (Grid 12) := box27679_2_gram133_run0Rows.map Grid.ofRows
private theorem box27679_2_gram133_run0_eq : (box27679_2_gram132_left.bind (run row27679Orientation.signs 16 0x71a5a175756376323210a187217321303210a8b72173b781b741734132702130)) = box27679_2_gram133_run0 := by decide +kernel

private theorem box27679_2_gram133_run : box27679_2_gram132_left.bind (run row27679Orientation.signs 16 0x71a5a175756376323210a187217321303210a8b72173b781b741734132702130) = box27679_2_gram133_run0 :=
  box27679_2_gram133_run0_eq

def box27679_2_gram133 : Tree 12 := .close 16 0x71a5a175756376323210a187217321303210a8b72173b781b741734132702130
private theorem box27679_2_gram133_checked : box27679_2_gram133.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram132_left = true :=
  Tree.checkToFrom_close_eq box27679_2_gram133_run (by decide +kernel)

private def box27679_2_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram132_right.bind (run row27679Orientation.signs 28 0xa763a653a38276327381a371827132717341534121303210a3b8a1b8a8b7b384b184a1747183827381732173b781847154714371b7417341))).map Grid.toRows)
private def box27679_2_gram134_run0 : Option (Grid 12) := box27679_2_gram134_run0Rows.map Grid.ofRows
private theorem box27679_2_gram134_run0_eq : (box27679_2_gram132_right.bind (run row27679Orientation.signs 28 0xa763a653a38276327381a371827132717341534121303210a3b8a1b8a8b7b384b184a1747183827381732173b781847154714371b7417341)) = box27679_2_gram134_run0 := by decide +kernel

private theorem box27679_2_gram134_run : box27679_2_gram132_right.bind (run row27679Orientation.signs 28 0xa763a653a38276327381a371827132717341534121303210a3b8a1b8a8b7b384b184a1747183827381732173b781847154714371b7417341) = box27679_2_gram134_run0 :=
  box27679_2_gram134_run0_eq

def box27679_2_gram134 : Tree 12 := .close 28 0xa763a653a38276327381a371827132717341534121303210a3b8a1b8a8b7b384b184a1747183827381732173b781847154714371b7417341
private theorem box27679_2_gram134_checked : box27679_2_gram134.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram132_right = true :=
  Tree.checkToFrom_close_eq box27679_2_gram134_run (by decide +kernel)

def box27679_2_gram132 : Tree 12 := .split 9 0x70323270703232707031b184b19391437341 1 7 (-37206777352498) box27679_2_gram133 box27679_2_gram134
private theorem box27679_2_gram132_checked : box27679_2_gram132.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram120_right = true :=
  Tree.checkToFrom_split_eq box27679_2_gram132_run box27679_2_gram132_left_eq box27679_2_gram132_right_eq box27679_2_gram133_checked box27679_2_gram134_checked

def box27679_2_gram120 : Tree 12 := .split 0 0x0 3 4 (164235345501353) box27679_2_gram121 box27679_2_gram132
theorem box27679_2_gram120_checked : box27679_2_gram120.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram68_right = true :=
  Tree.checkToFrom_split_eq box27679_2_gram120_run box27679_2_gram120_left_eq box27679_2_gram120_right_eq box27679_2_gram121_checked box27679_2_gram132_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
