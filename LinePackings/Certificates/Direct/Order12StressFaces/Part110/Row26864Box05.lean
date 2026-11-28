module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26864Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26864Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26864 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26864_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26864Pattern row26864Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box26864_5_start : Option (Grid 12) := box26864_5_startRows.map Grid.ofRows
private theorem box26864_5_start_eq : (some (angleStart row26864Pattern row26864Cuts (205635062673177, 206004498580110))) = box26864_5_start := by decide +kernel

private def box26864_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_5_start.bind (run row26864Orientation.signs 13 0x8230321021303210213032102130321074a9a184904380438041))).map Grid.toRows)
private def box26864_5_gram0_run0 : Option (Grid 12) := box26864_5_gram0_run0Rows.map Grid.ofRows
private theorem box26864_5_gram0_run0_eq : (box26864_5_start.bind (run row26864Orientation.signs 13 0x8230321021303210213032102130321074a9a184904380438041)) = box26864_5_gram0_run0 := by decide +kernel

private theorem box26864_5_gram0_run : box26864_5_start.bind (run row26864Orientation.signs 13 0x8230321021303210213032102130321074a9a184904380438041) = box26864_5_gram0_run0 :=
  box26864_5_gram0_run0_eq

private def box26864_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_5_gram0_run0 0 0 1 7 (-38842081165296) false).map Grid.toRows)
private def box26864_5_gram0_left : Option (Grid 12) := box26864_5_gram0_leftRows.map Grid.ofRows
private theorem box26864_5_gram0_left_eq : splitChild? row26864Orientation.signs box26864_5_gram0_run0 0 0 1 7 (-38842081165296) false = box26864_5_gram0_left := by decide +kernel

private def box26864_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_5_gram0_run0 0 0 1 7 (-38842081165296) true).map Grid.toRows)
private def box26864_5_gram0_right : Option (Grid 12) := box26864_5_gram0_rightRows.map Grid.ofRows
private theorem box26864_5_gram0_right_eq : splitChild? row26864Orientation.signs box26864_5_gram0_run0 0 0 1 7 (-38842081165296) true = box26864_5_gram0_right := by decide +kernel

private def box26864_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_5_gram0_left.bind (run row26864Orientation.signs 2 0x87407081))).map Grid.toRows)
private def box26864_5_gram1_run0 : Option (Grid 12) := box26864_5_gram1_run0Rows.map Grid.ofRows
private theorem box26864_5_gram1_run0_eq : (box26864_5_gram0_left.bind (run row26864Orientation.signs 2 0x87407081)) = box26864_5_gram1_run0 := by decide +kernel

private theorem box26864_5_gram1_run : box26864_5_gram0_left.bind (run row26864Orientation.signs 2 0x87407081) = box26864_5_gram1_run0 :=
  box26864_5_gram1_run0_eq

private def box26864_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_5_gram1_run0 0 0 1 10 (104271133122323) false).map Grid.toRows)
private def box26864_5_gram1_left : Option (Grid 12) := box26864_5_gram1_leftRows.map Grid.ofRows
private theorem box26864_5_gram1_left_eq : splitChild? row26864Orientation.signs box26864_5_gram1_run0 0 0 1 10 (104271133122323) false = box26864_5_gram1_left := by decide +kernel

private def box26864_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_5_gram1_run0 0 0 1 10 (104271133122323) true).map Grid.toRows)
private def box26864_5_gram1_right : Option (Grid 12) := box26864_5_gram1_rightRows.map Grid.ofRows
private theorem box26864_5_gram1_right_eq : splitChild? row26864Orientation.signs box26864_5_gram1_run0 0 0 1 10 (104271133122323) true = box26864_5_gram1_right := by decide +kernel

private def box26864_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_5_gram1_left.bind (run row26864Orientation.signs 2 0xa083a341))).map Grid.toRows)
private def box26864_5_gram2_run0 : Option (Grid 12) := box26864_5_gram2_run0Rows.map Grid.ofRows
private theorem box26864_5_gram2_run0_eq : (box26864_5_gram1_left.bind (run row26864Orientation.signs 2 0xa083a341)) = box26864_5_gram2_run0 := by decide +kernel

private theorem box26864_5_gram2_run : box26864_5_gram1_left.bind (run row26864Orientation.signs 2 0xa083a341) = box26864_5_gram2_run0 :=
  box26864_5_gram2_run0_eq

private def box26864_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_5_gram2_run0 0 0 1 7 (-105330516465161) false).map Grid.toRows)
private def box26864_5_gram2_left : Option (Grid 12) := box26864_5_gram2_leftRows.map Grid.ofRows
private theorem box26864_5_gram2_left_eq : splitChild? row26864Orientation.signs box26864_5_gram2_run0 0 0 1 7 (-105330516465161) false = box26864_5_gram2_left := by decide +kernel

private def box26864_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_5_gram2_run0 0 0 1 7 (-105330516465161) true).map Grid.toRows)
private def box26864_5_gram2_right : Option (Grid 12) := box26864_5_gram2_rightRows.map Grid.ofRows
private theorem box26864_5_gram2_right_eq : splitChild? row26864Orientation.signs box26864_5_gram2_run0 0 0 1 7 (-105330516465161) true = box26864_5_gram2_right := by decide +kernel

private def box26864_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_5_gram2_left.bind (run row26864Orientation.signs 6 0x321071802180827090727081))).map Grid.toRows)
private def box26864_5_gram3_run0 : Option (Grid 12) := box26864_5_gram3_run0Rows.map Grid.ofRows
private theorem box26864_5_gram3_run0_eq : (box26864_5_gram2_left.bind (run row26864Orientation.signs 6 0x321071802180827090727081)) = box26864_5_gram3_run0 := by decide +kernel

private theorem box26864_5_gram3_run : box26864_5_gram2_left.bind (run row26864Orientation.signs 6 0x321071802180827090727081) = box26864_5_gram3_run0 :=
  box26864_5_gram3_run0_eq

private def box26864_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_5_gram3_run0 0 0 1 10 (61627343680004) false).map Grid.toRows)
private def box26864_5_gram3_left : Option (Grid 12) := box26864_5_gram3_leftRows.map Grid.ofRows
private theorem box26864_5_gram3_left_eq : splitChild? row26864Orientation.signs box26864_5_gram3_run0 0 0 1 10 (61627343680004) false = box26864_5_gram3_left := by decide +kernel

private def box26864_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_5_gram3_run0 0 0 1 10 (61627343680004) true).map Grid.toRows)
private def box26864_5_gram3_right : Option (Grid 12) := box26864_5_gram3_rightRows.map Grid.ofRows
private theorem box26864_5_gram3_right_eq : splitChild? row26864Orientation.signs box26864_5_gram3_run0 0 0 1 10 (61627343680004) true = box26864_5_gram3_right := by decide +kernel

private def box26864_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_5_gram3_left.bind (run row26864Orientation.signs 10 0x70947084907487a074a07490a48090a7a081a041))).map Grid.toRows)
private def box26864_5_gram4_run0 : Option (Grid 12) := box26864_5_gram4_run0Rows.map Grid.ofRows
private theorem box26864_5_gram4_run0_eq : (box26864_5_gram3_left.bind (run row26864Orientation.signs 10 0x70947084907487a074a07490a48090a7a081a041)) = box26864_5_gram4_run0 := by decide +kernel

private theorem box26864_5_gram4_run : box26864_5_gram3_left.bind (run row26864Orientation.signs 10 0x70947084907487a074a07490a48090a7a081a041) = box26864_5_gram4_run0 :=
  box26864_5_gram4_run0_eq

def box26864_5_gram4 : Tree 12 := .close 10 0x70947084907487a074a07490a48090a7a081a041
private theorem box26864_5_gram4_checked : box26864_5_gram4.checkToFrom row26864Orientation.signs (fun _ => false) box26864_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box26864_5_gram4_run (by decide +kernel)

private def box26864_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_5_gram3_right.bind (run row26864Orientation.signs 32 0x329792b69384b95373819281987082709840734074a995a491a490a470a4a97454a1734187a074a0a480b21074a9b0a8b1a598a4a97474a1ba81a481a081a051))).map Grid.toRows)
private def box26864_5_gram5_run0 : Option (Grid 12) := box26864_5_gram5_run0Rows.map Grid.ofRows
private theorem box26864_5_gram5_run0_eq : (box26864_5_gram3_right.bind (run row26864Orientation.signs 32 0x329792b69384b95373819281987082709840734074a995a491a490a470a4a97454a1734187a074a0a480b21074a9b0a8b1a598a4a97474a1ba81a481a081a051)) = box26864_5_gram5_run0 := by decide +kernel

private theorem box26864_5_gram5_run : box26864_5_gram3_right.bind (run row26864Orientation.signs 32 0x329792b69384b95373819281987082709840734074a995a491a490a470a4a97454a1734187a074a0a480b21074a9b0a8b1a598a4a97474a1ba81a481a081a051) = box26864_5_gram5_run0 :=
  box26864_5_gram5_run0_eq

def box26864_5_gram5 : Tree 12 := .close 32 0x329792b69384b95373819281987082709840734074a995a491a490a470a4a97454a1734187a074a0a480b21074a9b0a8b1a598a4a97474a1ba81a481a081a051
private theorem box26864_5_gram5_checked : box26864_5_gram5.checkToFrom row26864Orientation.signs (fun _ => false) box26864_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box26864_5_gram5_run (by decide +kernel)

def box26864_5_gram3 : Tree 12 := .split 6 0x321071802180827090727081 1 10 (61627343680004) box26864_5_gram4 box26864_5_gram5
private theorem box26864_5_gram3_checked : box26864_5_gram3.checkToFrom row26864Orientation.signs (fun _ => false) box26864_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box26864_5_gram3_run box26864_5_gram3_left_eq box26864_5_gram3_right_eq box26864_5_gram4_checked box26864_5_gram5_checked

private theorem box26864_5_gram6_run : box26864_5_gram2_right.bind (run row26864Orientation.signs 0 0x0) = box26864_5_gram2_right :=
  run_from_zero row26864Orientation.signs 0 box26864_5_gram2_right

private def box26864_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_5_gram2_right 0 0 1 10 (61627343680004) false).map Grid.toRows)
private def box26864_5_gram6_left : Option (Grid 12) := box26864_5_gram6_leftRows.map Grid.ofRows
private theorem box26864_5_gram6_left_eq : splitChild? row26864Orientation.signs box26864_5_gram2_right 0 0 1 10 (61627343680004) false = box26864_5_gram6_left := by decide +kernel

private def box26864_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_5_gram2_right 0 0 1 10 (61627343680004) true).map Grid.toRows)
private def box26864_5_gram6_right : Option (Grid 12) := box26864_5_gram6_rightRows.map Grid.ofRows
private theorem box26864_5_gram6_right_eq : splitChild? row26864Orientation.signs box26864_5_gram2_right 0 0 1 10 (61627343680004) true = box26864_5_gram6_right := by decide +kernel

private def box26864_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_5_gram6_left.bind (run row26864Orientation.signs 26 0x70949084907292a1a971987074a9a28790a490849174a97174802180827074a998a4a97491747081a480748087a182a1a081a041))).map Grid.toRows)
private def box26864_5_gram7_run0 : Option (Grid 12) := box26864_5_gram7_run0Rows.map Grid.ofRows
private theorem box26864_5_gram7_run0_eq : (box26864_5_gram6_left.bind (run row26864Orientation.signs 26 0x70949084907292a1a971987074a9a28790a490849174a97174802180827074a998a4a97491747081a480748087a182a1a081a041)) = box26864_5_gram7_run0 := by decide +kernel

private theorem box26864_5_gram7_run : box26864_5_gram6_left.bind (run row26864Orientation.signs 26 0x70949084907292a1a971987074a9a28790a490849174a97174802180827074a998a4a97491747081a480748087a182a1a081a041) = box26864_5_gram7_run0 :=
  box26864_5_gram7_run0_eq

def box26864_5_gram7 : Tree 12 := .close 26 0x70949084907292a1a971987074a9a28790a490849174a97174802180827074a998a4a97491747081a480748087a182a1a081a041
private theorem box26864_5_gram7_checked : box26864_5_gram7.checkToFrom row26864Orientation.signs (fun _ => false) box26864_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box26864_5_gram7_run (by decide +kernel)

private def box26864_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_5_gram6_right.bind (run row26864Orientation.signs 18 0x218082304210321074a9a28798a491a4a97487a174a187a082a0a480218082a1a081a051))).map Grid.toRows)
private def box26864_5_gram8_run0 : Option (Grid 12) := box26864_5_gram8_run0Rows.map Grid.ofRows
private theorem box26864_5_gram8_run0_eq : (box26864_5_gram6_right.bind (run row26864Orientation.signs 18 0x218082304210321074a9a28798a491a4a97487a174a187a082a0a480218082a1a081a051)) = box26864_5_gram8_run0 := by decide +kernel

private theorem box26864_5_gram8_run : box26864_5_gram6_right.bind (run row26864Orientation.signs 18 0x218082304210321074a9a28798a491a4a97487a174a187a082a0a480218082a1a081a051) = box26864_5_gram8_run0 :=
  box26864_5_gram8_run0_eq

private def box26864_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_5_gram8_run0 0 0 1 7 (-72086298815229) false).map Grid.toRows)
private def box26864_5_gram8_left : Option (Grid 12) := box26864_5_gram8_leftRows.map Grid.ofRows
private theorem box26864_5_gram8_left_eq : splitChild? row26864Orientation.signs box26864_5_gram8_run0 0 0 1 7 (-72086298815229) false = box26864_5_gram8_left := by decide +kernel

private def box26864_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_5_gram8_run0 0 0 1 7 (-72086298815229) true).map Grid.toRows)
private def box26864_5_gram8_right : Option (Grid 12) := box26864_5_gram8_rightRows.map Grid.ofRows
private theorem box26864_5_gram8_right_eq : splitChild? row26864Orientation.signs box26864_5_gram8_run0 0 0 1 7 (-72086298815229) true = box26864_5_gram8_right := by decide +kernel

private def box26864_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_5_gram8_left.bind (run row26864Orientation.signs 15 0x709490849072748192817081987074a990a4a9749174907287a174a17081))).map Grid.toRows)
private def box26864_5_gram9_run0 : Option (Grid 12) := box26864_5_gram9_run0Rows.map Grid.ofRows
private theorem box26864_5_gram9_run0_eq : (box26864_5_gram8_left.bind (run row26864Orientation.signs 15 0x709490849072748192817081987074a990a4a9749174907287a174a17081)) = box26864_5_gram9_run0 := by decide +kernel

private theorem box26864_5_gram9_run : box26864_5_gram8_left.bind (run row26864Orientation.signs 15 0x709490849072748192817081987074a990a4a9749174907287a174a17081) = box26864_5_gram9_run0 :=
  box26864_5_gram9_run0_eq

def box26864_5_gram9 : Tree 12 := .close 15 0x709490849072748192817081987074a990a4a9749174907287a174a17081
private theorem box26864_5_gram9_checked : box26864_5_gram9.checkToFrom row26864Orientation.signs (fun _ => false) box26864_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box26864_5_gram9_run (by decide +kernel)

private def box26864_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_5_gram8_right.bind (run row26864Orientation.signs 17 0xa072a042a2808240429792a174817081a971a27142a02180917487a17481a2718271))).map Grid.toRows)
private def box26864_5_gram10_run0 : Option (Grid 12) := box26864_5_gram10_run0Rows.map Grid.ofRows
private theorem box26864_5_gram10_run0_eq : (box26864_5_gram8_right.bind (run row26864Orientation.signs 17 0xa072a042a2808240429792a174817081a971a27142a02180917487a17481a2718271)) = box26864_5_gram10_run0 := by decide +kernel

private theorem box26864_5_gram10_run : box26864_5_gram8_right.bind (run row26864Orientation.signs 17 0xa072a042a2808240429792a174817081a971a27142a02180917487a17481a2718271) = box26864_5_gram10_run0 :=
  box26864_5_gram10_run0_eq

def box26864_5_gram10 : Tree 12 := .close 17 0xa072a042a2808240429792a174817081a971a27142a02180917487a17481a2718271
private theorem box26864_5_gram10_checked : box26864_5_gram10.checkToFrom row26864Orientation.signs (fun _ => false) box26864_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box26864_5_gram10_run (by decide +kernel)

def box26864_5_gram8 : Tree 12 := .split 18 0x218082304210321074a9a28798a491a4a97487a174a187a082a0a480218082a1a081a051 1 7 (-72086298815229) box26864_5_gram9 box26864_5_gram10
private theorem box26864_5_gram8_checked : box26864_5_gram8.checkToFrom row26864Orientation.signs (fun _ => false) box26864_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box26864_5_gram8_run box26864_5_gram8_left_eq box26864_5_gram8_right_eq box26864_5_gram9_checked box26864_5_gram10_checked

def box26864_5_gram6 : Tree 12 := .split 0 0x0 1 10 (61627343680004) box26864_5_gram7 box26864_5_gram8
private theorem box26864_5_gram6_checked : box26864_5_gram6.checkToFrom row26864Orientation.signs (fun _ => false) box26864_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box26864_5_gram6_run box26864_5_gram6_left_eq box26864_5_gram6_right_eq box26864_5_gram7_checked box26864_5_gram8_checked

def box26864_5_gram2 : Tree 12 := .split 2 0xa083a341 1 7 (-105330516465161) box26864_5_gram3 box26864_5_gram6
private theorem box26864_5_gram2_checked : box26864_5_gram2.checkToFrom row26864Orientation.signs (fun _ => false) box26864_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box26864_5_gram2_run box26864_5_gram2_left_eq box26864_5_gram2_right_eq box26864_5_gram3_checked box26864_5_gram6_checked

private def box26864_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_5_gram1_right.bind (run row26864Orientation.signs 32 0x9832328132519241982192802180825042508540824052405210429792b698b450a4b984a05454a382b154a150a1b481a381b281b431423182a032a0218074a942a8b1a591a490a450a4a384a184a084a97454a182a1ba81a451a041))).map Grid.toRows)
private def box26864_5_gram11_run0 : Option (Grid 12) := box26864_5_gram11_run0Rows.map Grid.ofRows
private theorem box26864_5_gram11_run0_eq : (box26864_5_gram1_right.bind (run row26864Orientation.signs 32 0x9832328132519241982192802180825042508540824052405210429792b698b450a4b984a05454a382b154a150a1b481a381b281b431423182a032a0218074a942a8b1a591a490a450a4a384a184a084a97454a182a1ba81a451a041)) = box26864_5_gram11_run0 := by decide +kernel

private def box26864_5_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_5_gram11_run0.bind (run row26864Orientation.signs 14 0x98323281325192419821928021808250425085408240524052104297))).map Grid.toRows)
private def box26864_5_gram11_run32 : Option (Grid 12) := box26864_5_gram11_run32Rows.map Grid.ofRows
private theorem box26864_5_gram11_run32_eq : (box26864_5_gram11_run0.bind (run row26864Orientation.signs 14 0x98323281325192419821928021808250425085408240524052104297)) = box26864_5_gram11_run32 := by decide +kernel

private theorem box26864_5_gram11_run : box26864_5_gram1_right.bind (run row26864Orientation.signs 46 0x9832328132519241982192802180825042508540824052405210429792b698b450a4b984a05454a382b154a150a1b481a381b281b431423182a032a0218074a942a8b1a591a490a450a4a384a184a084a97454a182a1ba81a451a041) = box26864_5_gram11_run32 :=
  run_from_eq row26864Orientation.signs 32 14 0x9832328132519241982192802180825042508540824052405210429792b698b450a4b984a05454a382b154a150a1b481a381b281b431423182a032a0218074a942a8b1a591a490a450a4a384a184a084a97454a182a1ba81a451a041 box26864_5_gram11_run0_eq (box26864_5_gram11_run32_eq)

def box26864_5_gram11 : Tree 12 := .close 46 0x9832328132519241982192802180825042508540824052405210429792b698b450a4b984a05454a382b154a150a1b481a381b281b431423182a032a0218074a942a8b1a591a490a450a4a384a184a084a97454a182a1ba81a451a041
private theorem box26864_5_gram11_checked : box26864_5_gram11.checkToFrom row26864Orientation.signs (fun _ => false) box26864_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box26864_5_gram11_run (by decide +kernel)

def box26864_5_gram1 : Tree 12 := .split 2 0x87407081 1 10 (104271133122323) box26864_5_gram2 box26864_5_gram11
private theorem box26864_5_gram1_checked : box26864_5_gram1.checkToFrom row26864Orientation.signs (fun _ => false) box26864_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box26864_5_gram1_run box26864_5_gram1_left_eq box26864_5_gram1_right_eq box26864_5_gram2_checked box26864_5_gram11_checked

private def box26864_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_5_gram0_right.bind (run row26864Orientation.signs 1 0x71a4))).map Grid.toRows)
private def box26864_5_gram12_run0 : Option (Grid 12) := box26864_5_gram12_run0Rows.map Grid.ofRows
private theorem box26864_5_gram12_run0_eq : (box26864_5_gram0_right.bind (run row26864Orientation.signs 1 0x71a4)) = box26864_5_gram12_run0 := by decide +kernel

private theorem box26864_5_gram12_run : box26864_5_gram0_right.bind (run row26864Orientation.signs 1 0x71a4) = box26864_5_gram12_run0 :=
  box26864_5_gram12_run0_eq

private def box26864_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_5_gram12_run0 0 0 1 7 (27612011740094) false).map Grid.toRows)
private def box26864_5_gram12_left : Option (Grid 12) := box26864_5_gram12_leftRows.map Grid.ofRows
private theorem box26864_5_gram12_left_eq : splitChild? row26864Orientation.signs box26864_5_gram12_run0 0 0 1 7 (27612011740094) false = box26864_5_gram12_left := by decide +kernel

private def box26864_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_5_gram12_run0 0 0 1 7 (27612011740094) true).map Grid.toRows)
private def box26864_5_gram12_right : Option (Grid 12) := box26864_5_gram12_rightRows.map Grid.ofRows
private theorem box26864_5_gram12_right_eq : splitChild? row26864Orientation.signs box26864_5_gram12_run0 0 0 1 7 (27612011740094) true = box26864_5_gram12_right := by decide +kernel

private def box26864_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_5_gram12_left.bind (run row26864Orientation.signs 5 0xa0727081874070818740))).map Grid.toRows)
private def box26864_5_gram13_run0 : Option (Grid 12) := box26864_5_gram13_run0Rows.map Grid.ofRows
private theorem box26864_5_gram13_run0_eq : (box26864_5_gram12_left.bind (run row26864Orientation.signs 5 0xa0727081874070818740)) = box26864_5_gram13_run0 := by decide +kernel

private theorem box26864_5_gram13_run : box26864_5_gram12_left.bind (run row26864Orientation.signs 5 0xa0727081874070818740) = box26864_5_gram13_run0 :=
  box26864_5_gram13_run0_eq

private def box26864_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_5_gram13_run0 0 0 1 10 (79444379294815) false).map Grid.toRows)
private def box26864_5_gram13_left : Option (Grid 12) := box26864_5_gram13_leftRows.map Grid.ofRows
private theorem box26864_5_gram13_left_eq : splitChild? row26864Orientation.signs box26864_5_gram13_run0 0 0 1 10 (79444379294815) false = box26864_5_gram13_left := by decide +kernel

private def box26864_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_5_gram13_run0 0 0 1 10 (79444379294815) true).map Grid.toRows)
private def box26864_5_gram13_right : Option (Grid 12) := box26864_5_gram13_rightRows.map Grid.ofRows
private theorem box26864_5_gram13_right_eq : splitChild? row26864Orientation.signs box26864_5_gram13_run0 0 0 1 10 (79444379294815) true = box26864_5_gram13_right := by decide +kernel

private def box26864_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_5_gram13_left.bind (run row26864Orientation.signs 7 0xa28742836072708187a182a1a081))).map Grid.toRows)
private def box26864_5_gram14_run0 : Option (Grid 12) := box26864_5_gram14_run0Rows.map Grid.ofRows
private theorem box26864_5_gram14_run0_eq : (box26864_5_gram13_left.bind (run row26864Orientation.signs 7 0xa28742836072708187a182a1a081)) = box26864_5_gram14_run0 := by decide +kernel

private theorem box26864_5_gram14_run : box26864_5_gram13_left.bind (run row26864Orientation.signs 7 0xa28742836072708187a182a1a081) = box26864_5_gram14_run0 :=
  box26864_5_gram14_run0_eq

private def box26864_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_5_gram14_run0 0 0 1 7 (-5615034712601) false).map Grid.toRows)
private def box26864_5_gram14_left : Option (Grid 12) := box26864_5_gram14_leftRows.map Grid.ofRows
private theorem box26864_5_gram14_left_eq : splitChild? row26864Orientation.signs box26864_5_gram14_run0 0 0 1 7 (-5615034712601) false = box26864_5_gram14_left := by decide +kernel

private def box26864_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_5_gram14_run0 0 0 1 7 (-5615034712601) true).map Grid.toRows)
private def box26864_5_gram14_right : Option (Grid 12) := box26864_5_gram14_rightRows.map Grid.ofRows
private theorem box26864_5_gram14_right_eq : splitChild? row26864Orientation.signs box26864_5_gram14_run0 0 0 1 7 (-5615034712601) true = box26864_5_gram14_right := by decide +kernel

private def box26864_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_5_gram14_left.bind (run row26864Orientation.signs 19 0xa280a2408240429792a1a971a27142a0218082702130a2879174748170813280827087a17081))).map Grid.toRows)
private def box26864_5_gram15_run0 : Option (Grid 12) := box26864_5_gram15_run0Rows.map Grid.ofRows
private theorem box26864_5_gram15_run0_eq : (box26864_5_gram14_left.bind (run row26864Orientation.signs 19 0xa280a2408240429792a1a971a27142a0218082702130a2879174748170813280827087a17081)) = box26864_5_gram15_run0 := by decide +kernel

private theorem box26864_5_gram15_run : box26864_5_gram14_left.bind (run row26864Orientation.signs 19 0xa280a2408240429792a1a971a27142a0218082702130a2879174748170813280827087a17081) = box26864_5_gram15_run0 :=
  box26864_5_gram15_run0_eq

def box26864_5_gram15 : Tree 12 := .close 19 0xa280a2408240429792a1a971a27142a0218082702130a2879174748170813280827087a17081
private theorem box26864_5_gram15_checked : box26864_5_gram15.checkToFrom row26864Orientation.signs (fun _ => false) box26864_5_gram14_left = true :=
  Tree.checkToFrom_close_eq box26864_5_gram15_run (by decide +kernel)

private def box26864_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_5_gram14_right.bind (run row26864Orientation.signs 32 0xa972a980a280928098409820a2978296a072907290817081a271927198418690a98092802180984091408296907287a192a19081a971a271984182a0a980a1809180218098409174a072907292a17481a971a271827190312180827082a7917487a174817081))).map Grid.toRows)
private def box26864_5_gram16_run0 : Option (Grid 12) := box26864_5_gram16_run0Rows.map Grid.ofRows
private theorem box26864_5_gram16_run0_eq : (box26864_5_gram14_right.bind (run row26864Orientation.signs 32 0xa972a980a280928098409820a2978296a072907290817081a271927198418690a98092802180984091408296907287a192a19081a971a271984182a0a980a1809180218098409174a072907292a17481a971a271827190312180827082a7917487a174817081)) = box26864_5_gram16_run0 := by decide +kernel

private def box26864_5_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_5_gram16_run0.bind (run row26864Orientation.signs 19 0xa972a980a280928098409820a2978296a072907290817081a271927198418690a98092802180))).map Grid.toRows)
private def box26864_5_gram16_run32 : Option (Grid 12) := box26864_5_gram16_run32Rows.map Grid.ofRows
private theorem box26864_5_gram16_run32_eq : (box26864_5_gram16_run0.bind (run row26864Orientation.signs 19 0xa972a980a280928098409820a2978296a072907290817081a271927198418690a98092802180)) = box26864_5_gram16_run32 := by decide +kernel

private theorem box26864_5_gram16_run : box26864_5_gram14_right.bind (run row26864Orientation.signs 51 0xa972a980a280928098409820a2978296a072907290817081a271927198418690a98092802180984091408296907287a192a19081a971a271984182a0a980a1809180218098409174a072907292a17481a971a271827190312180827082a7917487a174817081) = box26864_5_gram16_run32 :=
  run_from_eq row26864Orientation.signs 32 19 0xa972a980a280928098409820a2978296a072907290817081a271927198418690a98092802180984091408296907287a192a19081a971a271984182a0a980a1809180218098409174a072907292a17481a971a271827190312180827082a7917487a174817081 box26864_5_gram16_run0_eq (box26864_5_gram16_run32_eq)

def box26864_5_gram16 : Tree 12 := .close 51 0xa972a980a280928098409820a2978296a072907290817081a271927198418690a98092802180984091408296907287a192a19081a971a271984182a0a980a1809180218098409174a072907292a17481a971a271827190312180827082a7917487a174817081
private theorem box26864_5_gram16_checked : box26864_5_gram16.checkToFrom row26864Orientation.signs (fun _ => false) box26864_5_gram14_right = true :=
  Tree.checkToFrom_close_eq box26864_5_gram16_run (by decide +kernel)

def box26864_5_gram14 : Tree 12 := .split 7 0xa28742836072708187a182a1a081 1 7 (-5615034712601) box26864_5_gram15 box26864_5_gram16
private theorem box26864_5_gram14_checked : box26864_5_gram14.checkToFrom row26864Orientation.signs (fun _ => false) box26864_5_gram13_left = true :=
  Tree.checkToFrom_split_eq box26864_5_gram14_run box26864_5_gram14_left_eq box26864_5_gram14_right_eq box26864_5_gram15_checked box26864_5_gram16_checked

private def box26864_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_5_gram13_right.bind (run row26864Orientation.signs 32 0x21b8219892b6b29682b1b981b281928182719180218098408740823032109072928170819871827182a021808270874082a7b1a591a4917470a2a07287a174a1ba81a281a0817081a1808740))).map Grid.toRows)
private def box26864_5_gram17_run0 : Option (Grid 12) := box26864_5_gram17_run0Rows.map Grid.ofRows
private theorem box26864_5_gram17_run0_eq : (box26864_5_gram13_right.bind (run row26864Orientation.signs 32 0x21b8219892b6b29682b1b981b281928182719180218098408740823032109072928170819871827182a021808270874082a7b1a591a4917470a2a07287a174a1ba81a281a0817081a1808740)) = box26864_5_gram17_run0 := by decide +kernel

private def box26864_5_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_5_gram17_run0.bind (run row26864Orientation.signs 6 0x21b8219892b6b29682b1b981))).map Grid.toRows)
private def box26864_5_gram17_run32 : Option (Grid 12) := box26864_5_gram17_run32Rows.map Grid.ofRows
private theorem box26864_5_gram17_run32_eq : (box26864_5_gram17_run0.bind (run row26864Orientation.signs 6 0x21b8219892b6b29682b1b981)) = box26864_5_gram17_run32 := by decide +kernel

private theorem box26864_5_gram17_run : box26864_5_gram13_right.bind (run row26864Orientation.signs 38 0x21b8219892b6b29682b1b981b281928182719180218098408740823032109072928170819871827182a021808270874082a7b1a591a4917470a2a07287a174a1ba81a281a0817081a1808740) = box26864_5_gram17_run32 :=
  run_from_eq row26864Orientation.signs 32 6 0x21b8219892b6b29682b1b981b281928182719180218098408740823032109072928170819871827182a021808270874082a7b1a591a4917470a2a07287a174a1ba81a281a0817081a1808740 box26864_5_gram17_run0_eq (box26864_5_gram17_run32_eq)

def box26864_5_gram17 : Tree 12 := .close 38 0x21b8219892b6b29682b1b981b281928182719180218098408740823032109072928170819871827182a021808270874082a7b1a591a4917470a2a07287a174a1ba81a281a0817081a1808740
private theorem box26864_5_gram17_checked : box26864_5_gram17.checkToFrom row26864Orientation.signs (fun _ => false) box26864_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box26864_5_gram17_run (by decide +kernel)

def box26864_5_gram13 : Tree 12 := .split 5 0xa0727081874070818740 1 10 (79444379294815) box26864_5_gram14 box26864_5_gram17
private theorem box26864_5_gram13_checked : box26864_5_gram13.checkToFrom row26864Orientation.signs (fun _ => false) box26864_5_gram12_left = true :=
  Tree.checkToFrom_split_eq box26864_5_gram13_run box26864_5_gram13_left_eq box26864_5_gram13_right_eq box26864_5_gram14_checked box26864_5_gram17_checked

private def box26864_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_5_gram12_right.bind (run row26864Orientation.signs 23 0x72407420421021a74297748142817081a271827142313280a1807180218082a74283a07287a1a281708182718741))).map Grid.toRows)
private def box26864_5_gram18_run0 : Option (Grid 12) := box26864_5_gram18_run0Rows.map Grid.ofRows
private theorem box26864_5_gram18_run0_eq : (box26864_5_gram12_right.bind (run row26864Orientation.signs 23 0x72407420421021a74297748142817081a271827142313280a1807180218082a74283a07287a1a281708182718741)) = box26864_5_gram18_run0 := by decide +kernel

private theorem box26864_5_gram18_run : box26864_5_gram12_right.bind (run row26864Orientation.signs 23 0x72407420421021a74297748142817081a271827142313280a1807180218082a74283a07287a1a281708182718741) = box26864_5_gram18_run0 :=
  box26864_5_gram18_run0_eq

def box26864_5_gram18 : Tree 12 := .close 23 0x72407420421021a74297748142817081a271827142313280a1807180218082a74283a07287a1a281708182718741
private theorem box26864_5_gram18_checked : box26864_5_gram18.checkToFrom row26864Orientation.signs (fun _ => false) box26864_5_gram12_right = true :=
  Tree.checkToFrom_close_eq box26864_5_gram18_run (by decide +kernel)

def box26864_5_gram12 : Tree 12 := .split 1 0x71a4 1 7 (27612011740094) box26864_5_gram13 box26864_5_gram18
private theorem box26864_5_gram12_checked : box26864_5_gram12.checkToFrom row26864Orientation.signs (fun _ => false) box26864_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box26864_5_gram12_run box26864_5_gram12_left_eq box26864_5_gram12_right_eq box26864_5_gram13_checked box26864_5_gram18_checked

def box26864_5_gram0 : Tree 12 := .split 13 0x8230321021303210213032102130321074a9a184904380438041 1 7 (-38842081165296) box26864_5_gram1 box26864_5_gram12
private theorem box26864_5_gram0_checked : box26864_5_gram0.checkToFrom row26864Orientation.signs (fun _ => false) box26864_5_start = true :=
  Tree.checkToFrom_split_eq box26864_5_gram0_run box26864_5_gram0_left_eq box26864_5_gram0_right_eq box26864_5_gram1_checked box26864_5_gram12_checked

def box26864_5 : CoherenceTree 12 := .box box26864_5_gram0

theorem box26864_5_checked : box26864_5.withAngles row26864Pattern row26864Orientation.signs row26864Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26864Pattern) (s := row26864Orientation.signs) (cuts := row26864Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box26864_5_gram0)
    box26864_5_start_eq box26864_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
