module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27074Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27074Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27074 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27074_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27074Pattern row27074Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box27074_5_start : Option (Grid 12) := box27074_5_startRows.map Grid.ofRows
private theorem box27074_5_start_eq : (some (angleStart row27074Pattern row27074Cuts (205635062673177, 206004498580110))) = box27074_5_start := by decide +kernel

private def box27074_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_5_start.bind (run row27074Orientation.signs 6 0xa253321021505021a0439041))).map Grid.toRows)
private def box27074_5_gram0_run0 : Option (Grid 12) := box27074_5_gram0_run0Rows.map Grid.ofRows
private theorem box27074_5_gram0_run0_eq : (box27074_5_start.bind (run row27074Orientation.signs 6 0xa253321021505021a0439041)) = box27074_5_gram0_run0 := by decide +kernel

private theorem box27074_5_gram0_run : box27074_5_start.bind (run row27074Orientation.signs 6 0xa253321021505021a0439041) = box27074_5_gram0_run0 :=
  box27074_5_gram0_run0_eq

private def box27074_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_5_gram0_run0 0 0 0 7 (112494026408898) false).map Grid.toRows)
private def box27074_5_gram0_left : Option (Grid 12) := box27074_5_gram0_leftRows.map Grid.ofRows
private theorem box27074_5_gram0_left_eq : splitChild? row27074Orientation.signs box27074_5_gram0_run0 0 0 0 7 (112494026408898) false = box27074_5_gram0_left := by decide +kernel

private def box27074_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_5_gram0_run0 0 0 0 7 (112494026408898) true).map Grid.toRows)
private def box27074_5_gram0_right : Option (Grid 12) := box27074_5_gram0_rightRows.map Grid.ofRows
private theorem box27074_5_gram0_right_eq : splitChild? row27074Orientation.signs box27074_5_gram0_run0 0 0 0 7 (112494026408898) true = box27074_5_gram0_right := by decide +kernel

private theorem box27074_5_gram1_run : box27074_5_gram0_left.bind (run row27074Orientation.signs 0 0x0) = box27074_5_gram0_left :=
  run_from_zero row27074Orientation.signs 0 box27074_5_gram0_left

private def box27074_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_5_gram0_left 0 0 4 7 (-112494026408898) false).map Grid.toRows)
private def box27074_5_gram1_left : Option (Grid 12) := box27074_5_gram1_leftRows.map Grid.ofRows
private theorem box27074_5_gram1_left_eq : splitChild? row27074Orientation.signs box27074_5_gram0_left 0 0 4 7 (-112494026408898) false = box27074_5_gram1_left := by decide +kernel

private def box27074_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_5_gram0_left 0 0 4 7 (-112494026408898) true).map Grid.toRows)
private def box27074_5_gram1_right : Option (Grid 12) := box27074_5_gram1_rightRows.map Grid.ofRows
private theorem box27074_5_gram1_right_eq : splitChild? row27074Orientation.signs box27074_5_gram0_left 0 0 4 7 (-112494026408898) true = box27074_5_gram1_right := by decide +kernel

private theorem box27074_5_gram2_run : box27074_5_gram1_left.bind (run row27074Orientation.signs 0 0x0) = box27074_5_gram1_left :=
  run_from_zero row27074Orientation.signs 0 box27074_5_gram1_left

private def box27074_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_5_gram1_left 0 0 0 7 (65738790323292) false).map Grid.toRows)
private def box27074_5_gram2_left : Option (Grid 12) := box27074_5_gram2_leftRows.map Grid.ofRows
private theorem box27074_5_gram2_left_eq : splitChild? row27074Orientation.signs box27074_5_gram1_left 0 0 0 7 (65738790323292) false = box27074_5_gram2_left := by decide +kernel

private def box27074_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_5_gram1_left 0 0 0 7 (65738790323292) true).map Grid.toRows)
private def box27074_5_gram2_right : Option (Grid 12) := box27074_5_gram2_rightRows.map Grid.ofRows
private theorem box27074_5_gram2_right_eq : splitChild? row27074Orientation.signs box27074_5_gram1_left 0 0 0 7 (65738790323292) true = box27074_5_gram2_right := by decide +kernel

private def box27074_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_5_gram2_left.bind (run row27074Orientation.signs 12 0x42a774a0423032a770a4a074a07242314270327073407430))).map Grid.toRows)
private def box27074_5_gram3_run0 : Option (Grid 12) := box27074_5_gram3_run0Rows.map Grid.ofRows
private theorem box27074_5_gram3_run0_eq : (box27074_5_gram2_left.bind (run row27074Orientation.signs 12 0x42a774a0423032a770a4a074a07242314270327073407430)) = box27074_5_gram3_run0 := by decide +kernel

private theorem box27074_5_gram3_run : box27074_5_gram2_left.bind (run row27074Orientation.signs 12 0x42a774a0423032a770a4a074a07242314270327073407430) = box27074_5_gram3_run0 :=
  box27074_5_gram3_run0_eq

def box27074_5_gram3 : Tree 12 := .close 12 0x42a774a0423032a770a4a074a07242314270327073407430
private theorem box27074_5_gram3_checked : box27074_5_gram3.checkToFrom row27074Orientation.signs (fun _ => false) box27074_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box27074_5_gram3_run (by decide +kernel)

private def box27074_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_5_gram2_right.bind (run row27074Orientation.signs 9 0xa7407430732032a770a4a253a07232707340))).map Grid.toRows)
private def box27074_5_gram4_run0 : Option (Grid 12) := box27074_5_gram4_run0Rows.map Grid.ofRows
private theorem box27074_5_gram4_run0_eq : (box27074_5_gram2_right.bind (run row27074Orientation.signs 9 0xa7407430732032a770a4a253a07232707340)) = box27074_5_gram4_run0 := by decide +kernel

private theorem box27074_5_gram4_run : box27074_5_gram2_right.bind (run row27074Orientation.signs 9 0xa7407430732032a770a4a253a07232707340) = box27074_5_gram4_run0 :=
  box27074_5_gram4_run0_eq

def box27074_5_gram4 : Tree 12 := .close 9 0xa7407430732032a770a4a253a07232707340
private theorem box27074_5_gram4_checked : box27074_5_gram4.checkToFrom row27074Orientation.signs (fun _ => false) box27074_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box27074_5_gram4_run (by decide +kernel)

def box27074_5_gram2 : Tree 12 := .split 0 0x0 0 7 (65738790323292) box27074_5_gram3 box27074_5_gram4
private theorem box27074_5_gram2_checked : box27074_5_gram2.checkToFrom row27074Orientation.signs (fun _ => false) box27074_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box27074_5_gram2_run box27074_5_gram2_left_eq box27074_5_gram2_right_eq box27074_5_gram3_checked box27074_5_gram4_checked

private theorem box27074_5_gram5_run : box27074_5_gram1_right.bind (run row27074Orientation.signs 0 0x0) = box27074_5_gram1_right :=
  run_from_zero row27074Orientation.signs 0 box27074_5_gram1_right

private def box27074_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_5_gram1_right 0 0 0 7 (65738790323292) false).map Grid.toRows)
private def box27074_5_gram5_left : Option (Grid 12) := box27074_5_gram5_leftRows.map Grid.ofRows
private theorem box27074_5_gram5_left_eq : splitChild? row27074Orientation.signs box27074_5_gram1_right 0 0 0 7 (65738790323292) false = box27074_5_gram5_left := by decide +kernel

private def box27074_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_5_gram1_right 0 0 0 7 (65738790323292) true).map Grid.toRows)
private def box27074_5_gram5_right : Option (Grid 12) := box27074_5_gram5_rightRows.map Grid.ofRows
private theorem box27074_5_gram5_right_eq : splitChild? row27074Orientation.signs box27074_5_gram1_right 0 0 0 7 (65738790323292) true = box27074_5_gram5_right := by decide +kernel

private def box27074_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_5_gram5_left.bind (run row27074Orientation.signs 32 0x50a4a573a043a372a53254a1a041532173205410321052a732a750a7a573a143a372502121307320321032a7a175a273a53253217130213073203210a253213032102130a07232707340))).map Grid.toRows)
private def box27074_5_gram6_run0 : Option (Grid 12) := box27074_5_gram6_run0Rows.map Grid.ofRows
private theorem box27074_5_gram6_run0_eq : (box27074_5_gram5_left.bind (run row27074Orientation.signs 32 0x50a4a573a043a372a53254a1a041532173205410321052a732a750a7a573a143a372502121307320321032a7a175a273a53253217130213073203210a253213032102130a07232707340)) = box27074_5_gram6_run0 := by decide +kernel

private def box27074_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_5_gram6_run0.bind (run row27074Orientation.signs 5 0x50a4a573a043a372a532))).map Grid.toRows)
private def box27074_5_gram6_run32 : Option (Grid 12) := box27074_5_gram6_run32Rows.map Grid.ofRows
private theorem box27074_5_gram6_run32_eq : (box27074_5_gram6_run0.bind (run row27074Orientation.signs 5 0x50a4a573a043a372a532)) = box27074_5_gram6_run32 := by decide +kernel

private theorem box27074_5_gram6_run : box27074_5_gram5_left.bind (run row27074Orientation.signs 37 0x50a4a573a043a372a53254a1a041532173205410321052a732a750a7a573a143a372502121307320321032a7a175a273a53253217130213073203210a253213032102130a07232707340) = box27074_5_gram6_run32 :=
  run_from_eq row27074Orientation.signs 32 5 0x50a4a573a043a372a53254a1a041532173205410321052a732a750a7a573a143a372502121307320321032a7a175a273a53253217130213073203210a253213032102130a07232707340 box27074_5_gram6_run0_eq (box27074_5_gram6_run32_eq)

def box27074_5_gram6 : Tree 12 := .close 37 0x50a4a573a043a372a53254a1a041532173205410321052a732a750a7a573a143a372502121307320321032a7a175a273a53253217130213073203210a253213032102130a07232707340
private theorem box27074_5_gram6_checked : box27074_5_gram6.checkToFrom row27074Orientation.signs (fun _ => false) box27074_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box27074_5_gram6_run (by decide +kernel)

private def box27074_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_5_gram5_right.bind (run row27074Orientation.signs 10 0x213032103270734074a021808270a13080a3a072))).map Grid.toRows)
private def box27074_5_gram7_run0 : Option (Grid 12) := box27074_5_gram7_run0Rows.map Grid.ofRows
private theorem box27074_5_gram7_run0_eq : (box27074_5_gram5_right.bind (run row27074Orientation.signs 10 0x213032103270734074a021808270a13080a3a072)) = box27074_5_gram7_run0 := by decide +kernel

private theorem box27074_5_gram7_run : box27074_5_gram5_right.bind (run row27074Orientation.signs 10 0x213032103270734074a021808270a13080a3a072) = box27074_5_gram7_run0 :=
  box27074_5_gram7_run0_eq

private def box27074_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_5_gram7_run0 0 0 4 7 (-47679762047497) false).map Grid.toRows)
private def box27074_5_gram7_left : Option (Grid 12) := box27074_5_gram7_leftRows.map Grid.ofRows
private theorem box27074_5_gram7_left_eq : splitChild? row27074Orientation.signs box27074_5_gram7_run0 0 0 4 7 (-47679762047497) false = box27074_5_gram7_left := by decide +kernel

private def box27074_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_5_gram7_run0 0 0 4 7 (-47679762047497) true).map Grid.toRows)
private def box27074_5_gram7_right : Option (Grid 12) := box27074_5_gram7_rightRows.map Grid.ofRows
private theorem box27074_5_gram7_right_eq : splitChild? row27074Orientation.signs box27074_5_gram7_run0 0 0 4 7 (-47679762047497) true = box27074_5_gram7_right := by decide +kernel

private def box27074_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_5_gram7_left.bind (run row27074Orientation.signs 4 0x10a4a174a0747140))).map Grid.toRows)
private def box27074_5_gram8_run0 : Option (Grid 12) := box27074_5_gram8_run0Rows.map Grid.ofRows
private theorem box27074_5_gram8_run0_eq : (box27074_5_gram7_left.bind (run row27074Orientation.signs 4 0x10a4a174a0747140)) = box27074_5_gram8_run0 := by decide +kernel

private theorem box27074_5_gram8_run : box27074_5_gram7_left.bind (run row27074Orientation.signs 4 0x10a4a174a0747140) = box27074_5_gram8_run0 :=
  box27074_5_gram8_run0_eq

def box27074_5_gram8 : Tree 12 := .close 4 0x10a4a174a0747140
private theorem box27074_5_gram8_checked : box27074_5_gram8.checkToFrom row27074Orientation.signs (fun _ => false) box27074_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box27074_5_gram8_run (by decide +kernel)

private def box27074_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_5_gram7_right.bind (run row27074Orientation.signs 32 0x429664a9a9429281a24142319821a94082302130321092a690438043a9629281982184219321823042302130321092a6a253a962928190815321a54032402140823054103210a25398433241504142315421932153215021a54021405410321032415041423154212140321042312140321042312140321092a6a2534231532150212140a5303210423150212140423032104231213042a78043827184703270734071403210))).map Grid.toRows)
private def box27074_5_gram9_run0 : Option (Grid 12) := box27074_5_gram9_run0Rows.map Grid.ofRows
private theorem box27074_5_gram9_run0_eq : (box27074_5_gram7_right.bind (run row27074Orientation.signs 32 0x429664a9a9429281a24142319821a94082302130321092a690438043a9629281982184219321823042302130321092a6a253a962928190815321a54032402140823054103210a25398433241504142315421932153215021a54021405410321032415041423154212140321042312140321042312140321092a6a2534231532150212140a5303210423150212140423032104231213042a78043827184703270734071403210)) = box27074_5_gram9_run0 := by decide +kernel

private def box27074_5_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_5_gram9_run0.bind (run row27074Orientation.signs 32 0x429664a9a9429281a24142319821a94082302130321092a690438043a9629281982184219321823042302130321092a6a253a962928190815321a54032402140823054103210a25398433241504142315421932153215021a540214054103210324150414231))).map Grid.toRows)
private def box27074_5_gram9_run32 : Option (Grid 12) := box27074_5_gram9_run32Rows.map Grid.ofRows
private theorem box27074_5_gram9_run32_eq : (box27074_5_gram9_run0.bind (run row27074Orientation.signs 32 0x429664a9a9429281a24142319821a94082302130321092a690438043a9629281982184219321823042302130321092a6a253a962928190815321a54032402140823054103210a25398433241504142315421932153215021a540214054103210324150414231)) = box27074_5_gram9_run32 := by decide +kernel

private def box27074_5_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_5_gram9_run32.bind (run row27074Orientation.signs 19 0x429664a9a9429281a24142319821a94082302130321092a690438043a9629281982184219321))).map Grid.toRows)
private def box27074_5_gram9_run64 : Option (Grid 12) := box27074_5_gram9_run64Rows.map Grid.ofRows
private theorem box27074_5_gram9_run64_eq : (box27074_5_gram9_run32.bind (run row27074Orientation.signs 19 0x429664a9a9429281a24142319821a94082302130321092a690438043a9629281982184219321)) = box27074_5_gram9_run64 := by decide +kernel

private theorem box27074_5_gram9_run : box27074_5_gram7_right.bind (run row27074Orientation.signs 83 0x429664a9a9429281a24142319821a94082302130321092a690438043a9629281982184219321823042302130321092a6a253a962928190815321a54032402140823054103210a25398433241504142315421932153215021a54021405410321032415041423154212140321042312140321042312140321092a6a2534231532150212140a5303210423150212140423032104231213042a78043827184703270734071403210) = box27074_5_gram9_run64 :=
  run_from_eq row27074Orientation.signs 32 51 0x429664a9a9429281a24142319821a94082302130321092a690438043a9629281982184219321823042302130321092a6a253a962928190815321a54032402140823054103210a25398433241504142315421932153215021a54021405410321032415041423154212140321042312140321042312140321092a6a2534231532150212140a5303210423150212140423032104231213042a78043827184703270734071403210 box27074_5_gram9_run0_eq (run_from_eq row27074Orientation.signs 32 19 0x429664a9a9429281a24142319821a94082302130321092a690438043a9629281982184219321823042302130321092a6a253a962928190815321a54032402140823054103210a25398433241504142315421932153215021a540214054103210324150414231 box27074_5_gram9_run32_eq (box27074_5_gram9_run64_eq))

def box27074_5_gram9 : Tree 12 := .close 83 0x429664a9a9429281a24142319821a94082302130321092a690438043a9629281982184219321823042302130321092a6a253a962928190815321a54032402140823054103210a25398433241504142315421932153215021a54021405410321032415041423154212140321042312140321042312140321092a6a2534231532150212140a5303210423150212140423032104231213042a78043827184703270734071403210
private theorem box27074_5_gram9_checked : box27074_5_gram9.checkToFrom row27074Orientation.signs (fun _ => false) box27074_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box27074_5_gram9_run (by decide +kernel)

def box27074_5_gram7 : Tree 12 := .split 10 0x213032103270734074a021808270a13080a3a072 4 7 (-47679762047497) box27074_5_gram8 box27074_5_gram9
private theorem box27074_5_gram7_checked : box27074_5_gram7.checkToFrom row27074Orientation.signs (fun _ => false) box27074_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box27074_5_gram7_run box27074_5_gram7_left_eq box27074_5_gram7_right_eq box27074_5_gram8_checked box27074_5_gram9_checked

def box27074_5_gram5 : Tree 12 := .split 0 0x0 0 7 (65738790323292) box27074_5_gram6 box27074_5_gram7
private theorem box27074_5_gram5_checked : box27074_5_gram5.checkToFrom row27074Orientation.signs (fun _ => false) box27074_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box27074_5_gram5_run box27074_5_gram5_left_eq box27074_5_gram5_right_eq box27074_5_gram6_checked box27074_5_gram7_checked

def box27074_5_gram1 : Tree 12 := .split 0 0x0 4 7 (-112494026408898) box27074_5_gram2 box27074_5_gram5
private theorem box27074_5_gram1_checked : box27074_5_gram1.checkToFrom row27074Orientation.signs (fun _ => false) box27074_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27074_5_gram1_run box27074_5_gram1_left_eq box27074_5_gram1_right_eq box27074_5_gram2_checked box27074_5_gram5_checked

private theorem box27074_5_gram10_run : box27074_5_gram0_right.bind (run row27074Orientation.signs 0 0x0) = box27074_5_gram0_right :=
  run_from_zero row27074Orientation.signs 0 box27074_5_gram0_right

private def box27074_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_5_gram0_right 0 0 4 7 (-112494026408898) false).map Grid.toRows)
private def box27074_5_gram10_left : Option (Grid 12) := box27074_5_gram10_leftRows.map Grid.ofRows
private theorem box27074_5_gram10_left_eq : splitChild? row27074Orientation.signs box27074_5_gram0_right 0 0 4 7 (-112494026408898) false = box27074_5_gram10_left := by decide +kernel

private def box27074_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_5_gram0_right 0 0 4 7 (-112494026408898) true).map Grid.toRows)
private def box27074_5_gram10_right : Option (Grid 12) := box27074_5_gram10_rightRows.map Grid.ofRows
private theorem box27074_5_gram10_right_eq : splitChild? row27074Orientation.signs box27074_5_gram0_right 0 0 4 7 (-112494026408898) true = box27074_5_gram10_right := by decide +kernel

private def box27074_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_5_gram10_left.bind (run row27074Orientation.signs 2 0x804384a7))).map Grid.toRows)
private def box27074_5_gram11_run0 : Option (Grid 12) := box27074_5_gram11_run0Rows.map Grid.ofRows
private theorem box27074_5_gram11_run0_eq : (box27074_5_gram10_left.bind (run row27074Orientation.signs 2 0x804384a7)) = box27074_5_gram11_run0 := by decide +kernel

private theorem box27074_5_gram11_run : box27074_5_gram10_left.bind (run row27074Orientation.signs 2 0x804384a7) = box27074_5_gram11_run0 :=
  box27074_5_gram11_run0_eq

private def box27074_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_5_gram11_run0 0 0 0 7 (159249262494504) false).map Grid.toRows)
private def box27074_5_gram11_left : Option (Grid 12) := box27074_5_gram11_leftRows.map Grid.ofRows
private theorem box27074_5_gram11_left_eq : splitChild? row27074Orientation.signs box27074_5_gram11_run0 0 0 0 7 (159249262494504) false = box27074_5_gram11_left := by decide +kernel

private def box27074_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_5_gram11_run0 0 0 0 7 (159249262494504) true).map Grid.toRows)
private def box27074_5_gram11_right : Option (Grid 12) := box27074_5_gram11_rightRows.map Grid.ofRows
private theorem box27074_5_gram11_right_eq : splitChild? row27074Orientation.signs box27074_5_gram11_run0 0 0 0 7 (159249262494504) true = box27074_5_gram11_right := by decide +kernel

private def box27074_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_5_gram11_left.bind (run row27074Orientation.signs 10 0x407270427480428084708270841042a780a3a072))).map Grid.toRows)
private def box27074_5_gram12_run0 : Option (Grid 12) := box27074_5_gram12_run0Rows.map Grid.ofRows
private theorem box27074_5_gram12_run0_eq : (box27074_5_gram11_left.bind (run row27074Orientation.signs 10 0x407270427480428084708270841042a780a3a072)) = box27074_5_gram12_run0 := by decide +kernel

private theorem box27074_5_gram12_run : box27074_5_gram11_left.bind (run row27074Orientation.signs 10 0x407270427480428084708270841042a780a3a072) = box27074_5_gram12_run0 :=
  box27074_5_gram12_run0_eq

def box27074_5_gram12 : Tree 12 := .close 10 0x407270427480428084708270841042a780a3a072
private theorem box27074_5_gram12_checked : box27074_5_gram12.checkToFrom row27074Orientation.signs (fun _ => false) box27074_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box27074_5_gram12_run (by decide +kernel)

private def box27074_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_5_gram11_right.bind (run row27074Orientation.signs 8 0x1075504242313250215042a750415470))).map Grid.toRows)
private def box27074_5_gram13_run0 : Option (Grid 12) := box27074_5_gram13_run0Rows.map Grid.ofRows
private theorem box27074_5_gram13_run0_eq : (box27074_5_gram11_right.bind (run row27074Orientation.signs 8 0x1075504242313250215042a750415470)) = box27074_5_gram13_run0 := by decide +kernel

private theorem box27074_5_gram13_run : box27074_5_gram11_right.bind (run row27074Orientation.signs 8 0x1075504242313250215042a750415470) = box27074_5_gram13_run0 :=
  box27074_5_gram13_run0_eq

def box27074_5_gram13 : Tree 12 := .close 8 0x1075504242313250215042a750415470
private theorem box27074_5_gram13_checked : box27074_5_gram13.checkToFrom row27074Orientation.signs (fun _ => false) box27074_5_gram11_right = true :=
  Tree.checkToFrom_close_eq box27074_5_gram13_run (by decide +kernel)

def box27074_5_gram11 : Tree 12 := .split 2 0x804384a7 0 7 (159249262494504) box27074_5_gram12 box27074_5_gram13
private theorem box27074_5_gram11_checked : box27074_5_gram11.checkToFrom row27074Orientation.signs (fun _ => false) box27074_5_gram10_left = true :=
  Tree.checkToFrom_split_eq box27074_5_gram11_run box27074_5_gram11_left_eq box27074_5_gram11_right_eq box27074_5_gram12_checked box27074_5_gram13_checked

private def box27074_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_5_gram10_right.bind (run row27074Orientation.signs 1 0x7041))).map Grid.toRows)
private def box27074_5_gram14_run0 : Option (Grid 12) := box27074_5_gram14_run0Rows.map Grid.ofRows
private theorem box27074_5_gram14_run0_eq : (box27074_5_gram10_right.bind (run row27074Orientation.signs 1 0x7041)) = box27074_5_gram14_run0 := by decide +kernel

private theorem box27074_5_gram14_run : box27074_5_gram10_right.bind (run row27074Orientation.signs 1 0x7041) = box27074_5_gram14_run0 :=
  box27074_5_gram14_run0_eq

private def box27074_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_5_gram14_run0 0 0 4 7 (-65738790323292) false).map Grid.toRows)
private def box27074_5_gram14_left : Option (Grid 12) := box27074_5_gram14_leftRows.map Grid.ofRows
private theorem box27074_5_gram14_left_eq : splitChild? row27074Orientation.signs box27074_5_gram14_run0 0 0 4 7 (-65738790323292) false = box27074_5_gram14_left := by decide +kernel

private def box27074_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_5_gram14_run0 0 0 4 7 (-65738790323292) true).map Grid.toRows)
private def box27074_5_gram14_right : Option (Grid 12) := box27074_5_gram14_rightRows.map Grid.ofRows
private theorem box27074_5_gram14_right_eq : splitChild? row27074Orientation.signs box27074_5_gram14_run0 0 0 4 7 (-65738790323292) true = box27074_5_gram14_right := by decide +kernel

private def box27074_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_5_gram14_left.bind (run row27074Orientation.signs 14 0xa07474a1a041a1407140a13070a4a041a031a130a174a07270417140))).map Grid.toRows)
private def box27074_5_gram15_run0 : Option (Grid 12) := box27074_5_gram15_run0Rows.map Grid.ofRows
private theorem box27074_5_gram15_run0_eq : (box27074_5_gram14_left.bind (run row27074Orientation.signs 14 0xa07474a1a041a1407140a13070a4a041a031a130a174a07270417140)) = box27074_5_gram15_run0 := by decide +kernel

private theorem box27074_5_gram15_run : box27074_5_gram14_left.bind (run row27074Orientation.signs 14 0xa07474a1a041a1407140a13070a4a041a031a130a174a07270417140) = box27074_5_gram15_run0 :=
  box27074_5_gram15_run0_eq

def box27074_5_gram15 : Tree 12 := .close 14 0xa07474a1a041a1407140a13070a4a041a031a130a174a07270417140
private theorem box27074_5_gram15_checked : box27074_5_gram15.checkToFrom row27074Orientation.signs (fun _ => false) box27074_5_gram14_left = true :=
  Tree.checkToFrom_close_eq box27074_5_gram15_run (by decide +kernel)

private def box27074_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_5_gram14_right.bind (run row27074Orientation.signs 30 0x92a6a2538043a981a571982184a0a14092a6a0724270a253a981a571a0414231a1403210a1744283218082707140a13042a780a3a072847170417140))).map Grid.toRows)
private def box27074_5_gram16_run0 : Option (Grid 12) := box27074_5_gram16_run0Rows.map Grid.ofRows
private theorem box27074_5_gram16_run0_eq : (box27074_5_gram14_right.bind (run row27074Orientation.signs 30 0x92a6a2538043a981a571982184a0a14092a6a0724270a253a981a571a0414231a1403210a1744283218082707140a13042a780a3a072847170417140)) = box27074_5_gram16_run0 := by decide +kernel

private theorem box27074_5_gram16_run : box27074_5_gram14_right.bind (run row27074Orientation.signs 30 0x92a6a2538043a981a571982184a0a14092a6a0724270a253a981a571a0414231a1403210a1744283218082707140a13042a780a3a072847170417140) = box27074_5_gram16_run0 :=
  box27074_5_gram16_run0_eq

private def box27074_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_5_gram16_run0 0 0 0 7 (140472236601811) false).map Grid.toRows)
private def box27074_5_gram16_left : Option (Grid 12) := box27074_5_gram16_leftRows.map Grid.ofRows
private theorem box27074_5_gram16_left_eq : splitChild? row27074Orientation.signs box27074_5_gram16_run0 0 0 0 7 (140472236601811) false = box27074_5_gram16_left := by decide +kernel

private def box27074_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_5_gram16_run0 0 0 0 7 (140472236601811) true).map Grid.toRows)
private def box27074_5_gram16_right : Option (Grid 12) := box27074_5_gram16_rightRows.map Grid.ofRows
private theorem box27074_5_gram16_right_eq : splitChild? row27074Orientation.signs box27074_5_gram16_run0 0 0 0 7 (140472236601811) true = box27074_5_gram16_right := by decide +kernel

private def box27074_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_5_gram16_left.bind (run row27074Orientation.signs 30 0x804380728291982184a0214042a792a6a29681438043a962a9819281a041982184a074a021808470a2708270a14092a6a17480a3a072a27042707140))).map Grid.toRows)
private def box27074_5_gram17_run0 : Option (Grid 12) := box27074_5_gram17_run0Rows.map Grid.ofRows
private theorem box27074_5_gram17_run0_eq : (box27074_5_gram16_left.bind (run row27074Orientation.signs 30 0x804380728291982184a0214042a792a6a29681438043a962a9819281a041982184a074a021808470a2708270a14092a6a17480a3a072a27042707140)) = box27074_5_gram17_run0 := by decide +kernel

private theorem box27074_5_gram17_run : box27074_5_gram16_left.bind (run row27074Orientation.signs 30 0x804380728291982184a0214042a792a6a29681438043a962a9819281a041982184a074a021808470a2708270a14092a6a17480a3a072a27042707140) = box27074_5_gram17_run0 :=
  box27074_5_gram17_run0_eq

def box27074_5_gram17 : Tree 12 := .close 30 0x804380728291982184a0214042a792a6a29681438043a962a9819281a041982184a074a021808470a2708270a14092a6a17480a3a072a27042707140
private theorem box27074_5_gram17_checked : box27074_5_gram17.checkToFrom row27074Orientation.signs (fun _ => false) box27074_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box27074_5_gram17_run (by decide +kernel)

private def box27074_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_5_gram16_right.bind (run row27074Orientation.signs 22 0x5420541052a742a7a296927450a3a072a9819781928182715071975170419821218082704270974071407420))).map Grid.toRows)
private def box27074_5_gram18_run0 : Option (Grid 12) := box27074_5_gram18_run0Rows.map Grid.ofRows
private theorem box27074_5_gram18_run0_eq : (box27074_5_gram16_right.bind (run row27074Orientation.signs 22 0x5420541052a742a7a296927450a3a072a9819781928182715071975170419821218082704270974071407420)) = box27074_5_gram18_run0 := by decide +kernel

private theorem box27074_5_gram18_run : box27074_5_gram16_right.bind (run row27074Orientation.signs 22 0x5420541052a742a7a296927450a3a072a9819781928182715071975170419821218082704270974071407420) = box27074_5_gram18_run0 :=
  box27074_5_gram18_run0_eq

def box27074_5_gram18 : Tree 12 := .close 22 0x5420541052a742a7a296927450a3a072a9819781928182715071975170419821218082704270974071407420
private theorem box27074_5_gram18_checked : box27074_5_gram18.checkToFrom row27074Orientation.signs (fun _ => false) box27074_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box27074_5_gram18_run (by decide +kernel)

def box27074_5_gram16 : Tree 12 := .split 30 0x92a6a2538043a981a571982184a0a14092a6a0724270a253a981a571a0414231a1403210a1744283218082707140a13042a780a3a072847170417140 0 7 (140472236601811) box27074_5_gram17 box27074_5_gram18
private theorem box27074_5_gram16_checked : box27074_5_gram16.checkToFrom row27074Orientation.signs (fun _ => false) box27074_5_gram14_right = true :=
  Tree.checkToFrom_split_eq box27074_5_gram16_run box27074_5_gram16_left_eq box27074_5_gram16_right_eq box27074_5_gram17_checked box27074_5_gram18_checked

def box27074_5_gram14 : Tree 12 := .split 1 0x7041 4 7 (-65738790323292) box27074_5_gram15 box27074_5_gram16
private theorem box27074_5_gram14_checked : box27074_5_gram14.checkToFrom row27074Orientation.signs (fun _ => false) box27074_5_gram10_right = true :=
  Tree.checkToFrom_split_eq box27074_5_gram14_run box27074_5_gram14_left_eq box27074_5_gram14_right_eq box27074_5_gram15_checked box27074_5_gram16_checked

def box27074_5_gram10 : Tree 12 := .split 0 0x0 4 7 (-112494026408898) box27074_5_gram11 box27074_5_gram14
private theorem box27074_5_gram10_checked : box27074_5_gram10.checkToFrom row27074Orientation.signs (fun _ => false) box27074_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27074_5_gram10_run box27074_5_gram10_left_eq box27074_5_gram10_right_eq box27074_5_gram11_checked box27074_5_gram14_checked

def box27074_5_gram0 : Tree 12 := .split 6 0xa253321021505021a0439041 0 7 (112494026408898) box27074_5_gram1 box27074_5_gram10
private theorem box27074_5_gram0_checked : box27074_5_gram0.checkToFrom row27074Orientation.signs (fun _ => false) box27074_5_start = true :=
  Tree.checkToFrom_split_eq box27074_5_gram0_run box27074_5_gram0_left_eq box27074_5_gram0_right_eq box27074_5_gram1_checked box27074_5_gram10_checked

def box27074_5 : CoherenceTree 12 := .box box27074_5_gram0

theorem box27074_5_checked : box27074_5.withAngles row27074Pattern row27074Orientation.signs row27074Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27074Pattern) (s := row27074Orientation.signs) (cuts := row27074Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box27074_5_gram0)
    box27074_5_start_eq box27074_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
