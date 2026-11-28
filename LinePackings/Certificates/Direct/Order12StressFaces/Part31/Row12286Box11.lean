module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12286 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12286_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12286Pattern row12286Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box12286_11_start : Option (Grid 12) := box12286_11_startRows.map Grid.ofRows
private theorem box12286_11_start_eq : (some (angleStart row12286Pattern row12286Cuts (207851678114774, 208221114021707))) = box12286_11_start := by decide +kernel

private def box12286_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_11_start.bind (run row12286Orientation.signs 10 0x213032102130321021303260321074b965a26082))).map Grid.toRows)
private def box12286_11_gram0_run0 : Option (Grid 12) := box12286_11_gram0_run0Rows.map Grid.ofRows
private theorem box12286_11_gram0_run0_eq : (box12286_11_start.bind (run row12286Orientation.signs 10 0x213032102130321021303260321074b965a26082)) = box12286_11_gram0_run0 := by decide +kernel

private theorem box12286_11_gram0_run : box12286_11_start.bind (run row12286Orientation.signs 10 0x213032102130321021303260321074b965a26082) = box12286_11_gram0_run0 :=
  box12286_11_gram0_run0_eq

private def box12286_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_11_gram0_run0 0 0 6 11 (-113151915199930) false).map Grid.toRows)
private def box12286_11_gram0_left : Option (Grid 12) := box12286_11_gram0_leftRows.map Grid.ofRows
private theorem box12286_11_gram0_left_eq : splitChild? row12286Orientation.signs box12286_11_gram0_run0 0 0 6 11 (-113151915199930) false = box12286_11_gram0_left := by decide +kernel

private def box12286_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_11_gram0_run0 0 0 6 11 (-113151915199930) true).map Grid.toRows)
private def box12286_11_gram0_right : Option (Grid 12) := box12286_11_gram0_rightRows.map Grid.ofRows
private theorem box12286_11_gram0_right_eq : splitChild? row12286Orientation.signs box12286_11_gram0_run0 0 0 6 11 (-113151915199930) true = box12286_11_gram0_right := by decide +kernel

private def box12286_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_11_gram0_left.bind (run row12286Orientation.signs 1 0x64ba))).map Grid.toRows)
private def box12286_11_gram1_run0 : Option (Grid 12) := box12286_11_gram1_run0Rows.map Grid.ofRows
private theorem box12286_11_gram1_run0_eq : (box12286_11_gram0_left.bind (run row12286Orientation.signs 1 0x64ba)) = box12286_11_gram1_run0 := by decide +kernel

private theorem box12286_11_gram1_run : box12286_11_gram0_left.bind (run row12286Orientation.signs 1 0x64ba) = box12286_11_gram1_run0 :=
  box12286_11_gram1_run0_eq

private def box12286_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_11_gram1_run0 0 0 5 6 (94294723765345) false).map Grid.toRows)
private def box12286_11_gram1_left : Option (Grid 12) := box12286_11_gram1_leftRows.map Grid.ofRows
private theorem box12286_11_gram1_left_eq : splitChild? row12286Orientation.signs box12286_11_gram1_run0 0 0 5 6 (94294723765345) false = box12286_11_gram1_left := by decide +kernel

private def box12286_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_11_gram1_run0 0 0 5 6 (94294723765345) true).map Grid.toRows)
private def box12286_11_gram1_right : Option (Grid 12) := box12286_11_gram1_rightRows.map Grid.ofRows
private theorem box12286_11_gram1_right_eq : splitChild? row12286Orientation.signs box12286_11_gram1_run0 0 0 5 6 (94294723765345) true = box12286_11_gram1_right := by decide +kernel

private def box12286_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_11_gram1_left.bind (run row12286Orientation.signs 19 0x3260213051203210608250623260429686956495b68565826082869582959265658282959265))).map Grid.toRows)
private def box12286_11_gram2_run0 : Option (Grid 12) := box12286_11_gram2_run0Rows.map Grid.ofRows
private theorem box12286_11_gram2_run0_eq : (box12286_11_gram1_left.bind (run row12286Orientation.signs 19 0x3260213051203210608250623260429686956495b68565826082869582959265658282959265)) = box12286_11_gram2_run0 := by decide +kernel

private theorem box12286_11_gram2_run : box12286_11_gram1_left.bind (run row12286Orientation.signs 19 0x3260213051203210608250623260429686956495b68565826082869582959265658282959265) = box12286_11_gram2_run0 :=
  box12286_11_gram2_run0_eq

private def box12286_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_11_gram2_run0 0 0 6 11 (-137875759792600) false).map Grid.toRows)
private def box12286_11_gram2_left : Option (Grid 12) := box12286_11_gram2_leftRows.map Grid.ofRows
private theorem box12286_11_gram2_left_eq : splitChild? row12286Orientation.signs box12286_11_gram2_run0 0 0 6 11 (-137875759792600) false = box12286_11_gram2_left := by decide +kernel

private def box12286_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_11_gram2_run0 0 0 6 11 (-137875759792600) true).map Grid.toRows)
private def box12286_11_gram2_right : Option (Grid 12) := box12286_11_gram2_rightRows.map Grid.ofRows
private theorem box12286_11_gram2_right_eq : splitChild? row12286Orientation.signs box12286_11_gram2_run0 0 0 6 11 (-137875759792600) true = box12286_11_gram2_right := by decide +kernel

private def box12286_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_11_gram2_left.bind (run row12286Orientation.signs 14 0xa2414296a17661a4a172a14264ba64b9a7b672b66130213063203210))).map Grid.toRows)
private def box12286_11_gram3_run0 : Option (Grid 12) := box12286_11_gram3_run0Rows.map Grid.ofRows
private theorem box12286_11_gram3_run0_eq : (box12286_11_gram2_left.bind (run row12286Orientation.signs 14 0xa2414296a17661a4a172a14264ba64b9a7b672b66130213063203210)) = box12286_11_gram3_run0 := by decide +kernel

private theorem box12286_11_gram3_run : box12286_11_gram2_left.bind (run row12286Orientation.signs 14 0xa2414296a17661a4a172a14264ba64b9a7b672b66130213063203210) = box12286_11_gram3_run0 :=
  box12286_11_gram3_run0_eq

def box12286_11_gram3 : Tree 12 := .close 14 0xa2414296a17661a4a172a14264ba64b9a7b672b66130213063203210
private theorem box12286_11_gram3_checked : box12286_11_gram3.checkToFrom row12286Orientation.signs (fun _ => false) box12286_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box12286_11_gram3_run (by decide +kernel)

private def box12286_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_11_gram2_right.bind (run row12286Orientation.signs 17 0x61a4a142514242714251517474a6a172a7b675b672b6514272616130213063203210))).map Grid.toRows)
private def box12286_11_gram4_run0 : Option (Grid 12) := box12286_11_gram4_run0Rows.map Grid.ofRows
private theorem box12286_11_gram4_run0_eq : (box12286_11_gram2_right.bind (run row12286Orientation.signs 17 0x61a4a142514242714251517474a6a172a7b675b672b6514272616130213063203210)) = box12286_11_gram4_run0 := by decide +kernel

private theorem box12286_11_gram4_run : box12286_11_gram2_right.bind (run row12286Orientation.signs 17 0x61a4a142514242714251517474a6a172a7b675b672b6514272616130213063203210) = box12286_11_gram4_run0 :=
  box12286_11_gram4_run0_eq

private def box12286_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_11_gram4_run0 0 0 5 6 (76208074076547) false).map Grid.toRows)
private def box12286_11_gram4_left : Option (Grid 12) := box12286_11_gram4_leftRows.map Grid.ofRows
private theorem box12286_11_gram4_left_eq : splitChild? row12286Orientation.signs box12286_11_gram4_run0 0 0 5 6 (76208074076547) false = box12286_11_gram4_left := by decide +kernel

private def box12286_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_11_gram4_run0 0 0 5 6 (76208074076547) true).map Grid.toRows)
private def box12286_11_gram4_right : Option (Grid 12) := box12286_11_gram4_rightRows.map Grid.ofRows
private theorem box12286_11_gram4_right_eq : splitChild? row12286Orientation.signs box12286_11_gram4_run0 0 0 5 6 (76208074076547) true = box12286_11_gram4_right := by decide +kernel

private def box12286_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_11_gram4_left.bind (run row12286Orientation.signs 6 0xa1766154a142514242966495))).map Grid.toRows)
private def box12286_11_gram5_run0 : Option (Grid 12) := box12286_11_gram5_run0Rows.map Grid.ofRows
private theorem box12286_11_gram5_run0_eq : (box12286_11_gram4_left.bind (run row12286Orientation.signs 6 0xa1766154a142514242966495)) = box12286_11_gram5_run0 := by decide +kernel

private theorem box12286_11_gram5_run : box12286_11_gram4_left.bind (run row12286Orientation.signs 6 0xa1766154a142514242966495) = box12286_11_gram5_run0 :=
  box12286_11_gram5_run0_eq

def box12286_11_gram5 : Tree 12 := .close 6 0xa1766154a142514242966495
private theorem box12286_11_gram5_checked : box12286_11_gram5.checkToFrom row12286Orientation.signs (fun _ => false) box12286_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box12286_11_gram5_run (by decide +kernel)

private def box12286_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_11_gram4_right.bind (run row12286Orientation.signs 19 0x654161b7b1a6a176b16561a45174b154b4a26452a14251424271745175b674a66495b2654265))).map Grid.toRows)
private def box12286_11_gram6_run0 : Option (Grid 12) := box12286_11_gram6_run0Rows.map Grid.ofRows
private theorem box12286_11_gram6_run0_eq : (box12286_11_gram4_right.bind (run row12286Orientation.signs 19 0x654161b7b1a6a176b16561a45174b154b4a26452a14251424271745175b674a66495b2654265)) = box12286_11_gram6_run0 := by decide +kernel

private theorem box12286_11_gram6_run : box12286_11_gram4_right.bind (run row12286Orientation.signs 19 0x654161b7b1a6a176b16561a45174b154b4a26452a14251424271745175b674a66495b2654265) = box12286_11_gram6_run0 :=
  box12286_11_gram6_run0_eq

def box12286_11_gram6 : Tree 12 := .close 19 0x654161b7b1a6a176b16561a45174b154b4a26452a14251424271745175b674a66495b2654265
private theorem box12286_11_gram6_checked : box12286_11_gram6.checkToFrom row12286Orientation.signs (fun _ => false) box12286_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box12286_11_gram6_run (by decide +kernel)

def box12286_11_gram4 : Tree 12 := .split 17 0x61a4a142514242714251517474a6a172a7b675b672b6514272616130213063203210 5 6 (76208074076547) box12286_11_gram5 box12286_11_gram6
private theorem box12286_11_gram4_checked : box12286_11_gram4.checkToFrom row12286Orientation.signs (fun _ => false) box12286_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box12286_11_gram4_run box12286_11_gram4_left_eq box12286_11_gram4_right_eq box12286_11_gram5_checked box12286_11_gram6_checked

def box12286_11_gram2 : Tree 12 := .split 19 0x3260213051203210608250623260429686956495b68565826082869582959265658282959265 6 11 (-137875759792600) box12286_11_gram3 box12286_11_gram4
private theorem box12286_11_gram2_checked : box12286_11_gram2.checkToFrom row12286Orientation.signs (fun _ => false) box12286_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box12286_11_gram2_run box12286_11_gram2_left_eq box12286_11_gram2_right_eq box12286_11_gram3_checked box12286_11_gram4_checked

private def box12286_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_11_gram1_right.bind (run row12286Orientation.signs 1 0xb065))).map Grid.toRows)
private def box12286_11_gram7_run0 : Option (Grid 12) := box12286_11_gram7_run0Rows.map Grid.ofRows
private theorem box12286_11_gram7_run0_eq : (box12286_11_gram1_right.bind (run row12286Orientation.signs 1 0xb065)) = box12286_11_gram7_run0 := by decide +kernel

private theorem box12286_11_gram7_run : box12286_11_gram1_right.bind (run row12286Orientation.signs 1 0xb065) = box12286_11_gram7_run0 :=
  box12286_11_gram7_run0_eq

def box12286_11_gram7 : Tree 12 := .close 1 0xb065
private theorem box12286_11_gram7_checked : box12286_11_gram7.checkToFrom row12286Orientation.signs (fun _ => false) box12286_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box12286_11_gram7_run (by decide +kernel)

def box12286_11_gram1 : Tree 12 := .split 1 0x64ba 5 6 (94294723765345) box12286_11_gram2 box12286_11_gram7
private theorem box12286_11_gram1_checked : box12286_11_gram1.checkToFrom row12286Orientation.signs (fun _ => false) box12286_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box12286_11_gram1_run box12286_11_gram1_left_eq box12286_11_gram1_right_eq box12286_11_gram2_checked box12286_11_gram7_checked

private def box12286_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_11_gram0_right.bind (run row12286Orientation.signs 1 0x3210))).map Grid.toRows)
private def box12286_11_gram8_run0 : Option (Grid 12) := box12286_11_gram8_run0Rows.map Grid.ofRows
private theorem box12286_11_gram8_run0_eq : (box12286_11_gram0_right.bind (run row12286Orientation.signs 1 0x3210)) = box12286_11_gram8_run0 := by decide +kernel

private theorem box12286_11_gram8_run : box12286_11_gram0_right.bind (run row12286Orientation.signs 1 0x3210) = box12286_11_gram8_run0 :=
  box12286_11_gram8_run0_eq

private def box12286_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_11_gram8_run0 0 0 5 6 (129474129431759) false).map Grid.toRows)
private def box12286_11_gram8_left : Option (Grid 12) := box12286_11_gram8_leftRows.map Grid.ofRows
private theorem box12286_11_gram8_left_eq : splitChild? row12286Orientation.signs box12286_11_gram8_run0 0 0 5 6 (129474129431759) false = box12286_11_gram8_left := by decide +kernel

private def box12286_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_11_gram8_run0 0 0 5 6 (129474129431759) true).map Grid.toRows)
private def box12286_11_gram8_right : Option (Grid 12) := box12286_11_gram8_rightRows.map Grid.ofRows
private theorem box12286_11_gram8_right_eq : splitChild? row12286Orientation.signs box12286_11_gram8_run0 0 0 5 6 (129474129431759) true = box12286_11_gram8_right := by decide +kernel

private theorem box12286_11_gram9_run : box12286_11_gram8_left.bind (run row12286Orientation.signs 0 0x0) = box12286_11_gram8_left :=
  run_from_zero row12286Orientation.signs 0 box12286_11_gram8_left

private def box12286_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_11_gram8_left 0 0 6 11 (-69323942802514) false).map Grid.toRows)
private def box12286_11_gram9_left : Option (Grid 12) := box12286_11_gram9_leftRows.map Grid.ofRows
private theorem box12286_11_gram9_left_eq : splitChild? row12286Orientation.signs box12286_11_gram8_left 0 0 6 11 (-69323942802514) false = box12286_11_gram9_left := by decide +kernel

private def box12286_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_11_gram8_left 0 0 6 11 (-69323942802514) true).map Grid.toRows)
private def box12286_11_gram9_right : Option (Grid 12) := box12286_11_gram9_rightRows.map Grid.ofRows
private theorem box12286_11_gram9_right_eq : splitChild? row12286Orientation.signs box12286_11_gram8_left 0 0 6 11 (-69323942802514) true = box12286_11_gram9_right := by decide +kernel

private theorem box12286_11_gram10_run : box12286_11_gram9_left.bind (run row12286Orientation.signs 0 0x0) = box12286_11_gram9_left :=
  run_from_zero row12286Orientation.signs 0 box12286_11_gram9_left

private def box12286_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_11_gram9_left 0 0 5 6 (91906655816543) false).map Grid.toRows)
private def box12286_11_gram10_left : Option (Grid 12) := box12286_11_gram10_leftRows.map Grid.ofRows
private theorem box12286_11_gram10_left_eq : splitChild? row12286Orientation.signs box12286_11_gram9_left 0 0 5 6 (91906655816543) false = box12286_11_gram10_left := by decide +kernel

private def box12286_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_11_gram9_left 0 0 5 6 (91906655816543) true).map Grid.toRows)
private def box12286_11_gram10_right : Option (Grid 12) := box12286_11_gram10_rightRows.map Grid.ofRows
private theorem box12286_11_gram10_right_eq : splitChild? row12286Orientation.signs box12286_11_gram9_left 0 0 5 6 (91906655816543) true = box12286_11_gram10_right := by decide +kernel

private def box12286_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_11_gram10_left.bind (run row12286Orientation.signs 19 0x2130321021303210213032103260213065826082905286958295926565825082506282959265))).map Grid.toRows)
private def box12286_11_gram11_run0 : Option (Grid 12) := box12286_11_gram11_run0Rows.map Grid.ofRows
private theorem box12286_11_gram11_run0_eq : (box12286_11_gram10_left.bind (run row12286Orientation.signs 19 0x2130321021303210213032103260213065826082905286958295926565825082506282959265)) = box12286_11_gram11_run0 := by decide +kernel

private theorem box12286_11_gram11_run : box12286_11_gram10_left.bind (run row12286Orientation.signs 19 0x2130321021303210213032103260213065826082905286958295926565825082506282959265) = box12286_11_gram11_run0 :=
  box12286_11_gram11_run0_eq

private def box12286_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_11_gram11_run0 0 0 6 11 (-91237929001222) false).map Grid.toRows)
private def box12286_11_gram11_left : Option (Grid 12) := box12286_11_gram11_leftRows.map Grid.ofRows
private theorem box12286_11_gram11_left_eq : splitChild? row12286Orientation.signs box12286_11_gram11_run0 0 0 6 11 (-91237929001222) false = box12286_11_gram11_left := by decide +kernel

private def box12286_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_11_gram11_run0 0 0 6 11 (-91237929001222) true).map Grid.toRows)
private def box12286_11_gram11_right : Option (Grid 12) := box12286_11_gram11_rightRows.map Grid.ofRows
private theorem box12286_11_gram11_right_eq : splitChild? row12286Orientation.signs box12286_11_gram11_run0 0 0 6 11 (-91237929001222) true = box12286_11_gram11_right := by decide +kernel

private def box12286_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_11_gram11_left.bind (run row12286Orientation.signs 3 0xa7b621303210))).map Grid.toRows)
private def box12286_11_gram12_run0 : Option (Grid 12) := box12286_11_gram12_run0Rows.map Grid.ofRows
private theorem box12286_11_gram12_run0_eq : (box12286_11_gram11_left.bind (run row12286Orientation.signs 3 0xa7b621303210)) = box12286_11_gram12_run0 := by decide +kernel

private theorem box12286_11_gram12_run : box12286_11_gram11_left.bind (run row12286Orientation.signs 3 0xa7b621303210) = box12286_11_gram12_run0 :=
  box12286_11_gram12_run0_eq

private def box12286_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_11_gram12_run0 0 0 5 6 (75268874786845) false).map Grid.toRows)
private def box12286_11_gram12_left : Option (Grid 12) := box12286_11_gram12_leftRows.map Grid.ofRows
private theorem box12286_11_gram12_left_eq : splitChild? row12286Orientation.signs box12286_11_gram12_run0 0 0 5 6 (75268874786845) false = box12286_11_gram12_left := by decide +kernel

private def box12286_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_11_gram12_run0 0 0 5 6 (75268874786845) true).map Grid.toRows)
private def box12286_11_gram12_right : Option (Grid 12) := box12286_11_gram12_rightRows.map Grid.ofRows
private theorem box12286_11_gram12_right_eq : splitChild? row12286Orientation.signs box12286_11_gram12_run0 0 0 5 6 (75268874786845) true = box12286_11_gram12_right := by decide +kernel

private def box12286_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_11_gram12_left.bind (run row12286Orientation.signs 32 0x5164615464a343a2a34251424251542161302130632043103210429640963286a37651646354658260829052645140316130632051204310409653866495829592656194658260825082915290525142402163205120429650866495829592656082506286525360))).map Grid.toRows)
private def box12286_11_gram13_run0 : Option (Grid 12) := box12286_11_gram13_run0Rows.map Grid.ofRows
private theorem box12286_11_gram13_run0_eq : (box12286_11_gram12_left.bind (run row12286Orientation.signs 32 0x5164615464a343a2a34251424251542161302130632043103210429640963286a37651646354658260829052645140316130632051204310409653866495829592656194658260825082915290525142402163205120429650866495829592656082506286525360)) = box12286_11_gram13_run0 := by decide +kernel

private def box12286_11_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_11_gram13_run0.bind (run row12286Orientation.signs 20 0x5164615464a343a2a34251424251542161302130632043103210429640963286a376516463546582))).map Grid.toRows)
private def box12286_11_gram13_run32 : Option (Grid 12) := box12286_11_gram13_run32Rows.map Grid.ofRows
private theorem box12286_11_gram13_run32_eq : (box12286_11_gram13_run0.bind (run row12286Orientation.signs 20 0x5164615464a343a2a34251424251542161302130632043103210429640963286a376516463546582)) = box12286_11_gram13_run32 := by decide +kernel

private theorem box12286_11_gram13_run : box12286_11_gram12_left.bind (run row12286Orientation.signs 52 0x5164615464a343a2a34251424251542161302130632043103210429640963286a37651646354658260829052645140316130632051204310409653866495829592656194658260825082915290525142402163205120429650866495829592656082506286525360) = box12286_11_gram13_run32 :=
  run_from_eq row12286Orientation.signs 32 20 0x5164615464a343a2a34251424251542161302130632043103210429640963286a37651646354658260829052645140316130632051204310409653866495829592656194658260825082915290525142402163205120429650866495829592656082506286525360 box12286_11_gram13_run0_eq (box12286_11_gram13_run32_eq)

def box12286_11_gram13 : Tree 12 := .close 52 0x5164615464a343a2a34251424251542161302130632043103210429640963286a37651646354658260829052645140316130632051204310409653866495829592656194658260825082915290525142402163205120429650866495829592656082506286525360
private theorem box12286_11_gram13_checked : box12286_11_gram13.checkToFrom row12286Orientation.signs (fun _ => false) box12286_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box12286_11_gram13_run (by decide +kernel)

private def box12286_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_11_gram12_right.bind (run row12286Orientation.signs 15 0x538640659052726161306320512060825082508686956495829592655360))).map Grid.toRows)
private def box12286_11_gram14_run0 : Option (Grid 12) := box12286_11_gram14_run0Rows.map Grid.ofRows
private theorem box12286_11_gram14_run0_eq : (box12286_11_gram12_right.bind (run row12286Orientation.signs 15 0x538640659052726161306320512060825082508686956495829592655360)) = box12286_11_gram14_run0 := by decide +kernel

private theorem box12286_11_gram14_run : box12286_11_gram12_right.bind (run row12286Orientation.signs 15 0x538640659052726161306320512060825082508686956495829592655360) = box12286_11_gram14_run0 :=
  box12286_11_gram14_run0_eq

private def box12286_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_11_gram14_run0 0 0 6 11 (-102194922100576) false).map Grid.toRows)
private def box12286_11_gram14_left : Option (Grid 12) := box12286_11_gram14_leftRows.map Grid.ofRows
private theorem box12286_11_gram14_left_eq : splitChild? row12286Orientation.signs box12286_11_gram14_run0 0 0 6 11 (-102194922100576) false = box12286_11_gram14_left := by decide +kernel

private def box12286_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_11_gram14_run0 0 0 6 11 (-102194922100576) true).map Grid.toRows)
private def box12286_11_gram14_right : Option (Grid 12) := box12286_11_gram14_rightRows.map Grid.ofRows
private theorem box12286_11_gram14_right_eq : splitChild? row12286Orientation.signs box12286_11_gram14_run0 0 0 6 11 (-102194922100576) true = box12286_11_gram14_right := by decide +kernel

private def box12286_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_11_gram14_left.bind (run row12286Orientation.signs 32 0x907474537043905250424031431074a640656452427142514031431043755174745351424031431074a64296406570624031431064baa7b675b672b640314310))).map Grid.toRows)
private def box12286_11_gram15_run0 : Option (Grid 12) := box12286_11_gram15_run0Rows.map Grid.ofRows
private theorem box12286_11_gram15_run0_eq : (box12286_11_gram14_left.bind (run row12286Orientation.signs 32 0x907474537043905250424031431074a640656452427142514031431043755174745351424031431074a64296406570624031431064baa7b675b672b640314310)) = box12286_11_gram15_run0 := by decide +kernel

private theorem box12286_11_gram15_run : box12286_11_gram14_left.bind (run row12286Orientation.signs 32 0x907474537043905250424031431074a640656452427142514031431043755174745351424031431074a64296406570624031431064baa7b675b672b640314310) = box12286_11_gram15_run0 :=
  box12286_11_gram15_run0_eq

def box12286_11_gram15 : Tree 12 := .close 32 0x907474537043905250424031431074a640656452427142514031431043755174745351424031431074a64296406570624031431064baa7b675b672b640314310
private theorem box12286_11_gram15_checked : box12286_11_gram15.checkToFrom row12286Orientation.signs (fun _ => false) box12286_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box12286_11_gram15_run (by decide +kernel)

private def box12286_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_11_gram14_right.bind (run row12286Orientation.signs 14 0x863263203210219691a461a4a120a096a194a9b6a076a9b7a7b697b6))).map Grid.toRows)
private def box12286_11_gram16_run0 : Option (Grid 12) := box12286_11_gram16_run0Rows.map Grid.ofRows
private theorem box12286_11_gram16_run0_eq : (box12286_11_gram14_right.bind (run row12286Orientation.signs 14 0x863263203210219691a461a4a120a096a194a9b6a076a9b7a7b697b6)) = box12286_11_gram16_run0 := by decide +kernel

private theorem box12286_11_gram16_run : box12286_11_gram14_right.bind (run row12286Orientation.signs 14 0x863263203210219691a461a4a120a096a194a9b6a076a9b7a7b697b6) = box12286_11_gram16_run0 :=
  box12286_11_gram16_run0_eq

def box12286_11_gram16 : Tree 12 := .close 14 0x863263203210219691a461a4a120a096a194a9b6a076a9b7a7b697b6
private theorem box12286_11_gram16_checked : box12286_11_gram16.checkToFrom row12286Orientation.signs (fun _ => false) box12286_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box12286_11_gram16_run (by decide +kernel)

def box12286_11_gram14 : Tree 12 := .split 15 0x538640659052726161306320512060825082508686956495829592655360 6 11 (-102194922100576) box12286_11_gram15 box12286_11_gram16
private theorem box12286_11_gram14_checked : box12286_11_gram14.checkToFrom row12286Orientation.signs (fun _ => false) box12286_11_gram12_right = true :=
  Tree.checkToFrom_split_eq box12286_11_gram14_run box12286_11_gram14_left_eq box12286_11_gram14_right_eq box12286_11_gram15_checked box12286_11_gram16_checked

def box12286_11_gram12 : Tree 12 := .split 3 0xa7b621303210 5 6 (75268874786845) box12286_11_gram13 box12286_11_gram14
private theorem box12286_11_gram12_checked : box12286_11_gram12.checkToFrom row12286Orientation.signs (fun _ => false) box12286_11_gram11_left = true :=
  Tree.checkToFrom_split_eq box12286_11_gram12_run box12286_11_gram12_left_eq box12286_11_gram12_right_eq box12286_11_gram13_checked box12286_11_gram14_checked

private def box12286_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_11_gram11_right.bind (run row12286Orientation.signs 4 0xa7b6726161306320))).map Grid.toRows)
private def box12286_11_gram17_run0 : Option (Grid 12) := box12286_11_gram17_run0Rows.map Grid.ofRows
private theorem box12286_11_gram17_run0_eq : (box12286_11_gram11_right.bind (run row12286Orientation.signs 4 0xa7b6726161306320)) = box12286_11_gram17_run0 := by decide +kernel

private theorem box12286_11_gram17_run : box12286_11_gram11_right.bind (run row12286Orientation.signs 4 0xa7b6726161306320) = box12286_11_gram17_run0 :=
  box12286_11_gram17_run0_eq

private def box12286_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_11_gram17_run0 0 0 5 6 (75268874786845) false).map Grid.toRows)
private def box12286_11_gram17_left : Option (Grid 12) := box12286_11_gram17_leftRows.map Grid.ofRows
private theorem box12286_11_gram17_left_eq : splitChild? row12286Orientation.signs box12286_11_gram17_run0 0 0 5 6 (75268874786845) false = box12286_11_gram17_left := by decide +kernel

private def box12286_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_11_gram17_run0 0 0 5 6 (75268874786845) true).map Grid.toRows)
private def box12286_11_gram17_right : Option (Grid 12) := box12286_11_gram17_rightRows.map Grid.ofRows
private theorem box12286_11_gram17_right_eq : splitChild? row12286Orientation.signs box12286_11_gram17_run0 0 0 5 6 (75268874786845) true = box12286_11_gram17_right := by decide +kernel

private def box12286_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_11_gram17_left.bind (run row12286Orientation.signs 16 0x7041712074ba70b9b498409797b670b6b4a674a6b0866495b965b86584658652))).map Grid.toRows)
private def box12286_11_gram18_run0 : Option (Grid 12) := box12286_11_gram18_run0Rows.map Grid.ofRows
private theorem box12286_11_gram18_run0_eq : (box12286_11_gram17_left.bind (run row12286Orientation.signs 16 0x7041712074ba70b9b498409797b670b6b4a674a6b0866495b965b86584658652)) = box12286_11_gram18_run0 := by decide +kernel

private theorem box12286_11_gram18_run : box12286_11_gram17_left.bind (run row12286Orientation.signs 16 0x7041712074ba70b9b498409797b670b6b4a674a6b0866495b965b86584658652) = box12286_11_gram18_run0 :=
  box12286_11_gram18_run0_eq

def box12286_11_gram18 : Tree 12 := .close 16 0x7041712074ba70b9b498409797b670b6b4a674a6b0866495b965b86584658652
private theorem box12286_11_gram18_checked : box12286_11_gram18.checkToFrom row12286Orientation.signs (fun _ => false) box12286_11_gram17_left = true :=
  Tree.checkToFrom_close_eq box12286_11_gram18_run (by decide +kernel)

private def box12286_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_11_gram17_right.bind (run row12286Orientation.signs 17 0xa17661a4a194a1729170a9b672b670b6b086b865b265a9b7b29686956495b9659265))).map Grid.toRows)
private def box12286_11_gram19_run0 : Option (Grid 12) := box12286_11_gram19_run0Rows.map Grid.ofRows
private theorem box12286_11_gram19_run0_eq : (box12286_11_gram17_right.bind (run row12286Orientation.signs 17 0xa17661a4a194a1729170a9b672b670b6b086b865b265a9b7b29686956495b9659265)) = box12286_11_gram19_run0 := by decide +kernel

private theorem box12286_11_gram19_run : box12286_11_gram17_right.bind (run row12286Orientation.signs 17 0xa17661a4a194a1729170a9b672b670b6b086b865b265a9b7b29686956495b9659265) = box12286_11_gram19_run0 :=
  box12286_11_gram19_run0_eq

def box12286_11_gram19 : Tree 12 := .close 17 0xa17661a4a194a1729170a9b672b670b6b086b865b265a9b7b29686956495b9659265
private theorem box12286_11_gram19_checked : box12286_11_gram19.checkToFrom row12286Orientation.signs (fun _ => false) box12286_11_gram17_right = true :=
  Tree.checkToFrom_close_eq box12286_11_gram19_run (by decide +kernel)

def box12286_11_gram17 : Tree 12 := .split 4 0xa7b6726161306320 5 6 (75268874786845) box12286_11_gram18 box12286_11_gram19
private theorem box12286_11_gram17_checked : box12286_11_gram17.checkToFrom row12286Orientation.signs (fun _ => false) box12286_11_gram11_right = true :=
  Tree.checkToFrom_split_eq box12286_11_gram17_run box12286_11_gram17_left_eq box12286_11_gram17_right_eq box12286_11_gram18_checked box12286_11_gram19_checked

def box12286_11_gram11 : Tree 12 := .split 19 0x2130321021303210213032103260213065826082905286958295926565825082506282959265 6 11 (-91237929001222) box12286_11_gram12 box12286_11_gram17
private theorem box12286_11_gram11_checked : box12286_11_gram11.checkToFrom row12286Orientation.signs (fun _ => false) box12286_11_gram10_left = true :=
  Tree.checkToFrom_split_eq box12286_11_gram11_run box12286_11_gram11_left_eq box12286_11_gram11_right_eq box12286_11_gram12_checked box12286_11_gram17_checked

private def box12286_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_11_gram10_right.bind (run row12286Orientation.signs 12 0x2130321021303210213032606082508664a5869582959265))).map Grid.toRows)
private def box12286_11_gram20_run0 : Option (Grid 12) := box12286_11_gram20_run0Rows.map Grid.ofRows
private theorem box12286_11_gram20_run0_eq : (box12286_11_gram10_right.bind (run row12286Orientation.signs 12 0x2130321021303210213032606082508664a5869582959265)) = box12286_11_gram20_run0 := by decide +kernel

private theorem box12286_11_gram20_run : box12286_11_gram10_right.bind (run row12286Orientation.signs 12 0x2130321021303210213032606082508664a5869582959265) = box12286_11_gram20_run0 :=
  box12286_11_gram20_run0_eq

private def box12286_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_11_gram20_run0 0 0 6 11 (-91237929001222) false).map Grid.toRows)
private def box12286_11_gram20_left : Option (Grid 12) := box12286_11_gram20_leftRows.map Grid.ofRows
private theorem box12286_11_gram20_left_eq : splitChild? row12286Orientation.signs box12286_11_gram20_run0 0 0 6 11 (-91237929001222) false = box12286_11_gram20_left := by decide +kernel

private def box12286_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_11_gram20_run0 0 0 6 11 (-91237929001222) true).map Grid.toRows)
private def box12286_11_gram20_right : Option (Grid 12) := box12286_11_gram20_rightRows.map Grid.ofRows
private theorem box12286_11_gram20_right_eq : splitChild? row12286Orientation.signs box12286_11_gram20_run0 0 0 6 11 (-91237929001222) true = box12286_11_gram20_right := by decide +kernel

private def box12286_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_11_gram20_left.bind (run row12286Orientation.signs 6 0x42a5a7b6a5b672b663203210))).map Grid.toRows)
private def box12286_11_gram21_run0 : Option (Grid 12) := box12286_11_gram21_run0Rows.map Grid.ofRows
private theorem box12286_11_gram21_run0_eq : (box12286_11_gram20_left.bind (run row12286Orientation.signs 6 0x42a5a7b6a5b672b663203210)) = box12286_11_gram21_run0 := by decide +kernel

private theorem box12286_11_gram21_run : box12286_11_gram20_left.bind (run row12286Orientation.signs 6 0x42a5a7b6a5b672b663203210) = box12286_11_gram21_run0 :=
  box12286_11_gram21_run0_eq

private def box12286_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_11_gram21_run0 0 0 5 6 (110690392624151) false).map Grid.toRows)
private def box12286_11_gram21_left : Option (Grid 12) := box12286_11_gram21_leftRows.map Grid.ofRows
private theorem box12286_11_gram21_left_eq : splitChild? row12286Orientation.signs box12286_11_gram21_run0 0 0 5 6 (110690392624151) false = box12286_11_gram21_left := by decide +kernel

private def box12286_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_11_gram21_run0 0 0 5 6 (110690392624151) true).map Grid.toRows)
private def box12286_11_gram21_right : Option (Grid 12) := box12286_11_gram21_rightRows.map Grid.ofRows
private theorem box12286_11_gram21_right_eq : splitChild? row12286Orientation.signs box12286_11_gram21_run0 0 0 5 6 (110690392624151) true = box12286_11_gram21_right := by decide +kernel

private def box12286_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_11_gram21_left.bind (run row12286Orientation.signs 32 0xa57375437562a3424271745142517241432121304310321074a6429653863286a37640656452514272617451425161302130632051203210508660825142213075b6429632868695829592655360))).map Grid.toRows)
private def box12286_11_gram22_run0 : Option (Grid 12) := box12286_11_gram22_run0Rows.map Grid.ofRows
private theorem box12286_11_gram22_run0_eq : (box12286_11_gram21_left.bind (run row12286Orientation.signs 32 0xa57375437562a3424271745142517241432121304310321074a6429653863286a37640656452514272617451425161302130632051203210508660825142213075b6429632868695829592655360)) = box12286_11_gram22_run0 := by decide +kernel

private def box12286_11_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_11_gram22_run0.bind (run row12286Orientation.signs 7 0xa57375437562a342427174514251))).map Grid.toRows)
private def box12286_11_gram22_run32 : Option (Grid 12) := box12286_11_gram22_run32Rows.map Grid.ofRows
private theorem box12286_11_gram22_run32_eq : (box12286_11_gram22_run0.bind (run row12286Orientation.signs 7 0xa57375437562a342427174514251)) = box12286_11_gram22_run32 := by decide +kernel

private theorem box12286_11_gram22_run : box12286_11_gram21_left.bind (run row12286Orientation.signs 39 0xa57375437562a3424271745142517241432121304310321074a6429653863286a37640656452514272617451425161302130632051203210508660825142213075b6429632868695829592655360) = box12286_11_gram22_run32 :=
  run_from_eq row12286Orientation.signs 32 7 0xa57375437562a3424271745142517241432121304310321074a6429653863286a37640656452514272617451425161302130632051203210508660825142213075b6429632868695829592655360 box12286_11_gram22_run0_eq (box12286_11_gram22_run32_eq)

def box12286_11_gram22 : Tree 12 := .close 39 0xa57375437562a3424271745142517241432121304310321074a6429653863286a37640656452514272617451425161302130632051203210508660825142213075b6429632868695829592655360
private theorem box12286_11_gram22_checked : box12286_11_gram22.checkToFrom row12286Orientation.signs (fun _ => false) box12286_11_gram21_left = true :=
  Tree.checkToFrom_close_eq box12286_11_gram22_run (by decide +kernel)

private def box12286_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_11_gram21_right.bind (run row12286Orientation.signs 17 0x51a771a55174a154514221305120a5b675b674a642963286508664a5869582959265))).map Grid.toRows)
private def box12286_11_gram23_run0 : Option (Grid 12) := box12286_11_gram23_run0Rows.map Grid.ofRows
private theorem box12286_11_gram23_run0_eq : (box12286_11_gram21_right.bind (run row12286Orientation.signs 17 0x51a771a55174a154514221305120a5b675b674a642963286508664a5869582959265)) = box12286_11_gram23_run0 := by decide +kernel

private theorem box12286_11_gram23_run : box12286_11_gram21_right.bind (run row12286Orientation.signs 17 0x51a771a55174a154514221305120a5b675b674a642963286508664a5869582959265) = box12286_11_gram23_run0 :=
  box12286_11_gram23_run0_eq

def box12286_11_gram23 : Tree 12 := .close 17 0x51a771a55174a154514221305120a5b675b674a642963286508664a5869582959265
private theorem box12286_11_gram23_checked : box12286_11_gram23.checkToFrom row12286Orientation.signs (fun _ => false) box12286_11_gram21_right = true :=
  Tree.checkToFrom_close_eq box12286_11_gram23_run (by decide +kernel)

def box12286_11_gram21 : Tree 12 := .split 6 0x42a5a7b6a5b672b663203210 5 6 (110690392624151) box12286_11_gram22 box12286_11_gram23
private theorem box12286_11_gram21_checked : box12286_11_gram21.checkToFrom row12286Orientation.signs (fun _ => false) box12286_11_gram20_left = true :=
  Tree.checkToFrom_split_eq box12286_11_gram21_run box12286_11_gram21_left_eq box12286_11_gram21_right_eq box12286_11_gram22_checked box12286_11_gram23_checked

private def box12286_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_11_gram20_right.bind (run row12286Orientation.signs 2 0xa7b66320))).map Grid.toRows)
private def box12286_11_gram24_run0 : Option (Grid 12) := box12286_11_gram24_run0Rows.map Grid.ofRows
private theorem box12286_11_gram24_run0_eq : (box12286_11_gram20_right.bind (run row12286Orientation.signs 2 0xa7b66320)) = box12286_11_gram24_run0 := by decide +kernel

private theorem box12286_11_gram24_run : box12286_11_gram20_right.bind (run row12286Orientation.signs 2 0xa7b66320) = box12286_11_gram24_run0 :=
  box12286_11_gram24_run0_eq

private def box12286_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_11_gram24_run0 0 0 5 6 (110690392624151) false).map Grid.toRows)
private def box12286_11_gram24_left : Option (Grid 12) := box12286_11_gram24_leftRows.map Grid.ofRows
private theorem box12286_11_gram24_left_eq : splitChild? row12286Orientation.signs box12286_11_gram24_run0 0 0 5 6 (110690392624151) false = box12286_11_gram24_left := by decide +kernel

private def box12286_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_11_gram24_run0 0 0 5 6 (110690392624151) true).map Grid.toRows)
private def box12286_11_gram24_right : Option (Grid 12) := box12286_11_gram24_rightRows.map Grid.ofRows
private theorem box12286_11_gram24_right_eq : splitChild? row12286Orientation.signs box12286_11_gram24_run0 0 0 5 6 (110690392624151) true = box12286_11_gram24_right := by decide +kernel

private def box12286_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_11_gram24_left.bind (run row12286Orientation.signs 32 0xa17661546453a14251424251432161302130632043103210538632864265406564525142425140312130632051203210508660825142429632868695829592655360))).map Grid.toRows)
private def box12286_11_gram25_run0 : Option (Grid 12) := box12286_11_gram25_run0Rows.map Grid.ofRows
private theorem box12286_11_gram25_run0_eq : (box12286_11_gram24_left.bind (run row12286Orientation.signs 32 0xa17661546453a14251424251432161302130632043103210538632864265406564525142425140312130632051203210508660825142429632868695829592655360)) = box12286_11_gram25_run0 := by decide +kernel

private def box12286_11_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_11_gram25_run0.bind (run row12286Orientation.signs 1 0xa176))).map Grid.toRows)
private def box12286_11_gram25_run32 : Option (Grid 12) := box12286_11_gram25_run32Rows.map Grid.ofRows
private theorem box12286_11_gram25_run32_eq : (box12286_11_gram25_run0.bind (run row12286Orientation.signs 1 0xa176)) = box12286_11_gram25_run32 := by decide +kernel

private theorem box12286_11_gram25_run : box12286_11_gram24_left.bind (run row12286Orientation.signs 33 0xa17661546453a14251424251432161302130632043103210538632864265406564525142425140312130632051203210508660825142429632868695829592655360) = box12286_11_gram25_run32 :=
  run_from_eq row12286Orientation.signs 32 1 0xa17661546453a14251424251432161302130632043103210538632864265406564525142425140312130632051203210508660825142429632868695829592655360 box12286_11_gram25_run0_eq (box12286_11_gram25_run32_eq)

def box12286_11_gram25 : Tree 12 := .close 33 0xa17661546453a14251424251432161302130632043103210538632864265406564525142425140312130632051203210508660825142429632868695829592655360
private theorem box12286_11_gram25_checked : box12286_11_gram25.checkToFrom row12286Orientation.signs (fun _ => false) box12286_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box12286_11_gram25_run (by decide +kernel)

private def box12286_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_11_gram24_right.bind (run row12286Orientation.signs 9 0x863263203210608221303286869582959265))).map Grid.toRows)
private def box12286_11_gram26_run0 : Option (Grid 12) := box12286_11_gram26_run0Rows.map Grid.ofRows
private theorem box12286_11_gram26_run0_eq : (box12286_11_gram24_right.bind (run row12286Orientation.signs 9 0x863263203210608221303286869582959265)) = box12286_11_gram26_run0 := by decide +kernel

private theorem box12286_11_gram26_run : box12286_11_gram24_right.bind (run row12286Orientation.signs 9 0x863263203210608221303286869582959265) = box12286_11_gram26_run0 :=
  box12286_11_gram26_run0_eq

def box12286_11_gram26 : Tree 12 := .close 9 0x863263203210608221303286869582959265
private theorem box12286_11_gram26_checked : box12286_11_gram26.checkToFrom row12286Orientation.signs (fun _ => false) box12286_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box12286_11_gram26_run (by decide +kernel)

def box12286_11_gram24 : Tree 12 := .split 2 0xa7b66320 5 6 (110690392624151) box12286_11_gram25 box12286_11_gram26
private theorem box12286_11_gram24_checked : box12286_11_gram24.checkToFrom row12286Orientation.signs (fun _ => false) box12286_11_gram20_right = true :=
  Tree.checkToFrom_split_eq box12286_11_gram24_run box12286_11_gram24_left_eq box12286_11_gram24_right_eq box12286_11_gram25_checked box12286_11_gram26_checked

def box12286_11_gram20 : Tree 12 := .split 12 0x2130321021303210213032606082508664a5869582959265 6 11 (-91237929001222) box12286_11_gram21 box12286_11_gram24
private theorem box12286_11_gram20_checked : box12286_11_gram20.checkToFrom row12286Orientation.signs (fun _ => false) box12286_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box12286_11_gram20_run box12286_11_gram20_left_eq box12286_11_gram20_right_eq box12286_11_gram21_checked box12286_11_gram24_checked

def box12286_11_gram10 : Tree 12 := .split 0 0x0 5 6 (91906655816543) box12286_11_gram11 box12286_11_gram20
private theorem box12286_11_gram10_checked : box12286_11_gram10.checkToFrom row12286Orientation.signs (fun _ => false) box12286_11_gram9_left = true :=
  Tree.checkToFrom_split_eq box12286_11_gram10_run box12286_11_gram10_left_eq box12286_11_gram10_right_eq box12286_11_gram11_checked box12286_11_gram20_checked

private def box12286_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_11_gram9_right.bind (run row12286Orientation.signs 4 0xb6a7a7b6b6a7a7b6))).map Grid.toRows)
private def box12286_11_gram27_run0 : Option (Grid 12) := box12286_11_gram27_run0Rows.map Grid.ofRows
private theorem box12286_11_gram27_run0_eq : (box12286_11_gram9_right.bind (run row12286Orientation.signs 4 0xb6a7a7b6b6a7a7b6)) = box12286_11_gram27_run0 := by decide +kernel

private theorem box12286_11_gram27_run : box12286_11_gram9_right.bind (run row12286Orientation.signs 4 0xb6a7a7b6b6a7a7b6) = box12286_11_gram27_run0 :=
  box12286_11_gram27_run0_eq

def box12286_11_gram27 : Tree 12 := .close 4 0xb6a7a7b6b6a7a7b6
private theorem box12286_11_gram27_checked : box12286_11_gram27.checkToFrom row12286Orientation.signs (fun _ => false) box12286_11_gram9_right = true :=
  Tree.checkToFrom_close_eq box12286_11_gram27_run (by decide +kernel)

def box12286_11_gram9 : Tree 12 := .split 0 0x0 6 11 (-69323942802514) box12286_11_gram10 box12286_11_gram27
private theorem box12286_11_gram9_checked : box12286_11_gram9.checkToFrom row12286Orientation.signs (fun _ => false) box12286_11_gram8_left = true :=
  Tree.checkToFrom_split_eq box12286_11_gram9_run box12286_11_gram9_left_eq box12286_11_gram9_right_eq box12286_11_gram10_checked box12286_11_gram27_checked

private def box12286_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_11_gram8_right.bind (run row12286Orientation.signs 2 0x64a5a765))).map Grid.toRows)
private def box12286_11_gram28_run0 : Option (Grid 12) := box12286_11_gram28_run0Rows.map Grid.ofRows
private theorem box12286_11_gram28_run0_eq : (box12286_11_gram8_right.bind (run row12286Orientation.signs 2 0x64a5a765)) = box12286_11_gram28_run0 := by decide +kernel

private theorem box12286_11_gram28_run : box12286_11_gram8_right.bind (run row12286Orientation.signs 2 0x64a5a765) = box12286_11_gram28_run0 :=
  box12286_11_gram28_run0_eq

private def box12286_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_11_gram28_run0 0 0 6 11 (-69323942802514) false).map Grid.toRows)
private def box12286_11_gram28_left : Option (Grid 12) := box12286_11_gram28_leftRows.map Grid.ofRows
private theorem box12286_11_gram28_left_eq : splitChild? row12286Orientation.signs box12286_11_gram28_run0 0 0 6 11 (-69323942802514) false = box12286_11_gram28_left := by decide +kernel

private def box12286_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_11_gram28_run0 0 0 6 11 (-69323942802514) true).map Grid.toRows)
private def box12286_11_gram28_right : Option (Grid 12) := box12286_11_gram28_rightRows.map Grid.ofRows
private theorem box12286_11_gram28_right_eq : splitChild? row12286Orientation.signs box12286_11_gram28_run0 0 0 6 11 (-69323942802514) true = box12286_11_gram28_right := by decide +kernel

private def box12286_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_11_gram28_left.bind (run row12286Orientation.signs 32 0x60316130631063b7b385b86561a460825362a142a132a32132606130213063203210a3b7429692b542a586958295b385b865b265926560825362a1425360326021306320321065b9a5b64296508642a5b69586958295b985b865926560823260213065b9a5b692b5b69586958295b985b865b26592656082326065b992b586958295b985b865b2659265608265b992b586958295b985b865b265926565b9b985b865))).map Grid.toRows)
private def box12286_11_gram29_run0 : Option (Grid 12) := box12286_11_gram29_run0Rows.map Grid.ofRows
private theorem box12286_11_gram29_run0_eq : (box12286_11_gram28_left.bind (run row12286Orientation.signs 32 0x60316130631063b7b385b86561a460825362a142a132a32132606130213063203210a3b7429692b542a586958295b385b865b265926560825362a1425360326021306320321065b9a5b64296508642a5b69586958295b985b865926560823260213065b9a5b692b5b69586958295b985b865b26592656082326065b992b586958295b985b865b2659265608265b992b586958295b985b865b265926565b9b985b865)) = box12286_11_gram29_run0 := by decide +kernel

private def box12286_11_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_11_gram29_run0.bind (run row12286Orientation.signs 32 0x60316130631063b7b385b86561a460825362a142a132a32132606130213063203210a3b7429692b542a586958295b385b865b265926560825362a1425360326021306320321065b9a5b64296508642a5b69586958295b985b8659265608232602130))).map Grid.toRows)
private def box12286_11_gram29_run32 : Option (Grid 12) := box12286_11_gram29_run32Rows.map Grid.ofRows
private theorem box12286_11_gram29_run32_eq : (box12286_11_gram29_run0.bind (run row12286Orientation.signs 32 0x60316130631063b7b385b86561a460825362a142a132a32132606130213063203210a3b7429692b542a586958295b385b865b265926560825362a1425360326021306320321065b9a5b64296508642a5b69586958295b985b8659265608232602130)) = box12286_11_gram29_run32 := by decide +kernel

private def box12286_11_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_11_gram29_run32.bind (run row12286Orientation.signs 17 0x60316130631063b7b385b86561a460825362a142a132a32132606130213063203210))).map Grid.toRows)
private def box12286_11_gram29_run64 : Option (Grid 12) := box12286_11_gram29_run64Rows.map Grid.ofRows
private theorem box12286_11_gram29_run64_eq : (box12286_11_gram29_run32.bind (run row12286Orientation.signs 17 0x60316130631063b7b385b86561a460825362a142a132a32132606130213063203210)) = box12286_11_gram29_run64 := by decide +kernel

private theorem box12286_11_gram29_run : box12286_11_gram28_left.bind (run row12286Orientation.signs 81 0x60316130631063b7b385b86561a460825362a142a132a32132606130213063203210a3b7429692b542a586958295b385b865b265926560825362a1425360326021306320321065b9a5b64296508642a5b69586958295b985b865926560823260213065b9a5b692b5b69586958295b985b865b26592656082326065b992b586958295b985b865b2659265608265b992b586958295b985b865b265926565b9b985b865) = box12286_11_gram29_run64 :=
  run_from_eq row12286Orientation.signs 32 49 0x60316130631063b7b385b86561a460825362a142a132a32132606130213063203210a3b7429692b542a586958295b385b865b265926560825362a1425360326021306320321065b9a5b64296508642a5b69586958295b985b865926560823260213065b9a5b692b5b69586958295b985b865b26592656082326065b992b586958295b985b865b2659265608265b992b586958295b985b865b265926565b9b985b865 box12286_11_gram29_run0_eq (run_from_eq row12286Orientation.signs 32 17 0x60316130631063b7b385b86561a460825362a142a132a32132606130213063203210a3b7429692b542a586958295b385b865b265926560825362a1425360326021306320321065b9a5b64296508642a5b69586958295b985b8659265608232602130 box12286_11_gram29_run32_eq (box12286_11_gram29_run64_eq))

def box12286_11_gram29 : Tree 12 := .close 81 0x60316130631063b7b385b86561a460825362a142a132a32132606130213063203210a3b7429692b542a586958295b385b865b265926560825362a1425360326021306320321065b9a5b64296508642a5b69586958295b985b865926560823260213065b9a5b692b5b69586958295b985b865b26592656082326065b992b586958295b985b865b2659265608265b992b586958295b985b865b265926565b9b985b865
private theorem box12286_11_gram29_checked : box12286_11_gram29.checkToFrom row12286Orientation.signs (fun _ => false) box12286_11_gram28_left = true :=
  Tree.checkToFrom_close_eq box12286_11_gram29_run (by decide +kernel)

private def box12286_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_11_gram28_right.bind (run row12286Orientation.signs 4 0xb6a7a7b6b6a7a7b6))).map Grid.toRows)
private def box12286_11_gram30_run0 : Option (Grid 12) := box12286_11_gram30_run0Rows.map Grid.ofRows
private theorem box12286_11_gram30_run0_eq : (box12286_11_gram28_right.bind (run row12286Orientation.signs 4 0xb6a7a7b6b6a7a7b6)) = box12286_11_gram30_run0 := by decide +kernel

private theorem box12286_11_gram30_run : box12286_11_gram28_right.bind (run row12286Orientation.signs 4 0xb6a7a7b6b6a7a7b6) = box12286_11_gram30_run0 :=
  box12286_11_gram30_run0_eq

def box12286_11_gram30 : Tree 12 := .close 4 0xb6a7a7b6b6a7a7b6
private theorem box12286_11_gram30_checked : box12286_11_gram30.checkToFrom row12286Orientation.signs (fun _ => false) box12286_11_gram28_right = true :=
  Tree.checkToFrom_close_eq box12286_11_gram30_run (by decide +kernel)

def box12286_11_gram28 : Tree 12 := .split 2 0x64a5a765 6 11 (-69323942802514) box12286_11_gram29 box12286_11_gram30
private theorem box12286_11_gram28_checked : box12286_11_gram28.checkToFrom row12286Orientation.signs (fun _ => false) box12286_11_gram8_right = true :=
  Tree.checkToFrom_split_eq box12286_11_gram28_run box12286_11_gram28_left_eq box12286_11_gram28_right_eq box12286_11_gram29_checked box12286_11_gram30_checked

def box12286_11_gram8 : Tree 12 := .split 1 0x3210 5 6 (129474129431759) box12286_11_gram9 box12286_11_gram28
private theorem box12286_11_gram8_checked : box12286_11_gram8.checkToFrom row12286Orientation.signs (fun _ => false) box12286_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box12286_11_gram8_run box12286_11_gram8_left_eq box12286_11_gram8_right_eq box12286_11_gram9_checked box12286_11_gram28_checked

def box12286_11_gram0 : Tree 12 := .split 10 0x213032102130321021303260321074b965a26082 6 11 (-113151915199930) box12286_11_gram1 box12286_11_gram8
private theorem box12286_11_gram0_checked : box12286_11_gram0.checkToFrom row12286Orientation.signs (fun _ => false) box12286_11_start = true :=
  Tree.checkToFrom_split_eq box12286_11_gram0_run box12286_11_gram0_left_eq box12286_11_gram0_right_eq box12286_11_gram1_checked box12286_11_gram8_checked

def box12286_11 : CoherenceTree 12 := .box box12286_11_gram0

theorem box12286_11_checked : box12286_11.withAngles row12286Pattern row12286Orientation.signs row12286Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12286Pattern) (s := row12286Orientation.signs) (cuts := row12286Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box12286_11_gram0)
    box12286_11_start_eq box12286_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
