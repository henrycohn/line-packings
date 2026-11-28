module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box09.Bounds

/-! # Gram checks for row 12112 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_9_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram338_left.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_9_gram339_run0 : Option (Grid 12) := box12112_9_gram339_run0Rows.map Grid.ofRows
private theorem box12112_9_gram339_run0_eq : (box12112_9_gram338_left.bind (run row12112Orientation.signs 1 0x8652)) = box12112_9_gram339_run0 := by decide +kernel

private theorem box12112_9_gram339_run : box12112_9_gram338_left.bind (run row12112Orientation.signs 1 0x8652) = box12112_9_gram339_run0 :=
  box12112_9_gram339_run0_eq

private def box12112_9_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram339_run0 0 0 2 3 (47839715449381) false).map Grid.toRows)
private def box12112_9_gram339_left : Option (Grid 12) := box12112_9_gram339_leftRows.map Grid.ofRows
private theorem box12112_9_gram339_left_eq : splitChild? row12112Orientation.signs box12112_9_gram339_run0 0 0 2 3 (47839715449381) false = box12112_9_gram339_left := by decide +kernel

private def box12112_9_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram339_run0 0 0 2 3 (47839715449381) true).map Grid.toRows)
private def box12112_9_gram339_right : Option (Grid 12) := box12112_9_gram339_rightRows.map Grid.ofRows
private theorem box12112_9_gram339_right_eq : splitChild? row12112Orientation.signs box12112_9_gram339_run0 0 0 2 3 (47839715449381) true = box12112_9_gram339_right := by decide +kernel

private def box12112_9_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram339_left.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_9_gram340_run0 : Option (Grid 12) := box12112_9_gram340_run0Rows.map Grid.ofRows
private theorem box12112_9_gram340_run0_eq : (box12112_9_gram339_left.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_9_gram340_run0 := by decide +kernel

private theorem box12112_9_gram340_run : box12112_9_gram339_left.bind (run row12112Orientation.signs 2 0x72832130) = box12112_9_gram340_run0 :=
  box12112_9_gram340_run0_eq

private def box12112_9_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram340_run0 0 0 3 6 (37138344233359) false).map Grid.toRows)
private def box12112_9_gram340_left : Option (Grid 12) := box12112_9_gram340_leftRows.map Grid.ofRows
private theorem box12112_9_gram340_left_eq : splitChild? row12112Orientation.signs box12112_9_gram340_run0 0 0 3 6 (37138344233359) false = box12112_9_gram340_left := by decide +kernel

private def box12112_9_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram340_run0 0 0 3 6 (37138344233359) true).map Grid.toRows)
private def box12112_9_gram340_right : Option (Grid 12) := box12112_9_gram340_rightRows.map Grid.ofRows
private theorem box12112_9_gram340_right_eq : splitChild? row12112Orientation.signs box12112_9_gram340_run0 0 0 3 6 (37138344233359) true = box12112_9_gram340_right := by decide +kernel

private def box12112_9_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram340_left.bind (run row12112Orientation.signs 5 0xb2635163516265326132))).map Grid.toRows)
private def box12112_9_gram341_run0 : Option (Grid 12) := box12112_9_gram341_run0Rows.map Grid.ofRows
private theorem box12112_9_gram341_run0_eq : (box12112_9_gram340_left.bind (run row12112Orientation.signs 5 0xb2635163516265326132)) = box12112_9_gram341_run0 := by decide +kernel

private theorem box12112_9_gram341_run : box12112_9_gram340_left.bind (run row12112Orientation.signs 5 0xb2635163516265326132) = box12112_9_gram341_run0 :=
  box12112_9_gram341_run0_eq

private def box12112_9_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram341_run0 0 0 2 8 (-182236180419091) false).map Grid.toRows)
private def box12112_9_gram341_left : Option (Grid 12) := box12112_9_gram341_leftRows.map Grid.ofRows
private theorem box12112_9_gram341_left_eq : splitChild? row12112Orientation.signs box12112_9_gram341_run0 0 0 2 8 (-182236180419091) false = box12112_9_gram341_left := by decide +kernel

private def box12112_9_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram341_run0 0 0 2 8 (-182236180419091) true).map Grid.toRows)
private def box12112_9_gram341_right : Option (Grid 12) := box12112_9_gram341_rightRows.map Grid.ofRows
private theorem box12112_9_gram341_right_eq : splitChild? row12112Orientation.signs box12112_9_gram341_run0 0 0 2 8 (-182236180419091) true = box12112_9_gram341_right := by decide +kernel

private def box12112_9_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram341_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_9_gram342_run0 : Option (Grid 12) := box12112_9_gram342_run0Rows.map Grid.ofRows
private theorem box12112_9_gram342_run0_eq : (box12112_9_gram341_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_9_gram342_run0 := by decide +kernel

private theorem box12112_9_gram342_run : box12112_9_gram341_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_9_gram342_run0 :=
  box12112_9_gram342_run0_eq

def box12112_9_gram342 : Tree 12 := .close 1 0x8120
private theorem box12112_9_gram342_checked : box12112_9_gram342.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram341_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram342_run (by decide +kernel)

private def box12112_9_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram341_right.bind (run row12112Orientation.signs 4 0x7285756376838632))).map Grid.toRows)
private def box12112_9_gram343_run0 : Option (Grid 12) := box12112_9_gram343_run0Rows.map Grid.ofRows
private theorem box12112_9_gram343_run0_eq : (box12112_9_gram341_right.bind (run row12112Orientation.signs 4 0x7285756376838632)) = box12112_9_gram343_run0 := by decide +kernel

private theorem box12112_9_gram343_run : box12112_9_gram341_right.bind (run row12112Orientation.signs 4 0x7285756376838632) = box12112_9_gram343_run0 :=
  box12112_9_gram343_run0_eq

private def box12112_9_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram343_run0 0 0 2 3 (33141860044932) false).map Grid.toRows)
private def box12112_9_gram343_left : Option (Grid 12) := box12112_9_gram343_leftRows.map Grid.ofRows
private theorem box12112_9_gram343_left_eq : splitChild? row12112Orientation.signs box12112_9_gram343_run0 0 0 2 3 (33141860044932) false = box12112_9_gram343_left := by decide +kernel

private def box12112_9_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram343_run0 0 0 2 3 (33141860044932) true).map Grid.toRows)
private def box12112_9_gram343_right : Option (Grid 12) := box12112_9_gram343_rightRows.map Grid.ofRows
private theorem box12112_9_gram343_right_eq : splitChild? row12112Orientation.signs box12112_9_gram343_run0 0 0 2 3 (33141860044932) true = box12112_9_gram343_right := by decide +kernel

private def box12112_9_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram343_left.bind (run row12112Orientation.signs 10 0x75327285b1657532421072857283753251322130))).map Grid.toRows)
private def box12112_9_gram344_run0 : Option (Grid 12) := box12112_9_gram344_run0Rows.map Grid.ofRows
private theorem box12112_9_gram344_run0_eq : (box12112_9_gram343_left.bind (run row12112Orientation.signs 10 0x75327285b1657532421072857283753251322130)) = box12112_9_gram344_run0 := by decide +kernel

private theorem box12112_9_gram344_run : box12112_9_gram343_left.bind (run row12112Orientation.signs 10 0x75327285b1657532421072857283753251322130) = box12112_9_gram344_run0 :=
  box12112_9_gram344_run0_eq

private def box12112_9_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram344_run0 0 0 3 6 (25102864344801) false).map Grid.toRows)
private def box12112_9_gram344_left : Option (Grid 12) := box12112_9_gram344_leftRows.map Grid.ofRows
private theorem box12112_9_gram344_left_eq : splitChild? row12112Orientation.signs box12112_9_gram344_run0 0 0 3 6 (25102864344801) false = box12112_9_gram344_left := by decide +kernel

private def box12112_9_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram344_run0 0 0 3 6 (25102864344801) true).map Grid.toRows)
private def box12112_9_gram344_right : Option (Grid 12) := box12112_9_gram344_rightRows.map Grid.ofRows
private theorem box12112_9_gram344_right_eq : splitChild? row12112Orientation.signs box12112_9_gram344_run0 0 0 3 6 (25102864344801) true = box12112_9_gram344_right := by decide +kernel

private def box12112_9_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram344_left.bind (run row12112Orientation.signs 20 0xa8b5b563b263b372b83254bab563b263b372b263b372b263b372b263b372b2635163b37265326132))).map Grid.toRows)
private def box12112_9_gram345_run0 : Option (Grid 12) := box12112_9_gram345_run0Rows.map Grid.ofRows
private theorem box12112_9_gram345_run0_eq : (box12112_9_gram344_left.bind (run row12112Orientation.signs 20 0xa8b5b563b263b372b83254bab563b263b372b263b372b263b372b263b372b2635163b37265326132)) = box12112_9_gram345_run0 := by decide +kernel

private theorem box12112_9_gram345_run : box12112_9_gram344_left.bind (run row12112Orientation.signs 20 0xa8b5b563b263b372b83254bab563b263b372b263b372b263b372b263b372b2635163b37265326132) = box12112_9_gram345_run0 :=
  box12112_9_gram345_run0_eq

private def box12112_9_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram345_run0 0 0 2 8 (-170536739292048) false).map Grid.toRows)
private def box12112_9_gram345_left : Option (Grid 12) := box12112_9_gram345_leftRows.map Grid.ofRows
private theorem box12112_9_gram345_left_eq : splitChild? row12112Orientation.signs box12112_9_gram345_run0 0 0 2 8 (-170536739292048) false = box12112_9_gram345_left := by decide +kernel

private def box12112_9_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram345_run0 0 0 2 8 (-170536739292048) true).map Grid.toRows)
private def box12112_9_gram345_right : Option (Grid 12) := box12112_9_gram345_rightRows.map Grid.ofRows
private theorem box12112_9_gram345_right_eq : splitChild? row12112Orientation.signs box12112_9_gram345_run0 0 0 2 8 (-170536739292048) true = box12112_9_gram345_right := by decide +kernel

private def box12112_9_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram345_left.bind (run row12112Orientation.signs 28 0x51bab1a5b5635163b372a172b1327132a721a2b85386a8b572857563b2638653a7b2b372a7b5a2857285768375837283b5635382b8328632))).map Grid.toRows)
private def box12112_9_gram346_run0 : Option (Grid 12) := box12112_9_gram346_run0Rows.map Grid.ofRows
private theorem box12112_9_gram346_run0_eq : (box12112_9_gram345_left.bind (run row12112Orientation.signs 28 0x51bab1a5b5635163b372a172b1327132a721a2b85386a8b572857563b2638653a7b2b372a7b5a2857285768375837283b5635382b8328632)) = box12112_9_gram346_run0 := by decide +kernel

private theorem box12112_9_gram346_run : box12112_9_gram345_left.bind (run row12112Orientation.signs 28 0x51bab1a5b5635163b372a172b1327132a721a2b85386a8b572857563b2638653a7b2b372a7b5a2857285768375837283b5635382b8328632) = box12112_9_gram346_run0 :=
  box12112_9_gram346_run0_eq

def box12112_9_gram346 : Tree 12 := .close 28 0x51bab1a5b5635163b372a172b1327132a721a2b85386a8b572857563b2638653a7b2b372a7b5a2857285768375837283b5635382b8328632
private theorem box12112_9_gram346_checked : box12112_9_gram346.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram345_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram346_run (by decide +kernel)

private def box12112_9_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram345_right.bind (run row12112Orientation.signs 32 0x65415431431054ba51bab1a5b56343b2a172b432b13271324251403154baa285a7b243b2b372b4324251431054baa8b5a7b5a2857285b563b263b37275324051a8b572855082b832))).map Grid.toRows)
private def box12112_9_gram347_run0 : Option (Grid 12) := box12112_9_gram347_run0Rows.map Grid.ofRows
private theorem box12112_9_gram347_run0_eq : (box12112_9_gram345_right.bind (run row12112Orientation.signs 32 0x65415431431054ba51bab1a5b56343b2a172b432b13271324251403154baa285a7b243b2b372b4324251431054baa8b5a7b5a2857285b563b263b37275324051a8b572855082b832)) = box12112_9_gram347_run0 := by decide +kernel

private def box12112_9_gram347_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram347_run0.bind (run row12112Orientation.signs 4 0x65415431431054ba))).map Grid.toRows)
private def box12112_9_gram347_run32 : Option (Grid 12) := box12112_9_gram347_run32Rows.map Grid.ofRows
private theorem box12112_9_gram347_run32_eq : (box12112_9_gram347_run0.bind (run row12112Orientation.signs 4 0x65415431431054ba)) = box12112_9_gram347_run32 := by decide +kernel

private theorem box12112_9_gram347_run : box12112_9_gram345_right.bind (run row12112Orientation.signs 36 0x65415431431054ba51bab1a5b56343b2a172b432b13271324251403154baa285a7b243b2b372b4324251431054baa8b5a7b5a2857285b563b263b37275324051a8b572855082b832) = box12112_9_gram347_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x65415431431054ba51bab1a5b56343b2a172b432b13271324251403154baa285a7b243b2b372b4324251431054baa8b5a7b5a2857285b563b263b37275324051a8b572855082b832 box12112_9_gram347_run0_eq (box12112_9_gram347_run32_eq)

def box12112_9_gram347 : Tree 12 := .close 36 0x65415431431054ba51bab1a5b56343b2a172b432b13271324251403154baa285a7b243b2b372b4324251431054baa8b5a7b5a2857285b563b263b37275324051a8b572855082b832
private theorem box12112_9_gram347_checked : box12112_9_gram347.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram345_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram347_run (by decide +kernel)

def box12112_9_gram345 : Tree 12 := .split 20 0xa8b5b563b263b372b83254bab563b263b372b263b372b263b372b263b372b2635163b37265326132 2 8 (-170536739292048) box12112_9_gram346 box12112_9_gram347
private theorem box12112_9_gram345_checked : box12112_9_gram345.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram344_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram345_run box12112_9_gram345_left_eq box12112_9_gram345_right_eq box12112_9_gram346_checked box12112_9_gram347_checked

private def box12112_9_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram344_right.bind (run row12112Orientation.signs 17 0x425154baa8b5b563b263b372b832b263b372b263b372b263b372b263516365326132))).map Grid.toRows)
private def box12112_9_gram348_run0 : Option (Grid 12) := box12112_9_gram348_run0Rows.map Grid.ofRows
private theorem box12112_9_gram348_run0_eq : (box12112_9_gram344_right.bind (run row12112Orientation.signs 17 0x425154baa8b5b563b263b372b832b263b372b263b372b263b372b263516365326132)) = box12112_9_gram348_run0 := by decide +kernel

private theorem box12112_9_gram348_run : box12112_9_gram344_right.bind (run row12112Orientation.signs 17 0x425154baa8b5b563b263b372b832b263b372b263b372b263b372b263516365326132) = box12112_9_gram348_run0 :=
  box12112_9_gram348_run0_eq

private def box12112_9_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram348_run0 0 0 2 8 (-170536739292048) false).map Grid.toRows)
private def box12112_9_gram348_left : Option (Grid 12) := box12112_9_gram348_leftRows.map Grid.ofRows
private theorem box12112_9_gram348_left_eq : splitChild? row12112Orientation.signs box12112_9_gram348_run0 0 0 2 8 (-170536739292048) false = box12112_9_gram348_left := by decide +kernel

private def box12112_9_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram348_run0 0 0 2 8 (-170536739292048) true).map Grid.toRows)
private def box12112_9_gram348_right : Option (Grid 12) := box12112_9_gram348_rightRows.map Grid.ofRows
private theorem box12112_9_gram348_right_eq : splitChild? row12112Orientation.signs box12112_9_gram348_run0 0 0 2 8 (-170536739292048) true = box12112_9_gram348_right := by decide +kernel

private def box12112_9_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram348_left.bind (run row12112Orientation.signs 18 0x51bab1a5b5635163b372a172b1327132a7b25386a7b5a285728575837283865353828632))).map Grid.toRows)
private def box12112_9_gram349_run0 : Option (Grid 12) := box12112_9_gram349_run0Rows.map Grid.ofRows
private theorem box12112_9_gram349_run0_eq : (box12112_9_gram348_left.bind (run row12112Orientation.signs 18 0x51bab1a5b5635163b372a172b1327132a7b25386a7b5a285728575837283865353828632)) = box12112_9_gram349_run0 := by decide +kernel

private theorem box12112_9_gram349_run : box12112_9_gram348_left.bind (run row12112Orientation.signs 18 0x51bab1a5b5635163b372a172b1327132a7b25386a7b5a285728575837283865353828632) = box12112_9_gram349_run0 :=
  box12112_9_gram349_run0_eq

def box12112_9_gram349 : Tree 12 := .close 18 0x51bab1a5b5635163b372a172b1327132a7b25386a7b5a285728575837283865353828632
private theorem box12112_9_gram349_checked : box12112_9_gram349.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram348_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram349_run (by decide +kernel)

private def box12112_9_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram348_right.bind (run row12112Orientation.signs 24 0x51bab1a4b432b132a132a3414310a3b543b2b372a17271324251403154baa3b6a7b5a285b563b26343b2b37275327285))).map Grid.toRows)
private def box12112_9_gram350_run0 : Option (Grid 12) := box12112_9_gram350_run0Rows.map Grid.ofRows
private theorem box12112_9_gram350_run0_eq : (box12112_9_gram348_right.bind (run row12112Orientation.signs 24 0x51bab1a4b432b132a132a3414310a3b543b2b372a17271324251403154baa3b6a7b5a285b563b26343b2b37275327285)) = box12112_9_gram350_run0 := by decide +kernel

private theorem box12112_9_gram350_run : box12112_9_gram348_right.bind (run row12112Orientation.signs 24 0x51bab1a4b432b132a132a3414310a3b543b2b372a17271324251403154baa3b6a7b5a285b563b26343b2b37275327285) = box12112_9_gram350_run0 :=
  box12112_9_gram350_run0_eq

def box12112_9_gram350 : Tree 12 := .close 24 0x51bab1a4b432b132a132a3414310a3b543b2b372a17271324251403154baa3b6a7b5a285b563b26343b2b37275327285
private theorem box12112_9_gram350_checked : box12112_9_gram350.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram348_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram350_run (by decide +kernel)

def box12112_9_gram348 : Tree 12 := .split 17 0x425154baa8b5b563b263b372b832b263b372b263b372b263b372b263516365326132 2 8 (-170536739292048) box12112_9_gram349 box12112_9_gram350
private theorem box12112_9_gram348_checked : box12112_9_gram348.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram344_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram348_run box12112_9_gram348_left_eq box12112_9_gram348_right_eq box12112_9_gram349_checked box12112_9_gram350_checked

def box12112_9_gram344 : Tree 12 := .split 10 0x75327285b1657532421072857283753251322130 3 6 (25102864344801) box12112_9_gram345 box12112_9_gram348
private theorem box12112_9_gram344_checked : box12112_9_gram344.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram343_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram344_run box12112_9_gram344_left_eq box12112_9_gram344_right_eq box12112_9_gram345_checked box12112_9_gram348_checked

private def box12112_9_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram343_right.bind (run row12112Orientation.signs 32 0xb1a2b172a152a2b1a25151bab1a5a194b563b263b372b172a172a251a94172859183b263b372a1729362753271329271a2517285b263a1727532a251b3877285a19472839183718375639362b1628152b8327632653281326132513292712130))).map Grid.toRows)
private def box12112_9_gram351_run0 : Option (Grid 12) := box12112_9_gram351_run0Rows.map Grid.ofRows
private theorem box12112_9_gram351_run0_eq : (box12112_9_gram343_right.bind (run row12112Orientation.signs 32 0xb1a2b172a152a2b1a25151bab1a5a194b563b263b372b172a172a251a94172859183b263b372a1729362753271329271a2517285b263a1727532a251b3877285a19472839183718375639362b1628152b8327632653281326132513292712130)) = box12112_9_gram351_run0 := by decide +kernel

private def box12112_9_gram351_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram351_run0.bind (run row12112Orientation.signs 16 0xb1a2b172a152a2b1a25151bab1a5a194b563b263b372b172a172a251a9417285))).map Grid.toRows)
private def box12112_9_gram351_run32 : Option (Grid 12) := box12112_9_gram351_run32Rows.map Grid.ofRows
private theorem box12112_9_gram351_run32_eq : (box12112_9_gram351_run0.bind (run row12112Orientation.signs 16 0xb1a2b172a152a2b1a25151bab1a5a194b563b263b372b172a172a251a9417285)) = box12112_9_gram351_run32 := by decide +kernel

private theorem box12112_9_gram351_run : box12112_9_gram343_right.bind (run row12112Orientation.signs 48 0xb1a2b172a152a2b1a25151bab1a5a194b563b263b372b172a172a251a94172859183b263b372a1729362753271329271a2517285b263a1727532a251b3877285a19472839183718375639362b1628152b8327632653281326132513292712130) = box12112_9_gram351_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0xb1a2b172a152a2b1a25151bab1a5a194b563b263b372b172a172a251a94172859183b263b372a1729362753271329271a2517285b263a1727532a251b3877285a19472839183718375639362b1628152b8327632653281326132513292712130 box12112_9_gram351_run0_eq (box12112_9_gram351_run32_eq)

def box12112_9_gram351 : Tree 12 := .close 48 0xb1a2b172a152a2b1a25151bab1a5a194b563b263b372b172a172a251a94172859183b263b372a1729362753271329271a2517285b263a1727532a251b3877285a19472839183718375639362b1628152b8327632653281326132513292712130
private theorem box12112_9_gram351_checked : box12112_9_gram351.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram343_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram351_run (by decide +kernel)

def box12112_9_gram343 : Tree 12 := .split 4 0x7285756376838632 2 3 (33141860044932) box12112_9_gram344 box12112_9_gram351
private theorem box12112_9_gram343_checked : box12112_9_gram343.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram341_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram343_run box12112_9_gram343_left_eq box12112_9_gram343_right_eq box12112_9_gram344_checked box12112_9_gram351_checked

def box12112_9_gram341 : Tree 12 := .split 5 0xb2635163516265326132 2 8 (-182236180419091) box12112_9_gram342 box12112_9_gram343
private theorem box12112_9_gram341_checked : box12112_9_gram341.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram340_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram341_run box12112_9_gram341_left_eq box12112_9_gram341_right_eq box12112_9_gram342_checked box12112_9_gram343_checked

private def box12112_9_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram340_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132))).map Grid.toRows)
private def box12112_9_gram352_run0 : Option (Grid 12) := box12112_9_gram352_run0Rows.map Grid.ofRows
private theorem box12112_9_gram352_run0_eq : (box12112_9_gram340_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132)) = box12112_9_gram352_run0 := by decide +kernel

private theorem box12112_9_gram352_run : box12112_9_gram340_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132) = box12112_9_gram352_run0 :=
  box12112_9_gram352_run0_eq

private def box12112_9_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram352_run0 0 0 2 8 (-182236180419091) false).map Grid.toRows)
private def box12112_9_gram352_left : Option (Grid 12) := box12112_9_gram352_leftRows.map Grid.ofRows
private theorem box12112_9_gram352_left_eq : splitChild? row12112Orientation.signs box12112_9_gram352_run0 0 0 2 8 (-182236180419091) false = box12112_9_gram352_left := by decide +kernel

private def box12112_9_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram352_run0 0 0 2 8 (-182236180419091) true).map Grid.toRows)
private def box12112_9_gram352_right : Option (Grid 12) := box12112_9_gram352_rightRows.map Grid.ofRows
private theorem box12112_9_gram352_right_eq : splitChild? row12112Orientation.signs box12112_9_gram352_run0 0 0 2 8 (-182236180419091) true = box12112_9_gram352_right := by decide +kernel

private def box12112_9_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram352_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_9_gram353_run0 : Option (Grid 12) := box12112_9_gram353_run0Rows.map Grid.ofRows
private theorem box12112_9_gram353_run0_eq : (box12112_9_gram352_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_9_gram353_run0 := by decide +kernel

private theorem box12112_9_gram353_run : box12112_9_gram352_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_9_gram353_run0 :=
  box12112_9_gram353_run0_eq

def box12112_9_gram353 : Tree 12 := .close 1 0x8120
private theorem box12112_9_gram353_checked : box12112_9_gram353.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram352_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram353_run (by decide +kernel)

private def box12112_9_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram352_right.bind (run row12112Orientation.signs 16 0x7285b173b263b37275327285b263b37275327285b263753272857532a2857285))).map Grid.toRows)
private def box12112_9_gram354_run0 : Option (Grid 12) := box12112_9_gram354_run0Rows.map Grid.ofRows
private theorem box12112_9_gram354_run0_eq : (box12112_9_gram352_right.bind (run row12112Orientation.signs 16 0x7285b173b263b37275327285b263b37275327285b263753272857532a2857285)) = box12112_9_gram354_run0 := by decide +kernel

private theorem box12112_9_gram354_run : box12112_9_gram352_right.bind (run row12112Orientation.signs 16 0x7285b173b263b37275327285b263b37275327285b263753272857532a2857285) = box12112_9_gram354_run0 :=
  box12112_9_gram354_run0_eq

private def box12112_9_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram354_run0 0 0 2 3 (33141860044932) false).map Grid.toRows)
private def box12112_9_gram354_left : Option (Grid 12) := box12112_9_gram354_leftRows.map Grid.ofRows
private theorem box12112_9_gram354_left_eq : splitChild? row12112Orientation.signs box12112_9_gram354_run0 0 0 2 3 (33141860044932) false = box12112_9_gram354_left := by decide +kernel

private def box12112_9_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram354_run0 0 0 2 3 (33141860044932) true).map Grid.toRows)
private def box12112_9_gram354_right : Option (Grid 12) := box12112_9_gram354_rightRows.map Grid.ofRows
private theorem box12112_9_gram354_right_eq : splitChild? row12112Orientation.signs box12112_9_gram354_run0 0 0 2 3 (33141860044932) true = box12112_9_gram354_right := by decide +kernel

private def box12112_9_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram354_left.bind (run row12112Orientation.signs 13 0xb3727285b263b3727532421072857283b263b372753251322130))).map Grid.toRows)
private def box12112_9_gram355_run0 : Option (Grid 12) := box12112_9_gram355_run0Rows.map Grid.ofRows
private theorem box12112_9_gram355_run0_eq : (box12112_9_gram354_left.bind (run row12112Orientation.signs 13 0xb3727285b263b3727532421072857283b263b372753251322130)) = box12112_9_gram355_run0 := by decide +kernel

private theorem box12112_9_gram355_run : box12112_9_gram354_left.bind (run row12112Orientation.signs 13 0xb3727285b263b3727532421072857283b263b372753251322130) = box12112_9_gram355_run0 :=
  box12112_9_gram355_run0_eq

private def box12112_9_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram355_run0 0 0 3 6 (49173824121917) false).map Grid.toRows)
private def box12112_9_gram355_left : Option (Grid 12) := box12112_9_gram355_leftRows.map Grid.ofRows
private theorem box12112_9_gram355_left_eq : splitChild? row12112Orientation.signs box12112_9_gram355_run0 0 0 3 6 (49173824121917) false = box12112_9_gram355_left := by decide +kernel

private def box12112_9_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram355_run0 0 0 3 6 (49173824121917) true).map Grid.toRows)
private def box12112_9_gram355_right : Option (Grid 12) := box12112_9_gram355_rightRows.map Grid.ofRows
private theorem box12112_9_gram355_right_eq : splitChild? row12112Orientation.signs box12112_9_gram355_run0 0 0 3 6 (49173824121917) true = box12112_9_gram355_right := by decide +kernel

private def box12112_9_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram355_left.bind (run row12112Orientation.signs 19 0x425154baa3b6a285b263a6b2b372a8b57285b873b5637563b26376b2b372b263516365326132))).map Grid.toRows)
private def box12112_9_gram356_run0 : Option (Grid 12) := box12112_9_gram356_run0Rows.map Grid.ofRows
private theorem box12112_9_gram356_run0_eq : (box12112_9_gram355_left.bind (run row12112Orientation.signs 19 0x425154baa3b6a285b263a6b2b372a8b57285b873b5637563b26376b2b372b263516365326132)) = box12112_9_gram356_run0 := by decide +kernel

private theorem box12112_9_gram356_run : box12112_9_gram355_left.bind (run row12112Orientation.signs 19 0x425154baa3b6a285b263a6b2b372a8b57285b873b5637563b26376b2b372b263516365326132) = box12112_9_gram356_run0 :=
  box12112_9_gram356_run0_eq

private def box12112_9_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram356_run0 0 0 2 8 (-170536739292048) false).map Grid.toRows)
private def box12112_9_gram356_left : Option (Grid 12) := box12112_9_gram356_leftRows.map Grid.ofRows
private theorem box12112_9_gram356_left_eq : splitChild? row12112Orientation.signs box12112_9_gram356_run0 0 0 2 8 (-170536739292048) false = box12112_9_gram356_left := by decide +kernel

private def box12112_9_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram356_run0 0 0 2 8 (-170536739292048) true).map Grid.toRows)
private def box12112_9_gram356_right : Option (Grid 12) := box12112_9_gram356_rightRows.map Grid.ofRows
private theorem box12112_9_gram356_right_eq : splitChild? row12112Orientation.signs box12112_9_gram356_run0 0 0 2 8 (-170536739292048) true = box12112_9_gram356_right := by decide +kernel

private def box12112_9_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram356_left.bind (run row12112Orientation.signs 14 0x51bab1a5b563b372a172b132713272857563a7b276b2a7b5a2857283))).map Grid.toRows)
private def box12112_9_gram357_run0 : Option (Grid 12) := box12112_9_gram357_run0Rows.map Grid.ofRows
private theorem box12112_9_gram357_run0_eq : (box12112_9_gram356_left.bind (run row12112Orientation.signs 14 0x51bab1a5b563b372a172b132713272857563a7b276b2a7b5a2857283)) = box12112_9_gram357_run0 := by decide +kernel

private theorem box12112_9_gram357_run : box12112_9_gram356_left.bind (run row12112Orientation.signs 14 0x51bab1a5b563b372a172b132713272857563a7b276b2a7b5a2857283) = box12112_9_gram357_run0 :=
  box12112_9_gram357_run0_eq

def box12112_9_gram357 : Tree 12 := .close 14 0x51bab1a5b563b372a172b132713272857563a7b276b2a7b5a2857283
private theorem box12112_9_gram357_checked : box12112_9_gram357.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram356_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram357_run (by decide +kernel)

private def box12112_9_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram356_right.bind (run row12112Orientation.signs 23 0x51bab1a4b432b132a132a341431043b2b372a17271324251403154baa7b5a3b5b5637563b26376b243b2b3727285))).map Grid.toRows)
private def box12112_9_gram358_run0 : Option (Grid 12) := box12112_9_gram358_run0Rows.map Grid.ofRows
private theorem box12112_9_gram358_run0_eq : (box12112_9_gram356_right.bind (run row12112Orientation.signs 23 0x51bab1a4b432b132a132a341431043b2b372a17271324251403154baa7b5a3b5b5637563b26376b243b2b3727285)) = box12112_9_gram358_run0 := by decide +kernel

private theorem box12112_9_gram358_run : box12112_9_gram356_right.bind (run row12112Orientation.signs 23 0x51bab1a4b432b132a132a341431043b2b372a17271324251403154baa7b5a3b5b5637563b26376b243b2b3727285) = box12112_9_gram358_run0 :=
  box12112_9_gram358_run0_eq

def box12112_9_gram358 : Tree 12 := .close 23 0x51bab1a4b432b132a132a341431043b2b372a17271324251403154baa7b5a3b5b5637563b26376b243b2b3727285
private theorem box12112_9_gram358_checked : box12112_9_gram358.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram356_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram358_run (by decide +kernel)

def box12112_9_gram356 : Tree 12 := .split 19 0x425154baa3b6a285b263a6b2b372a8b57285b873b5637563b26376b2b372b263516365326132 2 8 (-170536739292048) box12112_9_gram357 box12112_9_gram358
private theorem box12112_9_gram356_checked : box12112_9_gram356.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram355_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram356_run box12112_9_gram356_left_eq box12112_9_gram356_right_eq box12112_9_gram357_checked box12112_9_gram358_checked

private def box12112_9_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram355_right.bind (run row12112Orientation.signs 32 0x51bab1a5b5635163b372b132a132a3b8a2b85386a2857285b87386737563b26376b2b372b362a352a152a2b8a3b6a8b572b3b873b563b2638653b36265326132))).map Grid.toRows)
private def box12112_9_gram359_run0 : Option (Grid 12) := box12112_9_gram359_run0Rows.map Grid.ofRows
private theorem box12112_9_gram359_run0_eq : (box12112_9_gram355_right.bind (run row12112Orientation.signs 32 0x51bab1a5b5635163b372b132a132a3b8a2b85386a2857285b87386737563b26376b2b372b362a352a152a2b8a3b6a8b572b3b873b563b2638653b36265326132)) = box12112_9_gram359_run0 := by decide +kernel

private theorem box12112_9_gram359_run : box12112_9_gram355_right.bind (run row12112Orientation.signs 32 0x51bab1a5b5635163b372b132a132a3b8a2b85386a2857285b87386737563b26376b2b372b362a352a152a2b8a3b6a8b572b3b873b563b2638653b36265326132) = box12112_9_gram359_run0 :=
  box12112_9_gram359_run0_eq

def box12112_9_gram359 : Tree 12 := .close 32 0x51bab1a5b5635163b372b132a132a3b8a2b85386a2857285b87386737563b26376b2b372b362a352a152a2b8a3b6a8b572b3b873b563b2638653b36265326132
private theorem box12112_9_gram359_checked : box12112_9_gram359.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram355_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram359_run (by decide +kernel)

def box12112_9_gram355 : Tree 12 := .split 13 0xb3727285b263b3727532421072857283b263b372753251322130 3 6 (49173824121917) box12112_9_gram356 box12112_9_gram359
private theorem box12112_9_gram355_checked : box12112_9_gram355.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram354_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram355_run box12112_9_gram355_left_eq box12112_9_gram355_right_eq box12112_9_gram356_checked box12112_9_gram359_checked

private def box12112_9_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram354_right.bind (run row12112Orientation.signs 32 0x51bab1a5a1949183b563b3729362a152b1329271b321a2b7b1a57285b563b263b37275327132a7217285a1949183b263b372a1729362753292717285728391837183b263b37293628152753265328132513292712130))).map Grid.toRows)
private def box12112_9_gram360_run0 : Option (Grid 12) := box12112_9_gram360_run0Rows.map Grid.ofRows
private theorem box12112_9_gram360_run0_eq : (box12112_9_gram354_right.bind (run row12112Orientation.signs 32 0x51bab1a5a1949183b563b3729362a152b1329271b321a2b7b1a57285b563b263b37275327132a7217285a1949183b263b372a1729362753292717285728391837183b263b37293628152753265328132513292712130)) = box12112_9_gram360_run0 := by decide +kernel

private def box12112_9_gram360_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram360_run0.bind (run row12112Orientation.signs 11 0x51bab1a5a1949183b563b3729362a152b1329271b321))).map Grid.toRows)
private def box12112_9_gram360_run32 : Option (Grid 12) := box12112_9_gram360_run32Rows.map Grid.ofRows
private theorem box12112_9_gram360_run32_eq : (box12112_9_gram360_run0.bind (run row12112Orientation.signs 11 0x51bab1a5a1949183b563b3729362a152b1329271b321)) = box12112_9_gram360_run32 := by decide +kernel

private theorem box12112_9_gram360_run : box12112_9_gram354_right.bind (run row12112Orientation.signs 43 0x51bab1a5a1949183b563b3729362a152b1329271b321a2b7b1a57285b563b263b37275327132a7217285a1949183b263b372a1729362753292717285728391837183b263b37293628152753265328132513292712130) = box12112_9_gram360_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x51bab1a5a1949183b563b3729362a152b1329271b321a2b7b1a57285b563b263b37275327132a7217285a1949183b263b372a1729362753292717285728391837183b263b37293628152753265328132513292712130 box12112_9_gram360_run0_eq (box12112_9_gram360_run32_eq)

def box12112_9_gram360 : Tree 12 := .close 43 0x51bab1a5a1949183b563b3729362a152b1329271b321a2b7b1a57285b563b263b37275327132a7217285a1949183b263b372a1729362753292717285728391837183b263b37293628152753265328132513292712130
private theorem box12112_9_gram360_checked : box12112_9_gram360.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram354_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram360_run (by decide +kernel)

def box12112_9_gram354 : Tree 12 := .split 16 0x7285b173b263b37275327285b263b37275327285b263753272857532a2857285 2 3 (33141860044932) box12112_9_gram355 box12112_9_gram360
private theorem box12112_9_gram354_checked : box12112_9_gram354.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram352_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram354_run box12112_9_gram354_left_eq box12112_9_gram354_right_eq box12112_9_gram355_checked box12112_9_gram360_checked

def box12112_9_gram352 : Tree 12 := .split 6 0x756376835163516265326132 2 8 (-182236180419091) box12112_9_gram353 box12112_9_gram354
private theorem box12112_9_gram352_checked : box12112_9_gram352.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram340_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram352_run box12112_9_gram352_left_eq box12112_9_gram352_right_eq box12112_9_gram353_checked box12112_9_gram354_checked

def box12112_9_gram340 : Tree 12 := .split 2 0x72832130 3 6 (37138344233359) box12112_9_gram341 box12112_9_gram352
private theorem box12112_9_gram340_checked : box12112_9_gram340.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram339_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram340_run box12112_9_gram340_left_eq box12112_9_gram340_right_eq box12112_9_gram341_checked box12112_9_gram352_checked

private def box12112_9_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram339_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_9_gram361_run0 : Option (Grid 12) := box12112_9_gram361_run0Rows.map Grid.ofRows
private theorem box12112_9_gram361_run0_eq : (box12112_9_gram339_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_9_gram361_run0 := by decide +kernel

private theorem box12112_9_gram361_run : box12112_9_gram339_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_9_gram361_run0 :=
  box12112_9_gram361_run0_eq

def box12112_9_gram361 : Tree 12 := .close 1 0x8032
private theorem box12112_9_gram361_checked : box12112_9_gram361.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram339_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram361_run (by decide +kernel)

def box12112_9_gram339 : Tree 12 := .split 1 0x8652 2 3 (47839715449381) box12112_9_gram340 box12112_9_gram361
theorem box12112_9_gram339_checked : box12112_9_gram339.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram338_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram339_run box12112_9_gram339_left_eq box12112_9_gram339_right_eq box12112_9_gram340_checked box12112_9_gram361_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
