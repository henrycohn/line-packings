module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11.Bounds

/-! # Gram checks for row 12112 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_11_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram356_left.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_11_gram357_run0 : Option (Grid 12) := box12112_11_gram357_run0Rows.map Grid.ofRows
private theorem box12112_11_gram357_run0_eq : (box12112_11_gram356_left.bind (run row12112Orientation.signs 1 0x8652)) = box12112_11_gram357_run0 := by decide +kernel

private theorem box12112_11_gram357_run : box12112_11_gram356_left.bind (run row12112Orientation.signs 1 0x8652) = box12112_11_gram357_run0 :=
  box12112_11_gram357_run0_eq

private def box12112_11_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram357_run0 0 0 2 3 (47795320204573) false).map Grid.toRows)
private def box12112_11_gram357_left : Option (Grid 12) := box12112_11_gram357_leftRows.map Grid.ofRows
private theorem box12112_11_gram357_left_eq : splitChild? row12112Orientation.signs box12112_11_gram357_run0 0 0 2 3 (47795320204573) false = box12112_11_gram357_left := by decide +kernel

private def box12112_11_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram357_run0 0 0 2 3 (47795320204573) true).map Grid.toRows)
private def box12112_11_gram357_right : Option (Grid 12) := box12112_11_gram357_rightRows.map Grid.ofRows
private theorem box12112_11_gram357_right_eq : splitChild? row12112Orientation.signs box12112_11_gram357_run0 0 0 2 3 (47795320204573) true = box12112_11_gram357_right := by decide +kernel

private def box12112_11_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram357_left.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_11_gram358_run0 : Option (Grid 12) := box12112_11_gram358_run0Rows.map Grid.ofRows
private theorem box12112_11_gram358_run0_eq : (box12112_11_gram357_left.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_11_gram358_run0 := by decide +kernel

private theorem box12112_11_gram358_run : box12112_11_gram357_left.bind (run row12112Orientation.signs 2 0x72832130) = box12112_11_gram358_run0 :=
  box12112_11_gram358_run0_eq

private def box12112_11_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram358_run0 0 0 3 6 (37895192257486) false).map Grid.toRows)
private def box12112_11_gram358_left : Option (Grid 12) := box12112_11_gram358_leftRows.map Grid.ofRows
private theorem box12112_11_gram358_left_eq : splitChild? row12112Orientation.signs box12112_11_gram358_run0 0 0 3 6 (37895192257486) false = box12112_11_gram358_left := by decide +kernel

private def box12112_11_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram358_run0 0 0 3 6 (37895192257486) true).map Grid.toRows)
private def box12112_11_gram358_right : Option (Grid 12) := box12112_11_gram358_rightRows.map Grid.ofRows
private theorem box12112_11_gram358_right_eq : splitChild? row12112Orientation.signs box12112_11_gram358_run0 0 0 3 6 (37895192257486) true = box12112_11_gram358_right := by decide +kernel

private def box12112_11_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram358_left.bind (run row12112Orientation.signs 5 0xb2635163516265326132))).map Grid.toRows)
private def box12112_11_gram359_run0 : Option (Grid 12) := box12112_11_gram359_run0Rows.map Grid.ofRows
private theorem box12112_11_gram359_run0_eq : (box12112_11_gram358_left.bind (run row12112Orientation.signs 5 0xb2635163516265326132)) = box12112_11_gram359_run0 := by decide +kernel

private theorem box12112_11_gram359_run : box12112_11_gram358_left.bind (run row12112Orientation.signs 5 0xb2635163516265326132) = box12112_11_gram359_run0 :=
  box12112_11_gram359_run0_eq

private def box12112_11_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram359_run0 0 0 2 8 (-182694384847536) false).map Grid.toRows)
private def box12112_11_gram359_left : Option (Grid 12) := box12112_11_gram359_leftRows.map Grid.ofRows
private theorem box12112_11_gram359_left_eq : splitChild? row12112Orientation.signs box12112_11_gram359_run0 0 0 2 8 (-182694384847536) false = box12112_11_gram359_left := by decide +kernel

private def box12112_11_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram359_run0 0 0 2 8 (-182694384847536) true).map Grid.toRows)
private def box12112_11_gram359_right : Option (Grid 12) := box12112_11_gram359_rightRows.map Grid.ofRows
private theorem box12112_11_gram359_right_eq : splitChild? row12112Orientation.signs box12112_11_gram359_run0 0 0 2 8 (-182694384847536) true = box12112_11_gram359_right := by decide +kernel

private def box12112_11_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram359_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_11_gram360_run0 : Option (Grid 12) := box12112_11_gram360_run0Rows.map Grid.ofRows
private theorem box12112_11_gram360_run0_eq : (box12112_11_gram359_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_11_gram360_run0 := by decide +kernel

private theorem box12112_11_gram360_run : box12112_11_gram359_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_11_gram360_run0 :=
  box12112_11_gram360_run0_eq

def box12112_11_gram360 : Tree 12 := .close 1 0x8120
private theorem box12112_11_gram360_checked : box12112_11_gram360.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram359_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram360_run (by decide +kernel)

private def box12112_11_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram359_right.bind (run row12112Orientation.signs 4 0x7285756376838632))).map Grid.toRows)
private def box12112_11_gram361_run0 : Option (Grid 12) := box12112_11_gram361_run0Rows.map Grid.ofRows
private theorem box12112_11_gram361_run0_eq : (box12112_11_gram359_right.bind (run row12112Orientation.signs 4 0x7285756376838632)) = box12112_11_gram361_run0 := by decide +kernel

private theorem box12112_11_gram361_run : box12112_11_gram359_right.bind (run row12112Orientation.signs 4 0x7285756376838632) = box12112_11_gram361_run0 :=
  box12112_11_gram361_run0_eq

private def box12112_11_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram361_run0 0 0 2 3 (33659454462044) false).map Grid.toRows)
private def box12112_11_gram361_left : Option (Grid 12) := box12112_11_gram361_leftRows.map Grid.ofRows
private theorem box12112_11_gram361_left_eq : splitChild? row12112Orientation.signs box12112_11_gram361_run0 0 0 2 3 (33659454462044) false = box12112_11_gram361_left := by decide +kernel

private def box12112_11_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram361_run0 0 0 2 3 (33659454462044) true).map Grid.toRows)
private def box12112_11_gram361_right : Option (Grid 12) := box12112_11_gram361_rightRows.map Grid.ofRows
private theorem box12112_11_gram361_right_eq : splitChild? row12112Orientation.signs box12112_11_gram361_run0 0 0 2 3 (33659454462044) true = box12112_11_gram361_right := by decide +kernel

private def box12112_11_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram361_left.bind (run row12112Orientation.signs 9 0x7285b1657532421072857283753251322130))).map Grid.toRows)
private def box12112_11_gram362_run0 : Option (Grid 12) := box12112_11_gram362_run0Rows.map Grid.ofRows
private theorem box12112_11_gram362_run0_eq : (box12112_11_gram361_left.bind (run row12112Orientation.signs 9 0x7285b1657532421072857283753251322130)) = box12112_11_gram362_run0 := by decide +kernel

private theorem box12112_11_gram362_run : box12112_11_gram361_left.bind (run row12112Orientation.signs 9 0x7285b1657532421072857283753251322130) = box12112_11_gram362_run0 :=
  box12112_11_gram362_run0_eq

private def box12112_11_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram362_run0 0 0 3 6 (25887384663013) false).map Grid.toRows)
private def box12112_11_gram362_left : Option (Grid 12) := box12112_11_gram362_leftRows.map Grid.ofRows
private theorem box12112_11_gram362_left_eq : splitChild? row12112Orientation.signs box12112_11_gram362_run0 0 0 3 6 (25887384663013) false = box12112_11_gram362_left := by decide +kernel

private def box12112_11_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram362_run0 0 0 3 6 (25887384663013) true).map Grid.toRows)
private def box12112_11_gram362_right : Option (Grid 12) := box12112_11_gram362_rightRows.map Grid.ofRows
private theorem box12112_11_gram362_right_eq : splitChild? row12112Orientation.signs box12112_11_gram362_run0 0 0 3 6 (25887384663013) true = box12112_11_gram362_right := by decide +kernel

private def box12112_11_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram362_left.bind (run row12112Orientation.signs 23 0xa8b5b063b372b832b263b37254bab263b372b563b263b372b263b372a052b263516350638653b372653261326032))).map Grid.toRows)
private def box12112_11_gram363_run0 : Option (Grid 12) := box12112_11_gram363_run0Rows.map Grid.ofRows
private theorem box12112_11_gram363_run0_eq : (box12112_11_gram362_left.bind (run row12112Orientation.signs 23 0xa8b5b063b372b832b263b37254bab263b372b563b263b372b263b372a052b263516350638653b372653261326032)) = box12112_11_gram363_run0 := by decide +kernel

private theorem box12112_11_gram363_run : box12112_11_gram362_left.bind (run row12112Orientation.signs 23 0xa8b5b063b372b832b263b37254bab263b372b563b263b372b263b372a052b263516350638653b372653261326032) = box12112_11_gram363_run0 :=
  box12112_11_gram363_run0_eq

private def box12112_11_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram363_run0 0 0 2 8 (-171039327981249) false).map Grid.toRows)
private def box12112_11_gram363_left : Option (Grid 12) := box12112_11_gram363_leftRows.map Grid.ofRows
private theorem box12112_11_gram363_left_eq : splitChild? row12112Orientation.signs box12112_11_gram363_run0 0 0 2 8 (-171039327981249) false = box12112_11_gram363_left := by decide +kernel

private def box12112_11_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram363_run0 0 0 2 8 (-171039327981249) true).map Grid.toRows)
private def box12112_11_gram363_right : Option (Grid 12) := box12112_11_gram363_rightRows.map Grid.ofRows
private theorem box12112_11_gram363_right_eq : splitChild? row12112Orientation.signs box12112_11_gram363_run0 0 0 2 8 (-171039327981249) true = box12112_11_gram363_right := by decide +kernel

private def box12112_11_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram363_left.bind (run row12112Orientation.signs 32 0x51bab1a4b132a132a3b2b372a372a172b432a7214310a2b8a3b7a8b5a7b5a2857285a365b5637563b263b372a172713242514051a721a150a2b8a0b85386a8b5a7b5a2857285768375837283b56351635382b08250828062b8328632))).map Grid.toRows)
private def box12112_11_gram364_run0 : Option (Grid 12) := box12112_11_gram364_run0Rows.map Grid.ofRows
private theorem box12112_11_gram364_run0_eq : (box12112_11_gram363_left.bind (run row12112Orientation.signs 32 0x51bab1a4b132a132a3b2b372a372a172b432a7214310a2b8a3b7a8b5a7b5a2857285a365b5637563b263b372a172713242514051a721a150a2b8a0b85386a8b5a7b5a2857285768375837283b56351635382b08250828062b8328632)) = box12112_11_gram364_run0 := by decide +kernel

private def box12112_11_gram364_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram364_run0.bind (run row12112Orientation.signs 14 0x51bab1a4b132a132a3b2b372a372a172b432a7214310a2b8a3b7a8b5))).map Grid.toRows)
private def box12112_11_gram364_run32 : Option (Grid 12) := box12112_11_gram364_run32Rows.map Grid.ofRows
private theorem box12112_11_gram364_run32_eq : (box12112_11_gram364_run0.bind (run row12112Orientation.signs 14 0x51bab1a4b132a132a3b2b372a372a172b432a7214310a2b8a3b7a8b5)) = box12112_11_gram364_run32 := by decide +kernel

private theorem box12112_11_gram364_run : box12112_11_gram363_left.bind (run row12112Orientation.signs 46 0x51bab1a4b132a132a3b2b372a372a172b432a7214310a2b8a3b7a8b5a7b5a2857285a365b5637563b263b372a172713242514051a721a150a2b8a0b85386a8b5a7b5a2857285768375837283b56351635382b08250828062b8328632) = box12112_11_gram364_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0x51bab1a4b132a132a3b2b372a372a172b432a7214310a2b8a3b7a8b5a7b5a2857285a365b5637563b263b372a172713242514051a721a150a2b8a0b85386a8b5a7b5a2857285768375837283b56351635382b08250828062b8328632 box12112_11_gram364_run0_eq (box12112_11_gram364_run32_eq)

def box12112_11_gram364 : Tree 12 := .close 46 0x51bab1a4b132a132a3b2b372a372a172b432a7214310a2b8a3b7a8b5a7b5a2857285a365b5637563b263b372a172713242514051a721a150a2b8a0b85386a8b5a7b5a2857285768375837283b56351635382b08250828062b8328632
private theorem box12112_11_gram364_checked : box12112_11_gram364.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram363_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram364_run (by decide +kernel)

private def box12112_11_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram363_right.bind (run row12112Orientation.signs 31 0xb1a4b432b132a132a34142314310a3b543b2a1724251403154baa3b6a7b5a285a6b243b2b372b43271324251431054bab563b263b3727532405172855082))).map Grid.toRows)
private def box12112_11_gram365_run0 : Option (Grid 12) := box12112_11_gram365_run0Rows.map Grid.ofRows
private theorem box12112_11_gram365_run0_eq : (box12112_11_gram363_right.bind (run row12112Orientation.signs 31 0xb1a4b432b132a132a34142314310a3b543b2a1724251403154baa3b6a7b5a285a6b243b2b372b43271324251431054bab563b263b3727532405172855082)) = box12112_11_gram365_run0 := by decide +kernel

private theorem box12112_11_gram365_run : box12112_11_gram363_right.bind (run row12112Orientation.signs 31 0xb1a4b432b132a132a34142314310a3b543b2a1724251403154baa3b6a7b5a285a6b243b2b372b43271324251431054bab563b263b3727532405172855082) = box12112_11_gram365_run0 :=
  box12112_11_gram365_run0_eq

def box12112_11_gram365 : Tree 12 := .close 31 0xb1a4b432b132a132a34142314310a3b543b2a1724251403154baa3b6a7b5a285a6b243b2b372b43271324251431054bab563b263b3727532405172855082
private theorem box12112_11_gram365_checked : box12112_11_gram365.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram363_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram365_run (by decide +kernel)

def box12112_11_gram363 : Tree 12 := .split 23 0xa8b5b063b372b832b263b37254bab263b372b563b263b372b263b372a052b263516350638653b372653261326032 2 8 (-171039327981249) box12112_11_gram364 box12112_11_gram365
private theorem box12112_11_gram363_checked : box12112_11_gram363.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram362_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram363_run box12112_11_gram363_left_eq box12112_11_gram363_right_eq box12112_11_gram364_checked box12112_11_gram365_checked

private def box12112_11_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram362_right.bind (run row12112Orientation.signs 21 0xa8b5b263b372b83254bab563b263b372b263b372b263b372b263b372b263b372b2635163506365326132))).map Grid.toRows)
private def box12112_11_gram366_run0 : Option (Grid 12) := box12112_11_gram366_run0Rows.map Grid.ofRows
private theorem box12112_11_gram366_run0_eq : (box12112_11_gram362_right.bind (run row12112Orientation.signs 21 0xa8b5b263b372b83254bab563b263b372b263b372b263b372b263b372b263b372b2635163506365326132)) = box12112_11_gram366_run0 := by decide +kernel

private theorem box12112_11_gram366_run : box12112_11_gram362_right.bind (run row12112Orientation.signs 21 0xa8b5b263b372b83254bab563b263b372b263b372b263b372b263b372b263b372b2635163506365326132) = box12112_11_gram366_run0 :=
  box12112_11_gram366_run0_eq

private def box12112_11_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram366_run0 0 0 2 8 (-171039327981249) false).map Grid.toRows)
private def box12112_11_gram366_left : Option (Grid 12) := box12112_11_gram366_leftRows.map Grid.ofRows
private theorem box12112_11_gram366_left_eq : splitChild? row12112Orientation.signs box12112_11_gram366_run0 0 0 2 8 (-171039327981249) false = box12112_11_gram366_left := by decide +kernel

private def box12112_11_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram366_run0 0 0 2 8 (-171039327981249) true).map Grid.toRows)
private def box12112_11_gram366_right : Option (Grid 12) := box12112_11_gram366_rightRows.map Grid.ofRows
private theorem box12112_11_gram366_right_eq : splitChild? row12112Orientation.signs box12112_11_gram366_run0 0 0 2 8 (-171039327981249) true = box12112_11_gram366_right := by decide +kernel

private def box12112_11_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram366_left.bind (run row12112Orientation.signs 20 0x51bab1a4b563a172b432b132713242514310a7b2b3724051a7b5a285728575837283516353825082))).map Grid.toRows)
private def box12112_11_gram367_run0 : Option (Grid 12) := box12112_11_gram367_run0Rows.map Grid.ofRows
private theorem box12112_11_gram367_run0_eq : (box12112_11_gram366_left.bind (run row12112Orientation.signs 20 0x51bab1a4b563a172b432b132713242514310a7b2b3724051a7b5a285728575837283516353825082)) = box12112_11_gram367_run0 := by decide +kernel

private theorem box12112_11_gram367_run : box12112_11_gram366_left.bind (run row12112Orientation.signs 20 0x51bab1a4b563a172b432b132713242514310a7b2b3724051a7b5a285728575837283516353825082) = box12112_11_gram367_run0 :=
  box12112_11_gram367_run0_eq

def box12112_11_gram367 : Tree 12 := .close 20 0x51bab1a4b563a172b432b132713242514310a7b2b3724051a7b5a285728575837283516353825082
private theorem box12112_11_gram367_checked : box12112_11_gram367.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram366_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram367_run (by decide +kernel)

private def box12112_11_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram366_right.bind (run row12112Orientation.signs 32 0xb2a3b263a253a3b2b372a2b1a3414310b1a5a285b26343b2b372a172b432b132713242514031431054baa2b8a8b5a3b5a2857285b563b263a7b243b2b372b8327532b43242514051431054baa3b6a8b5a7b5a2857285b873b563b263b37275324051a8b572855082b832))).map Grid.toRows)
private def box12112_11_gram368_run0 : Option (Grid 12) := box12112_11_gram368_run0Rows.map Grid.ofRows
private theorem box12112_11_gram368_run0_eq : (box12112_11_gram366_right.bind (run row12112Orientation.signs 32 0xb2a3b263a253a3b2b372a2b1a3414310b1a5a285b26343b2b372a172b432b132713242514031431054baa2b8a8b5a3b5a2857285b563b263a7b243b2b372b8327532b43242514051431054baa3b6a8b5a7b5a2857285b873b563b263b37275324051a8b572855082b832)) = box12112_11_gram368_run0 := by decide +kernel

private def box12112_11_gram368_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram368_run0.bind (run row12112Orientation.signs 21 0xb2a3b263a253a3b2b372a2b1a3414310b1a5a285b26343b2b372a172b432b132713242514031431054ba))).map Grid.toRows)
private def box12112_11_gram368_run32 : Option (Grid 12) := box12112_11_gram368_run32Rows.map Grid.ofRows
private theorem box12112_11_gram368_run32_eq : (box12112_11_gram368_run0.bind (run row12112Orientation.signs 21 0xb2a3b263a253a3b2b372a2b1a3414310b1a5a285b26343b2b372a172b432b132713242514031431054ba)) = box12112_11_gram368_run32 := by decide +kernel

private theorem box12112_11_gram368_run : box12112_11_gram366_right.bind (run row12112Orientation.signs 53 0xb2a3b263a253a3b2b372a2b1a3414310b1a5a285b26343b2b372a172b432b132713242514031431054baa2b8a8b5a3b5a2857285b563b263a7b243b2b372b8327532b43242514051431054baa3b6a8b5a7b5a2857285b873b563b263b37275324051a8b572855082b832) = box12112_11_gram368_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0xb2a3b263a253a3b2b372a2b1a3414310b1a5a285b26343b2b372a172b432b132713242514031431054baa2b8a8b5a3b5a2857285b563b263a7b243b2b372b8327532b43242514051431054baa3b6a8b5a7b5a2857285b873b563b263b37275324051a8b572855082b832 box12112_11_gram368_run0_eq (box12112_11_gram368_run32_eq)

def box12112_11_gram368 : Tree 12 := .close 53 0xb2a3b263a253a3b2b372a2b1a3414310b1a5a285b26343b2b372a172b432b132713242514031431054baa2b8a8b5a3b5a2857285b563b263a7b243b2b372b8327532b43242514051431054baa3b6a8b5a7b5a2857285b873b563b263b37275324051a8b572855082b832
private theorem box12112_11_gram368_checked : box12112_11_gram368.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram366_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram368_run (by decide +kernel)

def box12112_11_gram366 : Tree 12 := .split 21 0xa8b5b263b372b83254bab563b263b372b263b372b263b372b263b372b263b372b2635163506365326132 2 8 (-171039327981249) box12112_11_gram367 box12112_11_gram368
private theorem box12112_11_gram366_checked : box12112_11_gram366.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram362_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram366_run box12112_11_gram366_left_eq box12112_11_gram366_right_eq box12112_11_gram367_checked box12112_11_gram368_checked

def box12112_11_gram362 : Tree 12 := .split 9 0x7285b1657532421072857283753251322130 3 6 (25887384663013) box12112_11_gram363 box12112_11_gram366
private theorem box12112_11_gram362_checked : box12112_11_gram362.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram361_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram362_run box12112_11_gram362_left_eq box12112_11_gram362_right_eq box12112_11_gram363_checked box12112_11_gram366_checked

private def box12112_11_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram361_right.bind (run row12112Orientation.signs 32 0x805151bab1a5a194b563b372b172a172a251a94172859183b263b372a172936275329271a2517285b263a1727532a2517521b387a1947283918371839362b1628152b832653281326132513292712130))).map Grid.toRows)
private def box12112_11_gram369_run0 : Option (Grid 12) := box12112_11_gram369_run0Rows.map Grid.ofRows
private theorem box12112_11_gram369_run0_eq : (box12112_11_gram361_right.bind (run row12112Orientation.signs 32 0x805151bab1a5a194b563b372b172a172a251a94172859183b263b372a172936275329271a2517285b263a1727532a2517521b387a1947283918371839362b1628152b832653281326132513292712130)) = box12112_11_gram369_run0 := by decide +kernel

private def box12112_11_gram369_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram369_run0.bind (run row12112Orientation.signs 8 0x805151bab1a5a194b563b372b172a172))).map Grid.toRows)
private def box12112_11_gram369_run32 : Option (Grid 12) := box12112_11_gram369_run32Rows.map Grid.ofRows
private theorem box12112_11_gram369_run32_eq : (box12112_11_gram369_run0.bind (run row12112Orientation.signs 8 0x805151bab1a5a194b563b372b172a172)) = box12112_11_gram369_run32 := by decide +kernel

private theorem box12112_11_gram369_run : box12112_11_gram361_right.bind (run row12112Orientation.signs 40 0x805151bab1a5a194b563b372b172a172a251a94172859183b263b372a172936275329271a2517285b263a1727532a2517521b387a1947283918371839362b1628152b832653281326132513292712130) = box12112_11_gram369_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x805151bab1a5a194b563b372b172a172a251a94172859183b263b372a172936275329271a2517285b263a1727532a2517521b387a1947283918371839362b1628152b832653281326132513292712130 box12112_11_gram369_run0_eq (box12112_11_gram369_run32_eq)

def box12112_11_gram369 : Tree 12 := .close 40 0x805151bab1a5a194b563b372b172a172a251a94172859183b263b372a172936275329271a2517285b263a1727532a2517521b387a1947283918371839362b1628152b832653281326132513292712130
private theorem box12112_11_gram369_checked : box12112_11_gram369.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram361_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram369_run (by decide +kernel)

def box12112_11_gram361 : Tree 12 := .split 4 0x7285756376838632 2 3 (33659454462044) box12112_11_gram362 box12112_11_gram369
private theorem box12112_11_gram361_checked : box12112_11_gram361.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram359_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram361_run box12112_11_gram361_left_eq box12112_11_gram361_right_eq box12112_11_gram362_checked box12112_11_gram369_checked

def box12112_11_gram359 : Tree 12 := .split 5 0xb2635163516265326132 2 8 (-182694384847536) box12112_11_gram360 box12112_11_gram361
private theorem box12112_11_gram359_checked : box12112_11_gram359.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram358_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram359_run box12112_11_gram359_left_eq box12112_11_gram359_right_eq box12112_11_gram360_checked box12112_11_gram361_checked

private def box12112_11_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram358_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132))).map Grid.toRows)
private def box12112_11_gram370_run0 : Option (Grid 12) := box12112_11_gram370_run0Rows.map Grid.ofRows
private theorem box12112_11_gram370_run0_eq : (box12112_11_gram358_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132)) = box12112_11_gram370_run0 := by decide +kernel

private theorem box12112_11_gram370_run : box12112_11_gram358_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132) = box12112_11_gram370_run0 :=
  box12112_11_gram370_run0_eq

private def box12112_11_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram370_run0 0 0 2 8 (-182694384847536) false).map Grid.toRows)
private def box12112_11_gram370_left : Option (Grid 12) := box12112_11_gram370_leftRows.map Grid.ofRows
private theorem box12112_11_gram370_left_eq : splitChild? row12112Orientation.signs box12112_11_gram370_run0 0 0 2 8 (-182694384847536) false = box12112_11_gram370_left := by decide +kernel

private def box12112_11_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram370_run0 0 0 2 8 (-182694384847536) true).map Grid.toRows)
private def box12112_11_gram370_right : Option (Grid 12) := box12112_11_gram370_rightRows.map Grid.ofRows
private theorem box12112_11_gram370_right_eq : splitChild? row12112Orientation.signs box12112_11_gram370_run0 0 0 2 8 (-182694384847536) true = box12112_11_gram370_right := by decide +kernel

private def box12112_11_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram370_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_11_gram371_run0 : Option (Grid 12) := box12112_11_gram371_run0Rows.map Grid.ofRows
private theorem box12112_11_gram371_run0_eq : (box12112_11_gram370_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_11_gram371_run0 := by decide +kernel

private theorem box12112_11_gram371_run : box12112_11_gram370_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_11_gram371_run0 :=
  box12112_11_gram371_run0_eq

def box12112_11_gram371 : Tree 12 := .close 1 0x8120
private theorem box12112_11_gram371_checked : box12112_11_gram371.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram370_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram371_run (by decide +kernel)

private def box12112_11_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram370_right.bind (run row12112Orientation.signs 15 0xb263b3727285b173b263b37275327285b263b37275327285b26375327285))).map Grid.toRows)
private def box12112_11_gram372_run0 : Option (Grid 12) := box12112_11_gram372_run0Rows.map Grid.ofRows
private theorem box12112_11_gram372_run0_eq : (box12112_11_gram370_right.bind (run row12112Orientation.signs 15 0xb263b3727285b173b263b37275327285b263b37275327285b26375327285)) = box12112_11_gram372_run0 := by decide +kernel

private theorem box12112_11_gram372_run : box12112_11_gram370_right.bind (run row12112Orientation.signs 15 0xb263b3727285b173b263b37275327285b263b37275327285b26375327285) = box12112_11_gram372_run0 :=
  box12112_11_gram372_run0_eq

private def box12112_11_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram372_run0 0 0 2 3 (33659454462044) false).map Grid.toRows)
private def box12112_11_gram372_left : Option (Grid 12) := box12112_11_gram372_leftRows.map Grid.ofRows
private theorem box12112_11_gram372_left_eq : splitChild? row12112Orientation.signs box12112_11_gram372_run0 0 0 2 3 (33659454462044) false = box12112_11_gram372_left := by decide +kernel

private def box12112_11_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram372_run0 0 0 2 3 (33659454462044) true).map Grid.toRows)
private def box12112_11_gram372_right : Option (Grid 12) := box12112_11_gram372_rightRows.map Grid.ofRows
private theorem box12112_11_gram372_right_eq : splitChild? row12112Orientation.signs box12112_11_gram372_run0 0 0 2 3 (33659454462044) true = box12112_11_gram372_right := by decide +kernel

private def box12112_11_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram372_left.bind (run row12112Orientation.signs 23 0xa285b26376b2b372a8b57285b563b263b372b83275327285b263b3727532421072857283b2637532653251322130))).map Grid.toRows)
private def box12112_11_gram373_run0 : Option (Grid 12) := box12112_11_gram373_run0Rows.map Grid.ofRows
private theorem box12112_11_gram373_run0_eq : (box12112_11_gram372_left.bind (run row12112Orientation.signs 23 0xa285b26376b2b372a8b57285b563b263b372b83275327285b263b3727532421072857283b2637532653251322130)) = box12112_11_gram373_run0 := by decide +kernel

private theorem box12112_11_gram373_run : box12112_11_gram372_left.bind (run row12112Orientation.signs 23 0xa285b26376b2b372a8b57285b563b263b372b83275327285b263b3727532421072857283b2637532653251322130) = box12112_11_gram373_run0 :=
  box12112_11_gram373_run0_eq

private def box12112_11_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram373_run0 0 0 3 6 (49902999851959) false).map Grid.toRows)
private def box12112_11_gram373_left : Option (Grid 12) := box12112_11_gram373_leftRows.map Grid.ofRows
private theorem box12112_11_gram373_left_eq : splitChild? row12112Orientation.signs box12112_11_gram373_run0 0 0 3 6 (49902999851959) false = box12112_11_gram373_left := by decide +kernel

private def box12112_11_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram373_run0 0 0 3 6 (49902999851959) true).map Grid.toRows)
private def box12112_11_gram373_right : Option (Grid 12) := box12112_11_gram373_rightRows.map Grid.ofRows
private theorem box12112_11_gram373_right_eq : splitChild? row12112Orientation.signs box12112_11_gram373_run0 0 0 3 6 (49902999851959) true = box12112_11_gram373_right := by decide +kernel

private def box12112_11_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram373_left.bind (run row12112Orientation.signs 12 0xb263b5637563a8b576b2b372b362b832b263516365326132))).map Grid.toRows)
private def box12112_11_gram374_run0 : Option (Grid 12) := box12112_11_gram374_run0Rows.map Grid.ofRows
private theorem box12112_11_gram374_run0_eq : (box12112_11_gram373_left.bind (run row12112Orientation.signs 12 0xb263b5637563a8b576b2b372b362b832b263516365326132)) = box12112_11_gram374_run0 := by decide +kernel

private theorem box12112_11_gram374_run : box12112_11_gram373_left.bind (run row12112Orientation.signs 12 0xb263b5637563a8b576b2b372b362b832b263516365326132) = box12112_11_gram374_run0 :=
  box12112_11_gram374_run0_eq

private def box12112_11_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram374_run0 0 0 2 8 (-171039327981249) false).map Grid.toRows)
private def box12112_11_gram374_left : Option (Grid 12) := box12112_11_gram374_leftRows.map Grid.ofRows
private theorem box12112_11_gram374_left_eq : splitChild? row12112Orientation.signs box12112_11_gram374_run0 0 0 2 8 (-171039327981249) false = box12112_11_gram374_left := by decide +kernel

private def box12112_11_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram374_run0 0 0 2 8 (-171039327981249) true).map Grid.toRows)
private def box12112_11_gram374_right : Option (Grid 12) := box12112_11_gram374_rightRows.map Grid.ofRows
private theorem box12112_11_gram374_right_eq : splitChild? row12112Orientation.signs box12112_11_gram374_run0 0 0 2 8 (-171039327981249) true = box12112_11_gram374_right := by decide +kernel

private def box12112_11_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram374_left.bind (run row12112Orientation.signs 31 0x51bab1a4b563b372a172b432b132713242514310a28572857563b263a7b276b2b372405154baa2b8a8b5a7b5a2857283b56375635163506353825082b832))).map Grid.toRows)
private def box12112_11_gram375_run0 : Option (Grid 12) := box12112_11_gram375_run0Rows.map Grid.ofRows
private theorem box12112_11_gram375_run0_eq : (box12112_11_gram374_left.bind (run row12112Orientation.signs 31 0x51bab1a4b563b372a172b432b132713242514310a28572857563b263a7b276b2b372405154baa2b8a8b5a7b5a2857283b56375635163506353825082b832)) = box12112_11_gram375_run0 := by decide +kernel

private theorem box12112_11_gram375_run : box12112_11_gram374_left.bind (run row12112Orientation.signs 31 0x51bab1a4b563b372a172b432b132713242514310a28572857563b263a7b276b2b372405154baa2b8a8b5a7b5a2857283b56375635163506353825082b832) = box12112_11_gram375_run0 :=
  box12112_11_gram375_run0_eq

def box12112_11_gram375 : Tree 12 := .close 31 0x51bab1a4b563b372a172b432b132713242514310a28572857563b263a7b276b2b372405154baa2b8a8b5a7b5a2857283b56375635163506353825082b832
private theorem box12112_11_gram375_checked : box12112_11_gram375.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram374_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram375_run (by decide +kernel)

private def box12112_11_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram374_right.bind (run row12112Orientation.signs 31 0x325151bab1a5b563b372a172b1327132a2b8a8b5a2857285b5637563b263a7b276b2b372b832a8b5a7b5a2857285b5637563b26376b2b372a8b57285b832))).map Grid.toRows)
private def box12112_11_gram376_run0 : Option (Grid 12) := box12112_11_gram376_run0Rows.map Grid.ofRows
private theorem box12112_11_gram376_run0_eq : (box12112_11_gram374_right.bind (run row12112Orientation.signs 31 0x325151bab1a5b563b372a172b1327132a2b8a8b5a2857285b5637563b263a7b276b2b372b832a8b5a7b5a2857285b5637563b26376b2b372a8b57285b832)) = box12112_11_gram376_run0 := by decide +kernel

private theorem box12112_11_gram376_run : box12112_11_gram374_right.bind (run row12112Orientation.signs 31 0x325151bab1a5b563b372a172b1327132a2b8a8b5a2857285b5637563b263a7b276b2b372b832a8b5a7b5a2857285b5637563b26376b2b372a8b57285b832) = box12112_11_gram376_run0 :=
  box12112_11_gram376_run0_eq

def box12112_11_gram376 : Tree 12 := .close 31 0x325151bab1a5b563b372a172b1327132a2b8a8b5a2857285b5637563b263a7b276b2b372b832a8b5a7b5a2857285b5637563b26376b2b372a8b57285b832
private theorem box12112_11_gram376_checked : box12112_11_gram376.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram374_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram376_run (by decide +kernel)

def box12112_11_gram374 : Tree 12 := .split 12 0xb263b5637563a8b576b2b372b362b832b263516365326132 2 8 (-171039327981249) box12112_11_gram375 box12112_11_gram376
private theorem box12112_11_gram374_checked : box12112_11_gram374.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram373_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram374_run box12112_11_gram374_left_eq box12112_11_gram374_right_eq box12112_11_gram375_checked box12112_11_gram376_checked

private def box12112_11_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram373_right.bind (run row12112Orientation.signs 32 0x51bab1a5b5635163b372b362b132a132a3b8a2b85386a8b5a2857285b8738673b5637563b26376b2a3b2b372b362a352a152a2b8a3b6a8b5728572b3b873b5637563b2638653b36265326132))).map Grid.toRows)
private def box12112_11_gram377_run0 : Option (Grid 12) := box12112_11_gram377_run0Rows.map Grid.ofRows
private theorem box12112_11_gram377_run0_eq : (box12112_11_gram373_right.bind (run row12112Orientation.signs 32 0x51bab1a5b5635163b372b362b132a132a3b8a2b85386a8b5a2857285b8738673b5637563b26376b2a3b2b372b362a352a152a2b8a3b6a8b5728572b3b873b5637563b2638653b36265326132)) = box12112_11_gram377_run0 := by decide +kernel

private def box12112_11_gram377_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram377_run0.bind (run row12112Orientation.signs 6 0x51bab1a5b5635163b372b362))).map Grid.toRows)
private def box12112_11_gram377_run32 : Option (Grid 12) := box12112_11_gram377_run32Rows.map Grid.ofRows
private theorem box12112_11_gram377_run32_eq : (box12112_11_gram377_run0.bind (run row12112Orientation.signs 6 0x51bab1a5b5635163b372b362)) = box12112_11_gram377_run32 := by decide +kernel

private theorem box12112_11_gram377_run : box12112_11_gram373_right.bind (run row12112Orientation.signs 38 0x51bab1a5b5635163b372b362b132a132a3b8a2b85386a8b5a2857285b8738673b5637563b26376b2a3b2b372b362a352a152a2b8a3b6a8b5728572b3b873b5637563b2638653b36265326132) = box12112_11_gram377_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x51bab1a5b5635163b372b362b132a132a3b8a2b85386a8b5a2857285b8738673b5637563b26376b2a3b2b372b362a352a152a2b8a3b6a8b5728572b3b873b5637563b2638653b36265326132 box12112_11_gram377_run0_eq (box12112_11_gram377_run32_eq)

def box12112_11_gram377 : Tree 12 := .close 38 0x51bab1a5b5635163b372b362b132a132a3b8a2b85386a8b5a2857285b8738673b5637563b26376b2a3b2b372b362a352a152a2b8a3b6a8b5728572b3b873b5637563b2638653b36265326132
private theorem box12112_11_gram377_checked : box12112_11_gram377.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram373_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram377_run (by decide +kernel)

def box12112_11_gram373 : Tree 12 := .split 23 0xa285b26376b2b372a8b57285b563b263b372b83275327285b263b3727532421072857283b2637532653251322130 3 6 (49902999851959) box12112_11_gram374 box12112_11_gram377
private theorem box12112_11_gram373_checked : box12112_11_gram373.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram372_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram373_run box12112_11_gram373_left_eq box12112_11_gram373_right_eq box12112_11_gram374_checked box12112_11_gram377_checked

private def box12112_11_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram372_right.bind (run row12112Orientation.signs 32 0x51bab1a5a1949183b563b3729362a152b132a2b19271b321b1a5a1949183b563b263b372a1729362b13271329271a28572859183b263b37293627532728572837183b263b3728152753265328132513292712130))).map Grid.toRows)
private def box12112_11_gram378_run0 : Option (Grid 12) := box12112_11_gram378_run0Rows.map Grid.ofRows
private theorem box12112_11_gram378_run0_eq : (box12112_11_gram372_right.bind (run row12112Orientation.signs 32 0x51bab1a5a1949183b563b3729362a152b132a2b19271b321b1a5a1949183b563b263b372a1729362b13271329271a28572859183b263b37293627532728572837183b263b3728152753265328132513292712130)) = box12112_11_gram378_run0 := by decide +kernel

private def box12112_11_gram378_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram378_run0.bind (run row12112Orientation.signs 10 0x51bab1a5a1949183b563b3729362a152b132a2b1))).map Grid.toRows)
private def box12112_11_gram378_run32 : Option (Grid 12) := box12112_11_gram378_run32Rows.map Grid.ofRows
private theorem box12112_11_gram378_run32_eq : (box12112_11_gram378_run0.bind (run row12112Orientation.signs 10 0x51bab1a5a1949183b563b3729362a152b132a2b1)) = box12112_11_gram378_run32 := by decide +kernel

private theorem box12112_11_gram378_run : box12112_11_gram372_right.bind (run row12112Orientation.signs 42 0x51bab1a5a1949183b563b3729362a152b132a2b19271b321b1a5a1949183b563b263b372a1729362b13271329271a28572859183b263b37293627532728572837183b263b3728152753265328132513292712130) = box12112_11_gram378_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x51bab1a5a1949183b563b3729362a152b132a2b19271b321b1a5a1949183b563b263b372a1729362b13271329271a28572859183b263b37293627532728572837183b263b3728152753265328132513292712130 box12112_11_gram378_run0_eq (box12112_11_gram378_run32_eq)

def box12112_11_gram378 : Tree 12 := .close 42 0x51bab1a5a1949183b563b3729362a152b132a2b19271b321b1a5a1949183b563b263b372a1729362b13271329271a28572859183b263b37293627532728572837183b263b3728152753265328132513292712130
private theorem box12112_11_gram378_checked : box12112_11_gram378.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram372_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram378_run (by decide +kernel)

def box12112_11_gram372 : Tree 12 := .split 15 0xb263b3727285b173b263b37275327285b263b37275327285b26375327285 2 3 (33659454462044) box12112_11_gram373 box12112_11_gram378
private theorem box12112_11_gram372_checked : box12112_11_gram372.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram370_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram372_run box12112_11_gram372_left_eq box12112_11_gram372_right_eq box12112_11_gram373_checked box12112_11_gram378_checked

def box12112_11_gram370 : Tree 12 := .split 6 0x756376835163516265326132 2 8 (-182694384847536) box12112_11_gram371 box12112_11_gram372
private theorem box12112_11_gram370_checked : box12112_11_gram370.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram358_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram370_run box12112_11_gram370_left_eq box12112_11_gram370_right_eq box12112_11_gram371_checked box12112_11_gram372_checked

def box12112_11_gram358 : Tree 12 := .split 2 0x72832130 3 6 (37895192257486) box12112_11_gram359 box12112_11_gram370
private theorem box12112_11_gram358_checked : box12112_11_gram358.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram357_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram358_run box12112_11_gram358_left_eq box12112_11_gram358_right_eq box12112_11_gram359_checked box12112_11_gram370_checked

private def box12112_11_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram357_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_11_gram379_run0 : Option (Grid 12) := box12112_11_gram379_run0Rows.map Grid.ofRows
private theorem box12112_11_gram379_run0_eq : (box12112_11_gram357_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_11_gram379_run0 := by decide +kernel

private theorem box12112_11_gram379_run : box12112_11_gram357_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_11_gram379_run0 :=
  box12112_11_gram379_run0_eq

def box12112_11_gram379 : Tree 12 := .close 1 0x8032
private theorem box12112_11_gram379_checked : box12112_11_gram379.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram357_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram379_run (by decide +kernel)

def box12112_11_gram357 : Tree 12 := .split 1 0x8652 2 3 (47795320204573) box12112_11_gram358 box12112_11_gram379
theorem box12112_11_gram357_checked : box12112_11_gram357.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram356_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram357_run box12112_11_gram357_left_eq box12112_11_gram357_right_eq box12112_11_gram358_checked box12112_11_gram379_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
