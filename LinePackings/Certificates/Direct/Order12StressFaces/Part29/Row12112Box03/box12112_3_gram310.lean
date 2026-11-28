module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box03.Bounds

/-! # Gram checks for row 12112 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_3_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram309_left.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_3_gram310_run0 : Option (Grid 12) := box12112_3_gram310_run0Rows.map Grid.ofRows
private theorem box12112_3_gram310_run0_eq : (box12112_3_gram309_left.bind (run row12112Orientation.signs 1 0x8652)) = box12112_3_gram310_run0 := by decide +kernel

private theorem box12112_3_gram310_run : box12112_3_gram309_left.bind (run row12112Orientation.signs 1 0x8652) = box12112_3_gram310_run0 :=
  box12112_3_gram310_run0_eq

private def box12112_3_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram310_run0 0 0 2 3 (46295951994433) false).map Grid.toRows)
private def box12112_3_gram310_left : Option (Grid 12) := box12112_3_gram310_leftRows.map Grid.ofRows
private theorem box12112_3_gram310_left_eq : splitChild? row12112Orientation.signs box12112_3_gram310_run0 0 0 2 3 (46295951994433) false = box12112_3_gram310_left := by decide +kernel

private def box12112_3_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram310_run0 0 0 2 3 (46295951994433) true).map Grid.toRows)
private def box12112_3_gram310_right : Option (Grid 12) := box12112_3_gram310_rightRows.map Grid.ofRows
private theorem box12112_3_gram310_right_eq : splitChild? row12112Orientation.signs box12112_3_gram310_run0 0 0 2 3 (46295951994433) true = box12112_3_gram310_right := by decide +kernel

private def box12112_3_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram310_left.bind (run row12112Orientation.signs 20 0xb387b873b263b362b387b873b263b362b387b873b263b387b873b173b387b873b3627283b2632130))).map Grid.toRows)
private def box12112_3_gram311_run0 : Option (Grid 12) := box12112_3_gram311_run0Rows.map Grid.ofRows
private theorem box12112_3_gram311_run0_eq : (box12112_3_gram310_left.bind (run row12112Orientation.signs 20 0xb387b873b263b362b387b873b263b362b387b873b263b387b873b173b387b873b3627283b2632130)) = box12112_3_gram311_run0 := by decide +kernel

private theorem box12112_3_gram311_run : box12112_3_gram310_left.bind (run row12112Orientation.signs 20 0xb387b873b263b362b387b873b263b362b387b873b263b387b873b173b387b873b3627283b2632130) = box12112_3_gram311_run0 :=
  box12112_3_gram311_run0_eq

private def box12112_3_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram311_run0 0 0 3 6 (83357684625590) false).map Grid.toRows)
private def box12112_3_gram311_left : Option (Grid 12) := box12112_3_gram311_leftRows.map Grid.ofRows
private theorem box12112_3_gram311_left_eq : splitChild? row12112Orientation.signs box12112_3_gram311_run0 0 0 3 6 (83357684625590) false = box12112_3_gram311_left := by decide +kernel

private def box12112_3_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram311_run0 0 0 3 6 (83357684625590) true).map Grid.toRows)
private def box12112_3_gram311_right : Option (Grid 12) := box12112_3_gram311_rightRows.map Grid.ofRows
private theorem box12112_3_gram311_right_eq : splitChild? row12112Orientation.signs box12112_3_gram311_run0 0 0 3 6 (83357684625590) true = box12112_3_gram311_right := by decide +kernel

private def box12112_3_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram311_left.bind (run row12112Orientation.signs 13 0xb387b873b263b362b387b8737563b26376838653b36265326132))).map Grid.toRows)
private def box12112_3_gram312_run0 : Option (Grid 12) := box12112_3_gram312_run0Rows.map Grid.ofRows
private theorem box12112_3_gram312_run0_eq : (box12112_3_gram311_left.bind (run row12112Orientation.signs 13 0xb387b873b263b362b387b8737563b26376838653b36265326132)) = box12112_3_gram312_run0 := by decide +kernel

private theorem box12112_3_gram312_run : box12112_3_gram311_left.bind (run row12112Orientation.signs 13 0xb387b873b263b362b387b8737563b26376838653b36265326132) = box12112_3_gram312_run0 :=
  box12112_3_gram312_run0_eq

private def box12112_3_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram312_run0 0 0 2 8 (-180863021787638) false).map Grid.toRows)
private def box12112_3_gram312_left : Option (Grid 12) := box12112_3_gram312_leftRows.map Grid.ofRows
private theorem box12112_3_gram312_left_eq : splitChild? row12112Orientation.signs box12112_3_gram312_run0 0 0 2 8 (-180863021787638) false = box12112_3_gram312_left := by decide +kernel

private def box12112_3_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram312_run0 0 0 2 8 (-180863021787638) true).map Grid.toRows)
private def box12112_3_gram312_right : Option (Grid 12) := box12112_3_gram312_rightRows.map Grid.ofRows
private theorem box12112_3_gram312_right_eq : splitChild? row12112Orientation.signs box12112_3_gram312_run0 0 0 2 8 (-180863021787638) true = box12112_3_gram312_right := by decide +kernel

private def box12112_3_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram312_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b583b873b5635382b372b3626532b132a132813251323280a15021305120a3b8a2b8a0b8a3b7a0b75386a8b5a785a28572857085b583b8738273b5637563b263b063506376b2b372b362b06265325132803270326032328021305386a8b572857283b873b5637563b263865376b2b372b3626532803232805386728572837563b2635163865376b25382b36251626532803232806130b387538672857283b8737563b263538260825082b36286528032))).map Grid.toRows)
private def box12112_3_gram313_run0 : Option (Grid 12) := box12112_3_gram313_run0Rows.map Grid.ofRows
private theorem box12112_3_gram313_run0_eq : (box12112_3_gram312_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b583b873b5635382b372b3626532b132a132813251323280a15021305120a3b8a2b8a0b8a3b7a0b75386a8b5a785a28572857085b583b8738273b5637563b263b063506376b2b372b362b06265325132803270326032328021305386a8b572857283b873b5637563b263865376b2b372b3626532803232805386728572837563b2635163865376b25382b36251626532803232806130b387538672857283b8737563b263538260825082b36286528032)) = box12112_3_gram313_run0 := by decide +kernel

private def box12112_3_gram313_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram313_run0.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b583b873b5635382b372b3626532b132a132813251323280a15021305120a3b8a2b8a0b8a3b7a0b75386a8b5a785a28572857085b583b8738273b5637563b263b063506376b2b372b362b06265325132803270326032328021305386a8b572857283b873b5637563b263865376b2b372))).map Grid.toRows)
private def box12112_3_gram313_run32 : Option (Grid 12) := box12112_3_gram313_run32Rows.map Grid.ofRows
private theorem box12112_3_gram313_run32_eq : (box12112_3_gram313_run0.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b583b873b5635382b372b3626532b132a132813251323280a15021305120a3b8a2b8a0b8a3b7a0b75386a8b5a785a28572857085b583b8738273b5637563b263b063506376b2b372b362b06265325132803270326032328021305386a8b572857283b873b5637563b263865376b2b372)) = box12112_3_gram313_run32 := by decide +kernel

private def box12112_3_gram313_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram313_run32.bind (run row12112Orientation.signs 28 0x51baa1b8a8b5b1a5b583b873b5635382b372b3626532b132a132813251323280a15021305120a3b8a2b8a0b8a3b7a0b75386a8b5a785a285))).map Grid.toRows)
private def box12112_3_gram313_run64 : Option (Grid 12) := box12112_3_gram313_run64Rows.map Grid.ofRows
private theorem box12112_3_gram313_run64_eq : (box12112_3_gram313_run32.bind (run row12112Orientation.signs 28 0x51baa1b8a8b5b1a5b583b873b5635382b372b3626532b132a132813251323280a15021305120a3b8a2b8a0b8a3b7a0b75386a8b5a785a285)) = box12112_3_gram313_run64 := by decide +kernel

private theorem box12112_3_gram313_run : box12112_3_gram312_left.bind (run row12112Orientation.signs 92 0x51baa1b8a8b5b1a5b583b873b5635382b372b3626532b132a132813251323280a15021305120a3b8a2b8a0b8a3b7a0b75386a8b5a785a28572857085b583b8738273b5637563b263b063506376b2b372b362b06265325132803270326032328021305386a8b572857283b873b5637563b263865376b2b372b3626532803232805386728572837563b2635163865376b25382b36251626532803232806130b387538672857283b8737563b263538260825082b36286528032) = box12112_3_gram313_run64 :=
  run_from_eq row12112Orientation.signs 32 60 0x51baa1b8a8b5b1a5b583b873b5635382b372b3626532b132a132813251323280a15021305120a3b8a2b8a0b8a3b7a0b75386a8b5a785a28572857085b583b8738273b5637563b263b063506376b2b372b362b06265325132803270326032328021305386a8b572857283b873b5637563b263865376b2b372b3626532803232805386728572837563b2635163865376b25382b36251626532803232806130b387538672857283b8737563b263538260825082b36286528032 box12112_3_gram313_run0_eq (run_from_eq row12112Orientation.signs 32 28 0x51baa1b8a8b5b1a5b583b873b5635382b372b3626532b132a132813251323280a15021305120a3b8a2b8a0b8a3b7a0b75386a8b5a785a28572857085b583b8738273b5637563b263b063506376b2b372b362b06265325132803270326032328021305386a8b572857283b873b5637563b263865376b2b372 box12112_3_gram313_run32_eq (box12112_3_gram313_run64_eq))

def box12112_3_gram313 : Tree 12 := .close 92 0x51baa1b8a8b5b1a5b583b873b5635382b372b3626532b132a132813251323280a15021305120a3b8a2b8a0b8a3b7a0b75386a8b5a785a28572857085b583b8738273b5637563b263b063506376b2b372b362b06265325132803270326032328021305386a8b572857283b873b5637563b263865376b2b372b3626532803232805386728572837563b2635163865376b25382b36251626532803232806130b387538672857283b8737563b263538260825082b36286528032
private theorem box12112_3_gram313_checked : box12112_3_gram313.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram312_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram313_run (by decide +kernel)

private def box12112_3_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram312_right.bind (run row12112Orientation.signs 32 0xa3b8a2b8a285b873b372a172b362a8527132a2b8a285728572b3b8737563b26376b2b372b362a852a2b8a285728572b3b8737563b26376b2b372b362a3b7a8b5728572b3b873b5637563b26376b2b372b362a721a2b8a285728572b3b8737563b26376b2b372b36272b3b263516351b2b372b362b1327285b5637563b263b372a8b5728576b3b263b372b36275b87285b873b5637563b26376b2b372b362b263b372b362b263b3727285b263))).map Grid.toRows)
private def box12112_3_gram314_run0 : Option (Grid 12) := box12112_3_gram314_run0Rows.map Grid.ofRows
private theorem box12112_3_gram314_run0_eq : (box12112_3_gram312_right.bind (run row12112Orientation.signs 32 0xa3b8a2b8a285b873b372a172b362a8527132a2b8a285728572b3b8737563b26376b2b372b362a852a2b8a285728572b3b8737563b26376b2b372b362a3b7a8b5728572b3b873b5637563b26376b2b372b362a721a2b8a285728572b3b8737563b26376b2b372b36272b3b263516351b2b372b362b1327285b5637563b263b372a8b5728576b3b263b372b36275b87285b873b5637563b26376b2b372b362b263b372b362b263b3727285b263)) = box12112_3_gram314_run0 := by decide +kernel

private def box12112_3_gram314_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram314_run0.bind (run row12112Orientation.signs 32 0xa3b8a2b8a285b873b372a172b362a8527132a2b8a285728572b3b8737563b26376b2b372b362a852a2b8a285728572b3b8737563b26376b2b372b362a3b7a8b5728572b3b873b5637563b26376b2b372b362a721a2b8a285728572b3b8737563b26376b2b372b36272b3b263))).map Grid.toRows)
private def box12112_3_gram314_run32 : Option (Grid 12) := box12112_3_gram314_run32Rows.map Grid.ofRows
private theorem box12112_3_gram314_run32_eq : (box12112_3_gram314_run0.bind (run row12112Orientation.signs 32 0xa3b8a2b8a285b873b372a172b362a8527132a2b8a285728572b3b8737563b26376b2b372b362a852a2b8a285728572b3b8737563b26376b2b372b362a3b7a8b5728572b3b873b5637563b26376b2b372b362a721a2b8a285728572b3b8737563b26376b2b372b36272b3b263)) = box12112_3_gram314_run32 := by decide +kernel

private def box12112_3_gram314_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram314_run32.bind (run row12112Orientation.signs 22 0xa3b8a2b8a285b873b372a172b362a8527132a2b8a285728572b3b8737563b26376b2b372b362a852a2b8a285))).map Grid.toRows)
private def box12112_3_gram314_run64 : Option (Grid 12) := box12112_3_gram314_run64Rows.map Grid.ofRows
private theorem box12112_3_gram314_run64_eq : (box12112_3_gram314_run32.bind (run row12112Orientation.signs 22 0xa3b8a2b8a285b873b372a172b362a8527132a2b8a285728572b3b8737563b26376b2b372b362a852a2b8a285)) = box12112_3_gram314_run64 := by decide +kernel

private theorem box12112_3_gram314_run : box12112_3_gram312_right.bind (run row12112Orientation.signs 86 0xa3b8a2b8a285b873b372a172b362a8527132a2b8a285728572b3b8737563b26376b2b372b362a852a2b8a285728572b3b8737563b26376b2b372b362a3b7a8b5728572b3b873b5637563b26376b2b372b362a721a2b8a285728572b3b8737563b26376b2b372b36272b3b263516351b2b372b362b1327285b5637563b263b372a8b5728576b3b263b372b36275b87285b873b5637563b26376b2b372b362b263b372b362b263b3727285b263) = box12112_3_gram314_run64 :=
  run_from_eq row12112Orientation.signs 32 54 0xa3b8a2b8a285b873b372a172b362a8527132a2b8a285728572b3b8737563b26376b2b372b362a852a2b8a285728572b3b8737563b26376b2b372b362a3b7a8b5728572b3b873b5637563b26376b2b372b362a721a2b8a285728572b3b8737563b26376b2b372b36272b3b263516351b2b372b362b1327285b5637563b263b372a8b5728576b3b263b372b36275b87285b873b5637563b26376b2b372b362b263b372b362b263b3727285b263 box12112_3_gram314_run0_eq (run_from_eq row12112Orientation.signs 32 22 0xa3b8a2b8a285b873b372a172b362a8527132a2b8a285728572b3b8737563b26376b2b372b362a852a2b8a285728572b3b8737563b26376b2b372b362a3b7a8b5728572b3b873b5637563b26376b2b372b362a721a2b8a285728572b3b8737563b26376b2b372b36272b3b263 box12112_3_gram314_run32_eq (box12112_3_gram314_run64_eq))

private def box12112_3_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram314_run64 0 0 2 3 (30756420814440) false).map Grid.toRows)
private def box12112_3_gram314_left : Option (Grid 12) := box12112_3_gram314_leftRows.map Grid.ofRows
private theorem box12112_3_gram314_left_eq : splitChild? row12112Orientation.signs box12112_3_gram314_run64 0 0 2 3 (30756420814440) false = box12112_3_gram314_left := by decide +kernel

private def box12112_3_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram314_run64 0 0 2 3 (30756420814440) true).map Grid.toRows)
private def box12112_3_gram314_right : Option (Grid 12) := box12112_3_gram314_rightRows.map Grid.ofRows
private theorem box12112_3_gram314_right_eq : splitChild? row12112Orientation.signs box12112_3_gram314_run64 0 0 2 3 (30756420814440) true = box12112_3_gram314_right := by decide +kernel

private def box12112_3_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram314_left.bind (run row12112Orientation.signs 16 0x51baa1b85187a8b575b381b3b583b183b873b372b3628152b132a13251322130))).map Grid.toRows)
private def box12112_3_gram315_run0 : Option (Grid 12) := box12112_3_gram315_run0Rows.map Grid.ofRows
private theorem box12112_3_gram315_run0_eq : (box12112_3_gram314_left.bind (run row12112Orientation.signs 16 0x51baa1b85187a8b575b381b3b583b183b873b372b3628152b132a13251322130)) = box12112_3_gram315_run0 := by decide +kernel

private theorem box12112_3_gram315_run : box12112_3_gram314_left.bind (run row12112Orientation.signs 16 0x51baa1b85187a8b575b381b3b583b183b873b372b3628152b132a13251322130) = box12112_3_gram315_run0 :=
  box12112_3_gram315_run0_eq

def box12112_3_gram315 : Tree 12 := .close 16 0x51baa1b85187a8b575b381b3b583b183b873b372b3628152b132a13251322130
private theorem box12112_3_gram315_checked : box12112_3_gram315.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram314_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram315_run (by decide +kernel)

private def box12112_3_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram314_right.bind (run row12112Orientation.signs 7 0xb1a5a1949172b132a13251322130))).map Grid.toRows)
private def box12112_3_gram316_run0 : Option (Grid 12) := box12112_3_gram316_run0Rows.map Grid.ofRows
private theorem box12112_3_gram316_run0_eq : (box12112_3_gram314_right.bind (run row12112Orientation.signs 7 0xb1a5a1949172b132a13251322130)) = box12112_3_gram316_run0 := by decide +kernel

private theorem box12112_3_gram316_run : box12112_3_gram314_right.bind (run row12112Orientation.signs 7 0xb1a5a1949172b132a13251322130) = box12112_3_gram316_run0 :=
  box12112_3_gram316_run0_eq

def box12112_3_gram316 : Tree 12 := .close 7 0xb1a5a1949172b132a13251322130
private theorem box12112_3_gram316_checked : box12112_3_gram316.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram314_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram316_run (by decide +kernel)

def box12112_3_gram314 : Tree 12 := .split 86 0xa3b8a2b8a285b873b372a172b362a8527132a2b8a285728572b3b8737563b26376b2b372b362a852a2b8a285728572b3b8737563b26376b2b372b362a3b7a8b5728572b3b873b5637563b26376b2b372b362a721a2b8a285728572b3b8737563b26376b2b372b36272b3b263516351b2b372b362b1327285b5637563b263b372a8b5728576b3b263b372b36275b87285b873b5637563b26376b2b372b362b263b372b362b263b3727285b263 2 3 (30756420814440) box12112_3_gram315 box12112_3_gram316
private theorem box12112_3_gram314_checked : box12112_3_gram314.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram312_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram314_run box12112_3_gram314_left_eq box12112_3_gram314_right_eq box12112_3_gram315_checked box12112_3_gram316_checked

def box12112_3_gram312 : Tree 12 := .split 13 0xb387b873b263b362b387b8737563b26376838653b36265326132 2 8 (-180863021787638) box12112_3_gram313 box12112_3_gram314
private theorem box12112_3_gram312_checked : box12112_3_gram312.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram311_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram312_run box12112_3_gram312_left_eq box12112_3_gram312_right_eq box12112_3_gram313_checked box12112_3_gram314_checked

private def box12112_3_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram311_right.bind (run row12112Orientation.signs 32 0xa35232a1a231a321213032b6a365a253b3726532a132a231a321a6b853b87285a865a365b8738673b5637563b2638653a253b372b3626532a132a321a6b853b8a8b5a3b5728576b3b583b8738673b5637563b2638653a253b372b362a6326532a132a3b853b8a2b8a8b5a3b5728576b3b583b873b5637563b263a253b372b3626532a3b853b8728576b3b873b5637563b263b362653253b8b387a8b576b3b583b873b563b263b362653253b8a3b7b387a285b873b563b263b362a7b8b387a8b5b873b563b263b362b387b873b263b3626532))).map Grid.toRows)
private def box12112_3_gram317_run0 : Option (Grid 12) := box12112_3_gram317_run0Rows.map Grid.ofRows
private theorem box12112_3_gram317_run0_eq : (box12112_3_gram311_right.bind (run row12112Orientation.signs 32 0xa35232a1a231a321213032b6a365a253b3726532a132a231a321a6b853b87285a865a365b8738673b5637563b2638653a253b372b3626532a132a321a6b853b8a8b5a3b5728576b3b583b8738673b5637563b2638653a253b372b362a6326532a132a3b853b8a2b8a8b5a3b5728576b3b583b873b5637563b263a253b372b3626532a3b853b8728576b3b873b5637563b263b362653253b8b387a8b576b3b583b873b563b263b362653253b8a3b7b387a285b873b563b263b362a7b8b387a8b5b873b563b263b362b387b873b263b3626532)) = box12112_3_gram317_run0 := by decide +kernel

private def box12112_3_gram317_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram317_run0.bind (run row12112Orientation.signs 32 0xa35232a1a231a321213032b6a365a253b3726532a132a231a321a6b853b87285a865a365b8738673b5637563b2638653a253b372b3626532a132a321a6b853b8a8b5a3b5728576b3b583b8738673b5637563b2638653a253b372b362a6326532a132a3b853b8a2b8a8b5a3b5728576b3b583b873b5637563b263a253b372b3626532a3b853b8728576b3b873b5637563b263))).map Grid.toRows)
private def box12112_3_gram317_run32 : Option (Grid 12) := box12112_3_gram317_run32Rows.map Grid.ofRows
private theorem box12112_3_gram317_run32_eq : (box12112_3_gram317_run0.bind (run row12112Orientation.signs 32 0xa35232a1a231a321213032b6a365a253b3726532a132a231a321a6b853b87285a865a365b8738673b5637563b2638653a253b372b3626532a132a321a6b853b8a8b5a3b5728576b3b583b8738673b5637563b2638653a253b372b362a6326532a132a3b853b8a2b8a8b5a3b5728576b3b583b873b5637563b263a253b372b3626532a3b853b8728576b3b873b5637563b263)) = box12112_3_gram317_run32 := by decide +kernel

private def box12112_3_gram317_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram317_run32.bind (run row12112Orientation.signs 32 0xa35232a1a231a321213032b6a365a253b3726532a132a231a321a6b853b87285a865a365b8738673b5637563b2638653a253b372b3626532a132a321a6b853b8a8b5a3b5728576b3b583b8738673b5637563))).map Grid.toRows)
private def box12112_3_gram317_run64 : Option (Grid 12) := box12112_3_gram317_run64Rows.map Grid.ofRows
private theorem box12112_3_gram317_run64_eq : (box12112_3_gram317_run32.bind (run row12112Orientation.signs 32 0xa35232a1a231a321213032b6a365a253b3726532a132a231a321a6b853b87285a865a365b8738673b5637563b2638653a253b372b3626532a132a321a6b853b8a8b5a3b5728576b3b583b8738673b5637563)) = box12112_3_gram317_run64 := by decide +kernel

private def box12112_3_gram317_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram317_run64.bind (run row12112Orientation.signs 9 0xa35232a1a231a321213032b6a365a253b372))).map Grid.toRows)
private def box12112_3_gram317_run96 : Option (Grid 12) := box12112_3_gram317_run96Rows.map Grid.ofRows
private theorem box12112_3_gram317_run96_eq : (box12112_3_gram317_run64.bind (run row12112Orientation.signs 9 0xa35232a1a231a321213032b6a365a253b372)) = box12112_3_gram317_run96 := by decide +kernel

private theorem box12112_3_gram317_run : box12112_3_gram311_right.bind (run row12112Orientation.signs 105 0xa35232a1a231a321213032b6a365a253b3726532a132a231a321a6b853b87285a865a365b8738673b5637563b2638653a253b372b3626532a132a321a6b853b8a8b5a3b5728576b3b583b8738673b5637563b2638653a253b372b362a6326532a132a3b853b8a2b8a8b5a3b5728576b3b583b873b5637563b263a253b372b3626532a3b853b8728576b3b873b5637563b263b362653253b8b387a8b576b3b583b873b563b263b362653253b8a3b7b387a285b873b563b263b362a7b8b387a8b5b873b563b263b362b387b873b263b3626532) = box12112_3_gram317_run96 :=
  run_from_eq row12112Orientation.signs 32 73 0xa35232a1a231a321213032b6a365a253b3726532a132a231a321a6b853b87285a865a365b8738673b5637563b2638653a253b372b3626532a132a321a6b853b8a8b5a3b5728576b3b583b8738673b5637563b2638653a253b372b362a6326532a132a3b853b8a2b8a8b5a3b5728576b3b583b873b5637563b263a253b372b3626532a3b853b8728576b3b873b5637563b263b362653253b8b387a8b576b3b583b873b563b263b362653253b8a3b7b387a285b873b563b263b362a7b8b387a8b5b873b563b263b362b387b873b263b3626532 box12112_3_gram317_run0_eq (run_from_eq row12112Orientation.signs 32 41 0xa35232a1a231a321213032b6a365a253b3726532a132a231a321a6b853b87285a865a365b8738673b5637563b2638653a253b372b3626532a132a321a6b853b8a8b5a3b5728576b3b583b8738673b5637563b2638653a253b372b362a6326532a132a3b853b8a2b8a8b5a3b5728576b3b583b873b5637563b263a253b372b3626532a3b853b8728576b3b873b5637563b263 box12112_3_gram317_run32_eq (run_from_eq row12112Orientation.signs 32 9 0xa35232a1a231a321213032b6a365a253b3726532a132a231a321a6b853b87285a865a365b8738673b5637563b2638653a253b372b3626532a132a321a6b853b8a8b5a3b5728576b3b583b8738673b5637563 box12112_3_gram317_run64_eq (box12112_3_gram317_run96_eq)))

def box12112_3_gram317 : Tree 12 := .close 105 0xa35232a1a231a321213032b6a365a253b3726532a132a231a321a6b853b87285a865a365b8738673b5637563b2638653a253b372b3626532a132a321a6b853b8a8b5a3b5728576b3b583b8738673b5637563b2638653a253b372b362a6326532a132a3b853b8a2b8a8b5a3b5728576b3b583b873b5637563b263a253b372b3626532a3b853b8728576b3b873b5637563b263b362653253b8b387a8b576b3b583b873b563b263b362653253b8a3b7b387a285b873b563b263b362a7b8b387a8b5b873b563b263b362b387b873b263b3626532
private theorem box12112_3_gram317_checked : box12112_3_gram317.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram311_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram317_run (by decide +kernel)

def box12112_3_gram311 : Tree 12 := .split 20 0xb387b873b263b362b387b873b263b362b387b873b263b387b873b173b387b873b3627283b2632130 3 6 (83357684625590) box12112_3_gram312 box12112_3_gram317
private theorem box12112_3_gram311_checked : box12112_3_gram311.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram310_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram311_run box12112_3_gram311_left_eq box12112_3_gram311_right_eq box12112_3_gram312_checked box12112_3_gram317_checked

private def box12112_3_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram310_right.bind (run row12112Orientation.signs 1 0x5283))).map Grid.toRows)
private def box12112_3_gram318_run0 : Option (Grid 12) := box12112_3_gram318_run0Rows.map Grid.ofRows
private theorem box12112_3_gram318_run0_eq : (box12112_3_gram310_right.bind (run row12112Orientation.signs 1 0x5283)) = box12112_3_gram318_run0 := by decide +kernel

private theorem box12112_3_gram318_run : box12112_3_gram310_right.bind (run row12112Orientation.signs 1 0x5283) = box12112_3_gram318_run0 :=
  box12112_3_gram318_run0_eq

def box12112_3_gram318 : Tree 12 := .close 1 0x5283
private theorem box12112_3_gram318_checked : box12112_3_gram318.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram310_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram318_run (by decide +kernel)

def box12112_3_gram310 : Tree 12 := .split 1 0x8652 2 3 (46295951994433) box12112_3_gram311 box12112_3_gram318
theorem box12112_3_gram310_checked : box12112_3_gram310.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram309_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram310_run box12112_3_gram310_left_eq box12112_3_gram310_right_eq box12112_3_gram311_checked box12112_3_gram318_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
