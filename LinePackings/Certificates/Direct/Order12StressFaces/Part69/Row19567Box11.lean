module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19567 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19567_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19567Pattern row19567Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box19567_11_start : Option (Grid 12) := box19567_11_startRows.map Grid.ofRows
private theorem box19567_11_start_eq : (some (angleStart row19567Pattern row19567Cuts (207851678114774, 208221114021707))) = box19567_11_start := by decide +kernel

private def box19567_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_11_start.bind (run row19567Orientation.signs 17 0x21532130321091a4a17474a1a174215374a121303210a1742153ba71635121303210))).map Grid.toRows)
private def box19567_11_gram0_run0 : Option (Grid 12) := box19567_11_gram0_run0Rows.map Grid.ofRows
private theorem box19567_11_gram0_run0_eq : (box19567_11_start.bind (run row19567Orientation.signs 17 0x21532130321091a4a17474a1a174215374a121303210a1742153ba71635121303210)) = box19567_11_gram0_run0 := by decide +kernel

private theorem box19567_11_gram0_run : box19567_11_start.bind (run row19567Orientation.signs 17 0x21532130321091a4a17474a1a174215374a121303210a1742153ba71635121303210) = box19567_11_gram0_run0 :=
  box19567_11_gram0_run0_eq

private def box19567_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_11_gram0_run0 0 0 3 9 (116858542213402) false).map Grid.toRows)
private def box19567_11_gram0_left : Option (Grid 12) := box19567_11_gram0_leftRows.map Grid.ofRows
private theorem box19567_11_gram0_left_eq : splitChild? row19567Orientation.signs box19567_11_gram0_run0 0 0 3 9 (116858542213402) false = box19567_11_gram0_left := by decide +kernel

private def box19567_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_11_gram0_run0 0 0 3 9 (116858542213402) true).map Grid.toRows)
private def box19567_11_gram0_right : Option (Grid 12) := box19567_11_gram0_rightRows.map Grid.ofRows
private theorem box19567_11_gram0_right_eq : splitChild? row19567Orientation.signs box19567_11_gram0_run0 0 0 3 9 (116858542213402) true = box19567_11_gram0_right := by decide +kernel

private def box19567_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_11_gram0_left.bind (run row19567Orientation.signs 17 0x321021532130321021532130321021532130321021532130321043a9215321303210))).map Grid.toRows)
private def box19567_11_gram1_run0 : Option (Grid 12) := box19567_11_gram1_run0Rows.map Grid.ofRows
private theorem box19567_11_gram1_run0_eq : (box19567_11_gram0_left.bind (run row19567Orientation.signs 17 0x321021532130321021532130321021532130321021532130321043a9215321303210)) = box19567_11_gram1_run0 := by decide +kernel

private theorem box19567_11_gram1_run : box19567_11_gram0_left.bind (run row19567Orientation.signs 17 0x321021532130321021532130321021532130321021532130321043a9215321303210) = box19567_11_gram1_run0 :=
  box19567_11_gram1_run0_eq

private def box19567_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_11_gram1_run0 0 0 3 4 (99743017522633) false).map Grid.toRows)
private def box19567_11_gram1_left : Option (Grid 12) := box19567_11_gram1_leftRows.map Grid.ofRows
private theorem box19567_11_gram1_left_eq : splitChild? row19567Orientation.signs box19567_11_gram1_run0 0 0 3 4 (99743017522633) false = box19567_11_gram1_left := by decide +kernel

private def box19567_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_11_gram1_run0 0 0 3 4 (99743017522633) true).map Grid.toRows)
private def box19567_11_gram1_right : Option (Grid 12) := box19567_11_gram1_rightRows.map Grid.ofRows
private theorem box19567_11_gram1_right_eq : splitChild? row19567Orientation.signs box19567_11_gram1_run0 0 0 3 4 (99743017522633) true = box19567_11_gram1_right := by decide +kernel

private def box19567_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_11_gram1_left.bind (run row19567Orientation.signs 12 0x924332102153213032102153502121303210215353616394))).map Grid.toRows)
private def box19567_11_gram2_run0 : Option (Grid 12) := box19567_11_gram2_run0Rows.map Grid.ofRows
private theorem box19567_11_gram2_run0_eq : (box19567_11_gram1_left.bind (run row19567Orientation.signs 12 0x924332102153213032102153502121303210215353616394)) = box19567_11_gram2_run0 := by decide +kernel

private theorem box19567_11_gram2_run : box19567_11_gram1_left.bind (run row19567Orientation.signs 12 0x924332102153213032102153502121303210215353616394) = box19567_11_gram2_run0 :=
  box19567_11_gram2_run0_eq

private def box19567_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_11_gram2_run0 0 0 3 9 (71177256309250) false).map Grid.toRows)
private def box19567_11_gram2_left : Option (Grid 12) := box19567_11_gram2_leftRows.map Grid.ofRows
private theorem box19567_11_gram2_left_eq : splitChild? row19567Orientation.signs box19567_11_gram2_run0 0 0 3 9 (71177256309250) false = box19567_11_gram2_left := by decide +kernel

private def box19567_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_11_gram2_run0 0 0 3 9 (71177256309250) true).map Grid.toRows)
private def box19567_11_gram2_right : Option (Grid 12) := box19567_11_gram2_rightRows.map Grid.ofRows
private theorem box19567_11_gram2_right_eq : splitChild? row19567Orientation.signs box19567_11_gram2_run0 0 0 3 9 (71177256309250) true = box19567_11_gram2_right := by decide +kernel

private def box19567_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_11_gram2_left.bind (run row19567Orientation.signs 6 0x659395639562953265329531))).map Grid.toRows)
private def box19567_11_gram3_run0 : Option (Grid 12) := box19567_11_gram3_run0Rows.map Grid.ofRows
private theorem box19567_11_gram3_run0_eq : (box19567_11_gram2_left.bind (run row19567Orientation.signs 6 0x659395639562953265329531)) = box19567_11_gram3_run0 := by decide +kernel

private theorem box19567_11_gram3_run : box19567_11_gram2_left.bind (run row19567Orientation.signs 6 0x659395639562953265329531) = box19567_11_gram3_run0 :=
  box19567_11_gram3_run0_eq

def box19567_11_gram3 : Tree 12 := .close 6 0x659395639562953265329531
private theorem box19567_11_gram3_checked : box19567_11_gram3.checkToFrom row19567Orientation.signs (fun _ => false) box19567_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box19567_11_gram3_run (by decide +kernel)

private def box19567_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_11_gram2_right.bind (run row19567Orientation.signs 3 0x549695626532))).map Grid.toRows)
private def box19567_11_gram4_run0 : Option (Grid 12) := box19567_11_gram4_run0Rows.map Grid.ofRows
private theorem box19567_11_gram4_run0_eq : (box19567_11_gram2_right.bind (run row19567Orientation.signs 3 0x549695626532)) = box19567_11_gram4_run0 := by decide +kernel

private theorem box19567_11_gram4_run : box19567_11_gram2_right.bind (run row19567Orientation.signs 3 0x549695626532) = box19567_11_gram4_run0 :=
  box19567_11_gram4_run0_eq

private def box19567_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_11_gram4_run0 0 0 3 4 (64683553222697) false).map Grid.toRows)
private def box19567_11_gram4_left : Option (Grid 12) := box19567_11_gram4_leftRows.map Grid.ofRows
private theorem box19567_11_gram4_left_eq : splitChild? row19567Orientation.signs box19567_11_gram4_run0 0 0 3 4 (64683553222697) false = box19567_11_gram4_left := by decide +kernel

private def box19567_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_11_gram4_run0 0 0 3 4 (64683553222697) true).map Grid.toRows)
private def box19567_11_gram4_right : Option (Grid 12) := box19567_11_gram4_rightRows.map Grid.ofRows
private theorem box19567_11_gram4_right_eq : splitChild? row19567Orientation.signs box19567_11_gram4_run0 0 0 3 4 (64683553222697) true = box19567_11_gram4_right := by decide +kernel

private def box19567_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_11_gram4_left.bind (run row19567Orientation.signs 7 0x6153536253613240639440515431))).map Grid.toRows)
private def box19567_11_gram5_run0 : Option (Grid 12) := box19567_11_gram5_run0Rows.map Grid.ofRows
private theorem box19567_11_gram5_run0_eq : (box19567_11_gram4_left.bind (run row19567Orientation.signs 7 0x6153536253613240639440515431)) = box19567_11_gram5_run0 := by decide +kernel

private theorem box19567_11_gram5_run : box19567_11_gram4_left.bind (run row19567Orientation.signs 7 0x6153536253613240639440515431) = box19567_11_gram5_run0 :=
  box19567_11_gram5_run0_eq

def box19567_11_gram5 : Tree 12 := .close 7 0x6153536253613240639440515431
private theorem box19567_11_gram5_checked : box19567_11_gram5.checkToFrom row19567Orientation.signs (fun _ => false) box19567_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box19567_11_gram5_run (by decide +kernel)

private def box19567_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_11_gram4_right.bind (run row19567Orientation.signs 5 0x61535362324063944031))).map Grid.toRows)
private def box19567_11_gram6_run0 : Option (Grid 12) := box19567_11_gram6_run0Rows.map Grid.ofRows
private theorem box19567_11_gram6_run0_eq : (box19567_11_gram4_right.bind (run row19567Orientation.signs 5 0x61535362324063944031)) = box19567_11_gram6_run0 := by decide +kernel

private theorem box19567_11_gram6_run : box19567_11_gram4_right.bind (run row19567Orientation.signs 5 0x61535362324063944031) = box19567_11_gram6_run0 :=
  box19567_11_gram6_run0_eq

def box19567_11_gram6 : Tree 12 := .close 5 0x61535362324063944031
private theorem box19567_11_gram6_checked : box19567_11_gram6.checkToFrom row19567Orientation.signs (fun _ => false) box19567_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box19567_11_gram6_run (by decide +kernel)

def box19567_11_gram4 : Tree 12 := .split 3 0x549695626532 3 4 (64683553222697) box19567_11_gram5 box19567_11_gram6
private theorem box19567_11_gram4_checked : box19567_11_gram4.checkToFrom row19567Orientation.signs (fun _ => false) box19567_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box19567_11_gram4_run box19567_11_gram4_left_eq box19567_11_gram4_right_eq box19567_11_gram5_checked box19567_11_gram6_checked

def box19567_11_gram2 : Tree 12 := .split 12 0x924332102153213032102153502121303210215353616394 3 9 (71177256309250) box19567_11_gram3 box19567_11_gram4
private theorem box19567_11_gram2_checked : box19567_11_gram2.checkToFrom row19567Orientation.signs (fun _ => false) box19567_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box19567_11_gram2_run box19567_11_gram2_left_eq box19567_11_gram2_right_eq box19567_11_gram3_checked box19567_11_gram4_checked

private def box19567_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_11_gram1_right.bind (run row19567Orientation.signs 17 0x605260426532603232414231403143215021213032a9a296a3946394a29492439341))).map Grid.toRows)
private def box19567_11_gram7_run0 : Option (Grid 12) := box19567_11_gram7_run0Rows.map Grid.ofRows
private theorem box19567_11_gram7_run0_eq : (box19567_11_gram1_right.bind (run row19567Orientation.signs 17 0x605260426532603232414231403143215021213032a9a296a3946394a29492439341)) = box19567_11_gram7_run0 := by decide +kernel

private theorem box19567_11_gram7_run : box19567_11_gram1_right.bind (run row19567Orientation.signs 17 0x605260426532603232414231403143215021213032a9a296a3946394a29492439341) = box19567_11_gram7_run0 :=
  box19567_11_gram7_run0_eq

def box19567_11_gram7 : Tree 12 := .close 17 0x605260426532603232414231403143215021213032a9a296a3946394a29492439341
private theorem box19567_11_gram7_checked : box19567_11_gram7.checkToFrom row19567Orientation.signs (fun _ => false) box19567_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box19567_11_gram7_run (by decide +kernel)

def box19567_11_gram1 : Tree 12 := .split 17 0x321021532130321021532130321021532130321021532130321043a9215321303210 3 4 (99743017522633) box19567_11_gram2 box19567_11_gram7
private theorem box19567_11_gram1_checked : box19567_11_gram1.checkToFrom row19567Orientation.signs (fun _ => false) box19567_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box19567_11_gram1_run box19567_11_gram1_left_eq box19567_11_gram1_right_eq box19567_11_gram2_checked box19567_11_gram7_checked

private def box19567_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_11_gram0_right.bind (run row19567Orientation.signs 14 0x21303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box19567_11_gram8_run0 : Option (Grid 12) := box19567_11_gram8_run0Rows.map Grid.ofRows
private theorem box19567_11_gram8_run0_eq : (box19567_11_gram0_right.bind (run row19567Orientation.signs 14 0x21303210215321303210215321303210215321303210215321303210)) = box19567_11_gram8_run0 := by decide +kernel

private theorem box19567_11_gram8_run : box19567_11_gram0_right.bind (run row19567Orientation.signs 14 0x21303210215321303210215321303210215321303210215321303210) = box19567_11_gram8_run0 :=
  box19567_11_gram8_run0_eq

private def box19567_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_11_gram8_run0 0 0 3 4 (117116582792476) false).map Grid.toRows)
private def box19567_11_gram8_left : Option (Grid 12) := box19567_11_gram8_leftRows.map Grid.ofRows
private theorem box19567_11_gram8_left_eq : splitChild? row19567Orientation.signs box19567_11_gram8_run0 0 0 3 4 (117116582792476) false = box19567_11_gram8_left := by decide +kernel

private def box19567_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_11_gram8_run0 0 0 3 4 (117116582792476) true).map Grid.toRows)
private def box19567_11_gram8_right : Option (Grid 12) := box19567_11_gram8_rightRows.map Grid.ofRows
private theorem box19567_11_gram8_right_eq : splitChild? row19567Orientation.signs box19567_11_gram8_run0 0 0 3 4 (117116582792476) true = box19567_11_gram8_right := by decide +kernel

private theorem box19567_11_gram9_run : box19567_11_gram8_left.bind (run row19567Orientation.signs 0 0x0) = box19567_11_gram8_left :=
  run_from_zero row19567Orientation.signs 0 box19567_11_gram8_left

private def box19567_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_11_gram8_left 0 0 3 9 (162539828117554) false).map Grid.toRows)
private def box19567_11_gram9_left : Option (Grid 12) := box19567_11_gram9_leftRows.map Grid.ofRows
private theorem box19567_11_gram9_left_eq : splitChild? row19567Orientation.signs box19567_11_gram8_left 0 0 3 9 (162539828117554) false = box19567_11_gram9_left := by decide +kernel

private def box19567_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_11_gram8_left 0 0 3 9 (162539828117554) true).map Grid.toRows)
private def box19567_11_gram9_right : Option (Grid 12) := box19567_11_gram9_rightRows.map Grid.ofRows
private theorem box19567_11_gram9_right_eq : splitChild? row19567Orientation.signs box19567_11_gram8_left 0 0 3 9 (162539828117554) true = box19567_11_gram9_right := by decide +kernel

private def box19567_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_11_gram9_left.bind (run row19567Orientation.signs 1 0x9031))).map Grid.toRows)
private def box19567_11_gram10_run0 : Option (Grid 12) := box19567_11_gram10_run0Rows.map Grid.ofRows
private theorem box19567_11_gram10_run0_eq : (box19567_11_gram9_left.bind (run row19567Orientation.signs 1 0x9031)) = box19567_11_gram10_run0 := by decide +kernel

private theorem box19567_11_gram10_run : box19567_11_gram9_left.bind (run row19567Orientation.signs 1 0x9031) = box19567_11_gram10_run0 :=
  box19567_11_gram10_run0_eq

private def box19567_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_11_gram10_run0 0 0 3 4 (73370335857619) false).map Grid.toRows)
private def box19567_11_gram10_left : Option (Grid 12) := box19567_11_gram10_leftRows.map Grid.ofRows
private theorem box19567_11_gram10_left_eq : splitChild? row19567Orientation.signs box19567_11_gram10_run0 0 0 3 4 (73370335857619) false = box19567_11_gram10_left := by decide +kernel

private def box19567_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_11_gram10_run0 0 0 3 4 (73370335857619) true).map Grid.toRows)
private def box19567_11_gram10_right : Option (Grid 12) := box19567_11_gram10_rightRows.map Grid.ofRows
private theorem box19567_11_gram10_right_eq : splitChild? row19567Orientation.signs box19567_11_gram10_run0 0 0 3 4 (73370335857619) true = box19567_11_gram10_right := by decide +kernel

private def box19567_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_11_gram10_left.bind (run row19567Orientation.signs 9 0x76a474a1a041a294a1949243914381435431))).map Grid.toRows)
private def box19567_11_gram11_run0 : Option (Grid 12) := box19567_11_gram11_run0Rows.map Grid.ofRows
private theorem box19567_11_gram11_run0_eq : (box19567_11_gram10_left.bind (run row19567Orientation.signs 9 0x76a474a1a041a294a1949243914381435431)) = box19567_11_gram11_run0 := by decide +kernel

private theorem box19567_11_gram11_run : box19567_11_gram10_left.bind (run row19567Orientation.signs 9 0x76a474a1a041a294a1949243914381435431) = box19567_11_gram11_run0 :=
  box19567_11_gram11_run0_eq

private def box19567_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_11_gram11_run0 0 0 3 9 (139699185165478) false).map Grid.toRows)
private def box19567_11_gram11_left : Option (Grid 12) := box19567_11_gram11_leftRows.map Grid.ofRows
private theorem box19567_11_gram11_left_eq : splitChild? row19567Orientation.signs box19567_11_gram11_run0 0 0 3 9 (139699185165478) false = box19567_11_gram11_left := by decide +kernel

private def box19567_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_11_gram11_run0 0 0 3 9 (139699185165478) true).map Grid.toRows)
private def box19567_11_gram11_right : Option (Grid 12) := box19567_11_gram11_rightRows.map Grid.ofRows
private theorem box19567_11_gram11_right_eq : splitChild? row19567Orientation.signs box19567_11_gram11_run0 0 0 3 9 (139699185165478) true = box19567_11_gram11_right := by decide +kernel

private def box19567_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_11_gram11_left.bind (run row19567Orientation.signs 32 0xa07370a9a397a094976497839043a04287614051a39897a65496a8739562653276a1a39876a47483a87392435021a890321087b321538043a0425361b3a7a296a8948694a3946394a194a09484938193924391439043))).map Grid.toRows)
private def box19567_11_gram12_run0 : Option (Grid 12) := box19567_11_gram12_run0Rows.map Grid.ofRows
private theorem box19567_11_gram12_run0_eq : (box19567_11_gram11_left.bind (run row19567Orientation.signs 32 0xa07370a9a397a094976497839043a04287614051a39897a65496a8739562653276a1a39876a47483a87392435021a890321087b321538043a0425361b3a7a296a8948694a3946394a194a09484938193924391439043)) = box19567_11_gram12_run0 := by decide +kernel

private def box19567_11_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_11_gram12_run0.bind (run row19567Orientation.signs 11 0xa07370a9a397a094976497839043a04287614051a398))).map Grid.toRows)
private def box19567_11_gram12_run32 : Option (Grid 12) := box19567_11_gram12_run32Rows.map Grid.ofRows
private theorem box19567_11_gram12_run32_eq : (box19567_11_gram12_run0.bind (run row19567Orientation.signs 11 0xa07370a9a397a094976497839043a04287614051a398)) = box19567_11_gram12_run32 := by decide +kernel

private theorem box19567_11_gram12_run : box19567_11_gram11_left.bind (run row19567Orientation.signs 43 0xa07370a9a397a094976497839043a04287614051a39897a65496a8739562653276a1a39876a47483a87392435021a890321087b321538043a0425361b3a7a296a8948694a3946394a194a09484938193924391439043) = box19567_11_gram12_run32 :=
  run_from_eq row19567Orientation.signs 32 11 0xa07370a9a397a094976497839043a04287614051a39897a65496a8739562653276a1a39876a47483a87392435021a890321087b321538043a0425361b3a7a296a8948694a3946394a194a09484938193924391439043 box19567_11_gram12_run0_eq (box19567_11_gram12_run32_eq)

def box19567_11_gram12 : Tree 12 := .close 43 0xa07370a9a397a094976497839043a04287614051a39897a65496a8739562653276a1a39876a47483a87392435021a890321087b321538043a0425361b3a7a296a8948694a3946394a194a09484938193924391439043
private theorem box19567_11_gram12_checked : box19567_11_gram12.checkToFrom row19567Orientation.signs (fun _ => false) box19567_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box19567_11_gram12_run (by decide +kernel)

private def box19567_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_11_gram11_right.bind (run row19567Orientation.signs 14 0xa197978397a187619764976376a174a186946394a194849381939143))).map Grid.toRows)
private def box19567_11_gram13_run0 : Option (Grid 12) := box19567_11_gram13_run0Rows.map Grid.ofRows
private theorem box19567_11_gram13_run0_eq : (box19567_11_gram11_right.bind (run row19567Orientation.signs 14 0xa197978397a187619764976376a174a186946394a194849381939143)) = box19567_11_gram13_run0 := by decide +kernel

private theorem box19567_11_gram13_run : box19567_11_gram11_right.bind (run row19567Orientation.signs 14 0xa197978397a187619764976376a174a186946394a194849381939143) = box19567_11_gram13_run0 :=
  box19567_11_gram13_run0_eq

def box19567_11_gram13 : Tree 12 := .close 14 0xa197978397a187619764976376a174a186946394a194849381939143
private theorem box19567_11_gram13_checked : box19567_11_gram13.checkToFrom row19567Orientation.signs (fun _ => false) box19567_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box19567_11_gram13_run (by decide +kernel)

def box19567_11_gram11 : Tree 12 := .split 9 0x76a474a1a041a294a1949243914381435431 3 9 (139699185165478) box19567_11_gram12 box19567_11_gram13
private theorem box19567_11_gram11_checked : box19567_11_gram11.checkToFrom row19567Orientation.signs (fun _ => false) box19567_11_gram10_left = true :=
  Tree.checkToFrom_split_eq box19567_11_gram11_run box19567_11_gram11_left_eq box19567_11_gram11_right_eq box19567_11_gram12_checked box19567_11_gram13_checked

private def box19567_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_11_gram10_right.bind (run row19567Orientation.signs 6 0x21303240a2949243a0414031))).map Grid.toRows)
private def box19567_11_gram14_run0 : Option (Grid 12) := box19567_11_gram14_run0Rows.map Grid.ofRows
private theorem box19567_11_gram14_run0_eq : (box19567_11_gram10_right.bind (run row19567Orientation.signs 6 0x21303240a2949243a0414031)) = box19567_11_gram14_run0 := by decide +kernel

private theorem box19567_11_gram14_run : box19567_11_gram10_right.bind (run row19567Orientation.signs 6 0x21303240a2949243a0414031) = box19567_11_gram14_run0 :=
  box19567_11_gram14_run0_eq

private def box19567_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_11_gram14_run0 0 0 3 9 (139699185165478) false).map Grid.toRows)
private def box19567_11_gram14_left : Option (Grid 12) := box19567_11_gram14_leftRows.map Grid.ofRows
private theorem box19567_11_gram14_left_eq : splitChild? row19567Orientation.signs box19567_11_gram14_run0 0 0 3 9 (139699185165478) false = box19567_11_gram14_left := by decide +kernel

private def box19567_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_11_gram14_run0 0 0 3 9 (139699185165478) true).map Grid.toRows)
private def box19567_11_gram14_right : Option (Grid 12) := box19567_11_gram14_rightRows.map Grid.ofRows
private theorem box19567_11_gram14_right_eq : splitChild? row19567Orientation.signs box19567_11_gram14_run0 0 0 3 9 (139699185165478) true = box19567_11_gram14_right := by decide +kernel

private def box19567_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_11_gram14_left.bind (run row19567Orientation.signs 20 0x6094906260949062609490626052653254325021215395625361a2966394a0946094849392439043))).map Grid.toRows)
private def box19567_11_gram15_run0 : Option (Grid 12) := box19567_11_gram15_run0Rows.map Grid.ofRows
private theorem box19567_11_gram15_run0_eq : (box19567_11_gram14_left.bind (run row19567Orientation.signs 20 0x6094906260949062609490626052653254325021215395625361a2966394a0946094849392439043)) = box19567_11_gram15_run0 := by decide +kernel

private theorem box19567_11_gram15_run : box19567_11_gram14_left.bind (run row19567Orientation.signs 20 0x6094906260949062609490626052653254325021215395625361a2966394a0946094849392439043) = box19567_11_gram15_run0 :=
  box19567_11_gram15_run0_eq

private def box19567_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_11_gram15_run0 0 0 3 4 (95243459325047) false).map Grid.toRows)
private def box19567_11_gram15_left : Option (Grid 12) := box19567_11_gram15_leftRows.map Grid.ofRows
private theorem box19567_11_gram15_left_eq : splitChild? row19567Orientation.signs box19567_11_gram15_run0 0 0 3 4 (95243459325047) false = box19567_11_gram15_left := by decide +kernel

private def box19567_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_11_gram15_run0 0 0 3 4 (95243459325047) true).map Grid.toRows)
private def box19567_11_gram15_right : Option (Grid 12) := box19567_11_gram15_rightRows.map Grid.ofRows
private theorem box19567_11_gram15_right_eq : splitChild? row19567Orientation.signs box19567_11_gram15_run0 0 0 3 4 (95243459325047) true = box19567_11_gram15_right := by decide +kernel

private def box19567_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_11_gram15_left.bind (run row19567Orientation.signs 7 0x5362536132406394619491434031))).map Grid.toRows)
private def box19567_11_gram16_run0 : Option (Grid 12) := box19567_11_gram16_run0Rows.map Grid.ofRows
private theorem box19567_11_gram16_run0_eq : (box19567_11_gram15_left.bind (run row19567Orientation.signs 7 0x5362536132406394619491434031)) = box19567_11_gram16_run0 := by decide +kernel

private theorem box19567_11_gram16_run : box19567_11_gram15_left.bind (run row19567Orientation.signs 7 0x5362536132406394619491434031) = box19567_11_gram16_run0 :=
  box19567_11_gram16_run0_eq

def box19567_11_gram16 : Tree 12 := .close 7 0x5362536132406394619491434031
private theorem box19567_11_gram16_checked : box19567_11_gram16.checkToFrom row19567Orientation.signs (fun _ => false) box19567_11_gram15_left = true :=
  Tree.checkToFrom_close_eq box19567_11_gram16_run (by decide +kernel)

private def box19567_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_11_gram15_right.bind (run row19567Orientation.signs 32 0x90a770a39783a073906260528761502192a08690213070a9a29676a461a48694a394a194a0946094849381939783748397538753215395438543924391439043804353629062a142a0425431423140313240))).map Grid.toRows)
private def box19567_11_gram17_run0 : Option (Grid 12) := box19567_11_gram17_run0Rows.map Grid.ofRows
private theorem box19567_11_gram17_run0_eq : (box19567_11_gram15_right.bind (run row19567Orientation.signs 32 0x90a770a39783a073906260528761502192a08690213070a9a29676a461a48694a394a194a0946094849381939783748397538753215395438543924391439043804353629062a142a0425431423140313240)) = box19567_11_gram17_run0 := by decide +kernel

private def box19567_11_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_11_gram17_run0.bind (run row19567Orientation.signs 9 0x90a770a39783a073906260528761502192a0))).map Grid.toRows)
private def box19567_11_gram17_run32 : Option (Grid 12) := box19567_11_gram17_run32Rows.map Grid.ofRows
private theorem box19567_11_gram17_run32_eq : (box19567_11_gram17_run0.bind (run row19567Orientation.signs 9 0x90a770a39783a073906260528761502192a0)) = box19567_11_gram17_run32 := by decide +kernel

private theorem box19567_11_gram17_run : box19567_11_gram15_right.bind (run row19567Orientation.signs 41 0x90a770a39783a073906260528761502192a08690213070a9a29676a461a48694a394a194a0946094849381939783748397538753215395438543924391439043804353629062a142a0425431423140313240) = box19567_11_gram17_run32 :=
  run_from_eq row19567Orientation.signs 32 9 0x90a770a39783a073906260528761502192a08690213070a9a29676a461a48694a394a194a0946094849381939783748397538753215395438543924391439043804353629062a142a0425431423140313240 box19567_11_gram17_run0_eq (box19567_11_gram17_run32_eq)

def box19567_11_gram17 : Tree 12 := .close 41 0x90a770a39783a073906260528761502192a08690213070a9a29676a461a48694a394a194a0946094849381939783748397538753215395438543924391439043804353629062a142a0425431423140313240
private theorem box19567_11_gram17_checked : box19567_11_gram17.checkToFrom row19567Orientation.signs (fun _ => false) box19567_11_gram15_right = true :=
  Tree.checkToFrom_close_eq box19567_11_gram17_run (by decide +kernel)

def box19567_11_gram15 : Tree 12 := .split 20 0x6094906260949062609490626052653254325021215395625361a2966394a0946094849392439043 3 4 (95243459325047) box19567_11_gram16 box19567_11_gram17
private theorem box19567_11_gram15_checked : box19567_11_gram15.checkToFrom row19567Orientation.signs (fun _ => false) box19567_11_gram14_left = true :=
  Tree.checkToFrom_split_eq box19567_11_gram15_run box19567_11_gram15_left_eq box19567_11_gram15_right_eq box19567_11_gram16_checked box19567_11_gram17_checked

private def box19567_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_11_gram14_right.bind (run row19567Orientation.signs 2 0xa8948493))).map Grid.toRows)
private def box19567_11_gram18_run0 : Option (Grid 12) := box19567_11_gram18_run0Rows.map Grid.ofRows
private theorem box19567_11_gram18_run0_eq : (box19567_11_gram14_right.bind (run row19567Orientation.signs 2 0xa8948493)) = box19567_11_gram18_run0 := by decide +kernel

private theorem box19567_11_gram18_run : box19567_11_gram14_right.bind (run row19567Orientation.signs 2 0xa8948493) = box19567_11_gram18_run0 :=
  box19567_11_gram18_run0_eq

private def box19567_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_11_gram18_run0 0 0 3 4 (95243459325047) false).map Grid.toRows)
private def box19567_11_gram18_left : Option (Grid 12) := box19567_11_gram18_leftRows.map Grid.ofRows
private theorem box19567_11_gram18_left_eq : splitChild? row19567Orientation.signs box19567_11_gram18_run0 0 0 3 4 (95243459325047) false = box19567_11_gram18_left := by decide +kernel

private def box19567_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_11_gram18_run0 0 0 3 4 (95243459325047) true).map Grid.toRows)
private def box19567_11_gram18_right : Option (Grid 12) := box19567_11_gram18_rightRows.map Grid.ofRows
private theorem box19567_11_gram18_right_eq : splitChild? row19567Orientation.signs box19567_11_gram18_run0 0 0 3 4 (95243459325047) true = box19567_11_gram18_right := by decide +kernel

private def box19567_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_11_gram18_left.bind (run row19567Orientation.signs 16 0xa098a87387538543536254325361a8903240a3946394a0948493904380434031))).map Grid.toRows)
private def box19567_11_gram19_run0 : Option (Grid 12) := box19567_11_gram19_run0Rows.map Grid.ofRows
private theorem box19567_11_gram19_run0_eq : (box19567_11_gram18_left.bind (run row19567Orientation.signs 16 0xa098a87387538543536254325361a8903240a3946394a0948493904380434031)) = box19567_11_gram19_run0 := by decide +kernel

private theorem box19567_11_gram19_run : box19567_11_gram18_left.bind (run row19567Orientation.signs 16 0xa098a87387538543536254325361a8903240a3946394a0948493904380434031) = box19567_11_gram19_run0 :=
  box19567_11_gram19_run0_eq

def box19567_11_gram19 : Tree 12 := .close 16 0xa098a87387538543536254325361a8903240a3946394a0948493904380434031
private theorem box19567_11_gram19_checked : box19567_11_gram19.checkToFrom row19567Orientation.signs (fun _ => false) box19567_11_gram18_left = true :=
  Tree.checkToFrom_close_eq box19567_11_gram19_run (by decide +kernel)

private def box19567_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_11_gram18_right.bind (run row19567Orientation.signs 21 0xa09790a4a084976476a370a397837483a873708197318731a890a3946394a09484938193914390434031))).map Grid.toRows)
private def box19567_11_gram20_run0 : Option (Grid 12) := box19567_11_gram20_run0Rows.map Grid.ofRows
private theorem box19567_11_gram20_run0_eq : (box19567_11_gram18_right.bind (run row19567Orientation.signs 21 0xa09790a4a084976476a370a397837483a873708197318731a890a3946394a09484938193914390434031)) = box19567_11_gram20_run0 := by decide +kernel

private theorem box19567_11_gram20_run : box19567_11_gram18_right.bind (run row19567Orientation.signs 21 0xa09790a4a084976476a370a397837483a873708197318731a890a3946394a09484938193914390434031) = box19567_11_gram20_run0 :=
  box19567_11_gram20_run0_eq

def box19567_11_gram20 : Tree 12 := .close 21 0xa09790a4a084976476a370a397837483a873708197318731a890a3946394a09484938193914390434031
private theorem box19567_11_gram20_checked : box19567_11_gram20.checkToFrom row19567Orientation.signs (fun _ => false) box19567_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box19567_11_gram20_run (by decide +kernel)

def box19567_11_gram18 : Tree 12 := .split 2 0xa8948493 3 4 (95243459325047) box19567_11_gram19 box19567_11_gram20
private theorem box19567_11_gram18_checked : box19567_11_gram18.checkToFrom row19567Orientation.signs (fun _ => false) box19567_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box19567_11_gram18_run box19567_11_gram18_left_eq box19567_11_gram18_right_eq box19567_11_gram19_checked box19567_11_gram20_checked

def box19567_11_gram14 : Tree 12 := .split 6 0x21303240a2949243a0414031 3 9 (139699185165478) box19567_11_gram15 box19567_11_gram18
private theorem box19567_11_gram14_checked : box19567_11_gram14.checkToFrom row19567Orientation.signs (fun _ => false) box19567_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box19567_11_gram14_run box19567_11_gram14_left_eq box19567_11_gram14_right_eq box19567_11_gram15_checked box19567_11_gram18_checked

def box19567_11_gram10 : Tree 12 := .split 1 0x9031 3 4 (73370335857619) box19567_11_gram11 box19567_11_gram14
private theorem box19567_11_gram10_checked : box19567_11_gram10.checkToFrom row19567Orientation.signs (fun _ => false) box19567_11_gram9_left = true :=
  Tree.checkToFrom_split_eq box19567_11_gram10_run box19567_11_gram10_left_eq box19567_11_gram10_right_eq box19567_11_gram11_checked box19567_11_gram14_checked

private def box19567_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_11_gram9_right.bind (run row19567Orientation.signs 2 0x81939143))).map Grid.toRows)
private def box19567_11_gram21_run0 : Option (Grid 12) := box19567_11_gram21_run0Rows.map Grid.ofRows
private theorem box19567_11_gram21_run0_eq : (box19567_11_gram9_right.bind (run row19567Orientation.signs 2 0x81939143)) = box19567_11_gram21_run0 := by decide +kernel

private theorem box19567_11_gram21_run : box19567_11_gram9_right.bind (run row19567Orientation.signs 2 0x81939143) = box19567_11_gram21_run0 :=
  box19567_11_gram21_run0_eq

private def box19567_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_11_gram21_run0 0 0 3 4 (73370335857619) false).map Grid.toRows)
private def box19567_11_gram21_left : Option (Grid 12) := box19567_11_gram21_leftRows.map Grid.ofRows
private theorem box19567_11_gram21_left_eq : splitChild? row19567Orientation.signs box19567_11_gram21_run0 0 0 3 4 (73370335857619) false = box19567_11_gram21_left := by decide +kernel

private def box19567_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_11_gram21_run0 0 0 3 4 (73370335857619) true).map Grid.toRows)
private def box19567_11_gram21_right : Option (Grid 12) := box19567_11_gram21_rightRows.map Grid.ofRows
private theorem box19567_11_gram21_right_eq : splitChild? row19567Orientation.signs box19567_11_gram21_run0 0 0 3 4 (73370335857619) true = box19567_11_gram21_right := by decide +kernel

private def box19567_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_11_gram21_left.bind (run row19567Orientation.signs 20 0x41a991a7a197978397a187618694976476a1849076a4978374a19031a19461949143814390438431))).map Grid.toRows)
private def box19567_11_gram22_run0 : Option (Grid 12) := box19567_11_gram22_run0Rows.map Grid.ofRows
private theorem box19567_11_gram22_run0_eq : (box19567_11_gram21_left.bind (run row19567Orientation.signs 20 0x41a991a7a197978397a187618694976476a1849076a4978374a19031a19461949143814390438431)) = box19567_11_gram22_run0 := by decide +kernel

private theorem box19567_11_gram22_run : box19567_11_gram21_left.bind (run row19567Orientation.signs 20 0x41a991a7a197978397a187618694976476a1849076a4978374a19031a19461949143814390438431) = box19567_11_gram22_run0 :=
  box19567_11_gram22_run0_eq

def box19567_11_gram22 : Tree 12 := .close 20 0x41a991a7a197978397a187618694976476a1849076a4978374a19031a19461949143814390438431
private theorem box19567_11_gram22_checked : box19567_11_gram22.checkToFrom row19567Orientation.signs (fun _ => false) box19567_11_gram21_left = true :=
  Tree.checkToFrom_close_eq box19567_11_gram22_run (by decide +kernel)

private def box19567_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_11_gram21_right.bind (run row19567Orientation.signs 2 0xa0414031))).map Grid.toRows)
private def box19567_11_gram23_run0 : Option (Grid 12) := box19567_11_gram23_run0Rows.map Grid.ofRows
private theorem box19567_11_gram23_run0_eq : (box19567_11_gram21_right.bind (run row19567Orientation.signs 2 0xa0414031)) = box19567_11_gram23_run0 := by decide +kernel

private theorem box19567_11_gram23_run : box19567_11_gram21_right.bind (run row19567Orientation.signs 2 0xa0414031) = box19567_11_gram23_run0 :=
  box19567_11_gram23_run0_eq

private def box19567_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_11_gram23_run0 0 0 3 9 (185380471069630) false).map Grid.toRows)
private def box19567_11_gram23_left : Option (Grid 12) := box19567_11_gram23_leftRows.map Grid.ofRows
private theorem box19567_11_gram23_left_eq : splitChild? row19567Orientation.signs box19567_11_gram23_run0 0 0 3 9 (185380471069630) false = box19567_11_gram23_left := by decide +kernel

private def box19567_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_11_gram23_run0 0 0 3 9 (185380471069630) true).map Grid.toRows)
private def box19567_11_gram23_right : Option (Grid 12) := box19567_11_gram23_rightRows.map Grid.ofRows
private theorem box19567_11_gram23_right_eq : splitChild? row19567Orientation.signs box19567_11_gram23_run0 0 0 3 9 (185380471069630) true = box19567_11_gram23_right := by decide +kernel

private def box19567_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_11_gram23_left.bind (run row19567Orientation.signs 3 0xa89484939031))).map Grid.toRows)
private def box19567_11_gram24_run0 : Option (Grid 12) := box19567_11_gram24_run0Rows.map Grid.ofRows
private theorem box19567_11_gram24_run0_eq : (box19567_11_gram23_left.bind (run row19567Orientation.signs 3 0xa89484939031)) = box19567_11_gram24_run0 := by decide +kernel

private theorem box19567_11_gram24_run : box19567_11_gram23_left.bind (run row19567Orientation.signs 3 0xa89484939031) = box19567_11_gram24_run0 :=
  box19567_11_gram24_run0_eq

private def box19567_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_11_gram24_run0 0 0 3 4 (95243459325047) false).map Grid.toRows)
private def box19567_11_gram24_left : Option (Grid 12) := box19567_11_gram24_leftRows.map Grid.ofRows
private theorem box19567_11_gram24_left_eq : splitChild? row19567Orientation.signs box19567_11_gram24_run0 0 0 3 4 (95243459325047) false = box19567_11_gram24_left := by decide +kernel

private def box19567_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_11_gram24_run0 0 0 3 4 (95243459325047) true).map Grid.toRows)
private def box19567_11_gram24_right : Option (Grid 12) := box19567_11_gram24_rightRows.map Grid.ofRows
private theorem box19567_11_gram24_right_eq : splitChild? row19567Orientation.signs box19567_11_gram24_run0 0 0 3 4 (95243459325047) true = box19567_11_gram24_right := by decide +kernel

private def box19567_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_11_gram24_left.bind (run row19567Orientation.signs 15 0xa87387a0a89090a8a398a098a8738731a890a394a0948143904380434031))).map Grid.toRows)
private def box19567_11_gram25_run0 : Option (Grid 12) := box19567_11_gram25_run0Rows.map Grid.ofRows
private theorem box19567_11_gram25_run0_eq : (box19567_11_gram24_left.bind (run row19567Orientation.signs 15 0xa87387a0a89090a8a398a098a8738731a890a394a0948143904380434031)) = box19567_11_gram25_run0 := by decide +kernel

private theorem box19567_11_gram25_run : box19567_11_gram24_left.bind (run row19567Orientation.signs 15 0xa87387a0a89090a8a398a098a8738731a890a394a0948143904380434031) = box19567_11_gram25_run0 :=
  box19567_11_gram25_run0_eq

def box19567_11_gram25 : Tree 12 := .close 15 0xa87387a0a89090a8a398a098a8738731a890a394a0948143904380434031
private theorem box19567_11_gram25_checked : box19567_11_gram25.checkToFrom row19567Orientation.signs (fun _ => false) box19567_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box19567_11_gram25_run (by decide +kernel)

private def box19567_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_11_gram24_right.bind (run row19567Orientation.signs 9 0x90a8a8738731a890a394a094814390434031))).map Grid.toRows)
private def box19567_11_gram26_run0 : Option (Grid 12) := box19567_11_gram26_run0Rows.map Grid.ofRows
private theorem box19567_11_gram26_run0_eq : (box19567_11_gram24_right.bind (run row19567Orientation.signs 9 0x90a8a8738731a890a394a094814390434031)) = box19567_11_gram26_run0 := by decide +kernel

private theorem box19567_11_gram26_run : box19567_11_gram24_right.bind (run row19567Orientation.signs 9 0x90a8a8738731a890a394a094814390434031) = box19567_11_gram26_run0 :=
  box19567_11_gram26_run0_eq

def box19567_11_gram26 : Tree 12 := .close 9 0x90a8a8738731a890a394a094814390434031
private theorem box19567_11_gram26_checked : box19567_11_gram26.checkToFrom row19567Orientation.signs (fun _ => false) box19567_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box19567_11_gram26_run (by decide +kernel)

def box19567_11_gram24 : Tree 12 := .split 3 0xa89484939031 3 4 (95243459325047) box19567_11_gram25 box19567_11_gram26
private theorem box19567_11_gram24_checked : box19567_11_gram24.checkToFrom row19567Orientation.signs (fun _ => false) box19567_11_gram23_left = true :=
  Tree.checkToFrom_split_eq box19567_11_gram24_run box19567_11_gram24_left_eq box19567_11_gram24_right_eq box19567_11_gram25_checked box19567_11_gram26_checked

private def box19567_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_11_gram23_right.bind (run row19567Orientation.signs 7 0x76a474a1a894a194849391439031))).map Grid.toRows)
private def box19567_11_gram27_run0 : Option (Grid 12) := box19567_11_gram27_run0Rows.map Grid.ofRows
private theorem box19567_11_gram27_run0_eq : (box19567_11_gram23_right.bind (run row19567Orientation.signs 7 0x76a474a1a894a194849391439031)) = box19567_11_gram27_run0 := by decide +kernel

private theorem box19567_11_gram27_run : box19567_11_gram23_right.bind (run row19567Orientation.signs 7 0x76a474a1a894a194849391439031) = box19567_11_gram27_run0 :=
  box19567_11_gram27_run0_eq

private def box19567_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_11_gram27_run0 0 0 3 4 (95243459325047) false).map Grid.toRows)
private def box19567_11_gram27_left : Option (Grid 12) := box19567_11_gram27_leftRows.map Grid.ofRows
private theorem box19567_11_gram27_left_eq : splitChild? row19567Orientation.signs box19567_11_gram27_run0 0 0 3 4 (95243459325047) false = box19567_11_gram27_left := by decide +kernel

private def box19567_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_11_gram27_run0 0 0 3 4 (95243459325047) true).map Grid.toRows)
private def box19567_11_gram27_right : Option (Grid 12) := box19567_11_gram27_rightRows.map Grid.ofRows
private theorem box19567_11_gram27_right_eq : splitChild? row19567Orientation.signs box19567_11_gram27_run0 0 0 3 4 (95243459325047) true = box19567_11_gram27_right := by decide +kernel

private def box19567_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_11_gram27_left.bind (run row19567Orientation.signs 16 0xa19771a497837483876397a1876186949764978376a184906394a19491439043))).map Grid.toRows)
private def box19567_11_gram28_run0 : Option (Grid 12) := box19567_11_gram28_run0Rows.map Grid.ofRows
private theorem box19567_11_gram28_run0_eq : (box19567_11_gram27_left.bind (run row19567Orientation.signs 16 0xa19771a497837483876397a1876186949764978376a184906394a19491439043)) = box19567_11_gram28_run0 := by decide +kernel

private theorem box19567_11_gram28_run : box19567_11_gram27_left.bind (run row19567Orientation.signs 16 0xa19771a497837483876397a1876186949764978376a184906394a19491439043) = box19567_11_gram28_run0 :=
  box19567_11_gram28_run0_eq

def box19567_11_gram28 : Tree 12 := .close 16 0xa19771a497837483876397a1876186949764978376a184906394a19491439043
private theorem box19567_11_gram28_checked : box19567_11_gram28.checkToFrom row19567Orientation.signs (fun _ => false) box19567_11_gram27_left = true :=
  Tree.checkToFrom_close_eq box19567_11_gram28_run (by decide +kernel)

private def box19567_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_11_gram27_right.bind (run row19567Orientation.signs 28 0xa19791a4a1849783a873814397a18761849090a891a7976497837483a87376a18731a8908694a394a1946194a09491438143904380434031))).map Grid.toRows)
private def box19567_11_gram29_run0 : Option (Grid 12) := box19567_11_gram29_run0Rows.map Grid.ofRows
private theorem box19567_11_gram29_run0_eq : (box19567_11_gram27_right.bind (run row19567Orientation.signs 28 0xa19791a4a1849783a873814397a18761849090a891a7976497837483a87376a18731a8908694a394a1946194a09491438143904380434031)) = box19567_11_gram29_run0 := by decide +kernel

private theorem box19567_11_gram29_run : box19567_11_gram27_right.bind (run row19567Orientation.signs 28 0xa19791a4a1849783a873814397a18761849090a891a7976497837483a87376a18731a8908694a394a1946194a09491438143904380434031) = box19567_11_gram29_run0 :=
  box19567_11_gram29_run0_eq

def box19567_11_gram29 : Tree 12 := .close 28 0xa19791a4a1849783a873814397a18761849090a891a7976497837483a87376a18731a8908694a394a1946194a09491438143904380434031
private theorem box19567_11_gram29_checked : box19567_11_gram29.checkToFrom row19567Orientation.signs (fun _ => false) box19567_11_gram27_right = true :=
  Tree.checkToFrom_close_eq box19567_11_gram29_run (by decide +kernel)

def box19567_11_gram27 : Tree 12 := .split 7 0x76a474a1a894a194849391439031 3 4 (95243459325047) box19567_11_gram28 box19567_11_gram29
private theorem box19567_11_gram27_checked : box19567_11_gram27.checkToFrom row19567Orientation.signs (fun _ => false) box19567_11_gram23_right = true :=
  Tree.checkToFrom_split_eq box19567_11_gram27_run box19567_11_gram27_left_eq box19567_11_gram27_right_eq box19567_11_gram28_checked box19567_11_gram29_checked

def box19567_11_gram23 : Tree 12 := .split 2 0xa0414031 3 9 (185380471069630) box19567_11_gram24 box19567_11_gram27
private theorem box19567_11_gram23_checked : box19567_11_gram23.checkToFrom row19567Orientation.signs (fun _ => false) box19567_11_gram21_right = true :=
  Tree.checkToFrom_split_eq box19567_11_gram23_run box19567_11_gram23_left_eq box19567_11_gram23_right_eq box19567_11_gram24_checked box19567_11_gram27_checked

def box19567_11_gram21 : Tree 12 := .split 2 0x81939143 3 4 (73370335857619) box19567_11_gram22 box19567_11_gram23
private theorem box19567_11_gram21_checked : box19567_11_gram21.checkToFrom row19567Orientation.signs (fun _ => false) box19567_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box19567_11_gram21_run box19567_11_gram21_left_eq box19567_11_gram21_right_eq box19567_11_gram22_checked box19567_11_gram23_checked

def box19567_11_gram9 : Tree 12 := .split 0 0x0 3 9 (162539828117554) box19567_11_gram10 box19567_11_gram21
private theorem box19567_11_gram9_checked : box19567_11_gram9.checkToFrom row19567Orientation.signs (fun _ => false) box19567_11_gram8_left = true :=
  Tree.checkToFrom_split_eq box19567_11_gram9_run box19567_11_gram9_left_eq box19567_11_gram9_right_eq box19567_11_gram10_checked box19567_11_gram21_checked

private theorem box19567_11_gram30_run : box19567_11_gram8_right.bind (run row19567Orientation.signs 0 0x0) = box19567_11_gram8_right :=
  run_from_zero row19567Orientation.signs 0 box19567_11_gram8_right

private def box19567_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_11_gram8_right 0 0 3 9 (162539828117554) false).map Grid.toRows)
private def box19567_11_gram30_left : Option (Grid 12) := box19567_11_gram30_leftRows.map Grid.ofRows
private theorem box19567_11_gram30_left_eq : splitChild? row19567Orientation.signs box19567_11_gram8_right 0 0 3 9 (162539828117554) false = box19567_11_gram30_left := by decide +kernel

private def box19567_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_11_gram8_right 0 0 3 9 (162539828117554) true).map Grid.toRows)
private def box19567_11_gram30_right : Option (Grid 12) := box19567_11_gram30_rightRows.map Grid.ofRows
private theorem box19567_11_gram30_right_eq : splitChild? row19567Orientation.signs box19567_11_gram8_right 0 0 3 9 (162539828117554) true = box19567_11_gram30_right := by decide +kernel

private def box19567_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_11_gram30_left.bind (run row19567Orientation.signs 10 0xa2649031a296a29492439143a0434231403143a9))).map Grid.toRows)
private def box19567_11_gram31_run0 : Option (Grid 12) := box19567_11_gram31_run0Rows.map Grid.ofRows
private theorem box19567_11_gram31_run0_eq : (box19567_11_gram30_left.bind (run row19567Orientation.signs 10 0xa2649031a296a29492439143a0434231403143a9)) = box19567_11_gram31_run0 := by decide +kernel

private theorem box19567_11_gram31_run : box19567_11_gram30_left.bind (run row19567Orientation.signs 10 0xa2649031a296a29492439143a0434231403143a9) = box19567_11_gram31_run0 :=
  box19567_11_gram31_run0_eq

private def box19567_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_11_gram31_run0 0 0 3 4 (148286259980337) false).map Grid.toRows)
private def box19567_11_gram31_left : Option (Grid 12) := box19567_11_gram31_leftRows.map Grid.ofRows
private theorem box19567_11_gram31_left_eq : splitChild? row19567Orientation.signs box19567_11_gram31_run0 0 0 3 4 (148286259980337) false = box19567_11_gram31_left := by decide +kernel

private def box19567_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_11_gram31_run0 0 0 3 4 (148286259980337) true).map Grid.toRows)
private def box19567_11_gram31_right : Option (Grid 12) := box19567_11_gram31_rightRows.map Grid.ofRows
private theorem box19567_11_gram31_right_eq : splitChild? row19567Orientation.signs box19567_11_gram31_run0 0 0 3 4 (148286259980337) true = box19567_11_gram31_right := by decide +kernel

private def box19567_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_11_gram31_left.bind (run row19567Orientation.signs 32 0xa098a873904390626052a342a0426042653287614231403143215021a89032402130321076a4639461942143904374a286914231403143213240743072302130321070a991a461a4a194a264926497837253914381432143a14287314231403143213240213081432143a841423184903240213090a48694a194a094609484938193914390437043a04240313240))).map Grid.toRows)
private def box19567_11_gram32_run0 : Option (Grid 12) := box19567_11_gram32_run0Rows.map Grid.ofRows
private theorem box19567_11_gram32_run0_eq : (box19567_11_gram31_left.bind (run row19567Orientation.signs 32 0xa098a873904390626052a342a0426042653287614231403143215021a89032402130321076a4639461942143904374a286914231403143213240743072302130321070a991a461a4a194a264926497837253914381432143a14287314231403143213240213081432143a841423184903240213090a48694a194a094609484938193914390437043a04240313240)) = box19567_11_gram32_run0 := by decide +kernel

private def box19567_11_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_11_gram32_run0.bind (run row19567Orientation.signs 32 0xa098a873904390626052a342a0426042653287614231403143215021a89032402130321076a4639461942143904374a286914231403143213240743072302130321070a991a461a4a194a2649264))).map Grid.toRows)
private def box19567_11_gram32_run32 : Option (Grid 12) := box19567_11_gram32_run32Rows.map Grid.ofRows
private theorem box19567_11_gram32_run32_eq : (box19567_11_gram32_run0.bind (run row19567Orientation.signs 32 0xa098a873904390626052a342a0426042653287614231403143215021a89032402130321076a4639461942143904374a286914231403143213240743072302130321070a991a461a4a194a2649264)) = box19567_11_gram32_run32 := by decide +kernel

private def box19567_11_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_11_gram32_run32.bind (run row19567Orientation.signs 7 0xa098a873904390626052a342a042))).map Grid.toRows)
private def box19567_11_gram32_run64 : Option (Grid 12) := box19567_11_gram32_run64Rows.map Grid.ofRows
private theorem box19567_11_gram32_run64_eq : (box19567_11_gram32_run32.bind (run row19567Orientation.signs 7 0xa098a873904390626052a342a042)) = box19567_11_gram32_run64 := by decide +kernel

private theorem box19567_11_gram32_run : box19567_11_gram31_left.bind (run row19567Orientation.signs 71 0xa098a873904390626052a342a0426042653287614231403143215021a89032402130321076a4639461942143904374a286914231403143213240743072302130321070a991a461a4a194a264926497837253914381432143a14287314231403143213240213081432143a841423184903240213090a48694a194a094609484938193914390437043a04240313240) = box19567_11_gram32_run64 :=
  run_from_eq row19567Orientation.signs 32 39 0xa098a873904390626052a342a0426042653287614231403143215021a89032402130321076a4639461942143904374a286914231403143213240743072302130321070a991a461a4a194a264926497837253914381432143a14287314231403143213240213081432143a841423184903240213090a48694a194a094609484938193914390437043a04240313240 box19567_11_gram32_run0_eq (run_from_eq row19567Orientation.signs 32 7 0xa098a873904390626052a342a0426042653287614231403143215021a89032402130321076a4639461942143904374a286914231403143213240743072302130321070a991a461a4a194a2649264 box19567_11_gram32_run32_eq (box19567_11_gram32_run64_eq))

def box19567_11_gram32 : Tree 12 := .close 71 0xa098a873904390626052a342a0426042653287614231403143215021a89032402130321076a4639461942143904374a286914231403143213240743072302130321070a991a461a4a194a264926497837253914381432143a14287314231403143213240213081432143a841423184903240213090a48694a194a094609484938193914390437043a04240313240
private theorem box19567_11_gram32_checked : box19567_11_gram32.checkToFrom row19567Orientation.signs (fun _ => false) box19567_11_gram31_left = true :=
  Tree.checkToFrom_close_eq box19567_11_gram32_run (by decide +kernel)

private def box19567_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_11_gram31_right.bind (run row19567Orientation.signs 6 0x43212130321021a4a1949143))).map Grid.toRows)
private def box19567_11_gram33_run0 : Option (Grid 12) := box19567_11_gram33_run0Rows.map Grid.ofRows
private theorem box19567_11_gram33_run0_eq : (box19567_11_gram31_right.bind (run row19567Orientation.signs 6 0x43212130321021a4a1949143)) = box19567_11_gram33_run0 := by decide +kernel

private theorem box19567_11_gram33_run : box19567_11_gram31_right.bind (run row19567Orientation.signs 6 0x43212130321021a4a1949143) = box19567_11_gram33_run0 :=
  box19567_11_gram33_run0_eq

def box19567_11_gram33 : Tree 12 := .close 6 0x43212130321021a4a1949143
private theorem box19567_11_gram33_checked : box19567_11_gram33.checkToFrom row19567Orientation.signs (fun _ => false) box19567_11_gram31_right = true :=
  Tree.checkToFrom_close_eq box19567_11_gram33_run (by decide +kernel)

def box19567_11_gram31 : Tree 12 := .split 10 0xa2649031a296a29492439143a0434231403143a9 3 4 (148286259980337) box19567_11_gram32 box19567_11_gram33
private theorem box19567_11_gram31_checked : box19567_11_gram31.checkToFrom row19567Orientation.signs (fun _ => false) box19567_11_gram30_left = true :=
  Tree.checkToFrom_split_eq box19567_11_gram31_run box19567_11_gram31_left_eq box19567_11_gram31_right_eq box19567_11_gram32_checked box19567_11_gram33_checked

private def box19567_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_11_gram30_right.bind (run row19567Orientation.signs 1 0x43a9))).map Grid.toRows)
private def box19567_11_gram34_run0 : Option (Grid 12) := box19567_11_gram34_run0Rows.map Grid.ofRows
private theorem box19567_11_gram34_run0_eq : (box19567_11_gram30_right.bind (run row19567Orientation.signs 1 0x43a9)) = box19567_11_gram34_run0 := by decide +kernel

private theorem box19567_11_gram34_run : box19567_11_gram30_right.bind (run row19567Orientation.signs 1 0x43a9) = box19567_11_gram34_run0 :=
  box19567_11_gram34_run0_eq

private def box19567_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_11_gram34_run0 0 0 3 4 (156178551497813) false).map Grid.toRows)
private def box19567_11_gram34_left : Option (Grid 12) := box19567_11_gram34_leftRows.map Grid.ofRows
private theorem box19567_11_gram34_left_eq : splitChild? row19567Orientation.signs box19567_11_gram34_run0 0 0 3 4 (156178551497813) false = box19567_11_gram34_left := by decide +kernel

private def box19567_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_11_gram34_run0 0 0 3 4 (156178551497813) true).map Grid.toRows)
private def box19567_11_gram34_right : Option (Grid 12) := box19567_11_gram34_rightRows.map Grid.ofRows
private theorem box19567_11_gram34_right_eq : splitChild? row19567Orientation.signs box19567_11_gram34_run0 0 0 3 4 (156178551497813) true = box19567_11_gram34_right := by decide +kernel

private def box19567_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_11_gram34_left.bind (run row19567Orientation.signs 32 0x83a993a8a3989365a8739562a3426532873142314321a8903240213063205310a296926481435062a042604242314031432150218490324021303210a296214390626042603242314031432121303240a8946394609492648493924390434231903140314321213091a4a17432407430a29492439143a04342314031))).map Grid.toRows)
private def box19567_11_gram35_run0 : Option (Grid 12) := box19567_11_gram35_run0Rows.map Grid.ofRows
private theorem box19567_11_gram35_run0_eq : (box19567_11_gram34_left.bind (run row19567Orientation.signs 32 0x83a993a8a3989365a8739562a3426532873142314321a8903240213063205310a296926481435062a042604242314031432150218490324021303210a296214390626042603242314031432121303240a8946394609492648493924390434231903140314321213091a4a17432407430a29492439143a04342314031)) = box19567_11_gram35_run0 := by decide +kernel

private def box19567_11_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_11_gram35_run0.bind (run row19567Orientation.signs 30 0x83a993a8a3989365a8739562a3426532873142314321a8903240213063205310a296926481435062a042604242314031432150218490324021303210))).map Grid.toRows)
private def box19567_11_gram35_run32 : Option (Grid 12) := box19567_11_gram35_run32Rows.map Grid.ofRows
private theorem box19567_11_gram35_run32_eq : (box19567_11_gram35_run0.bind (run row19567Orientation.signs 30 0x83a993a8a3989365a8739562a3426532873142314321a8903240213063205310a296926481435062a042604242314031432150218490324021303210)) = box19567_11_gram35_run32 := by decide +kernel

private theorem box19567_11_gram35_run : box19567_11_gram34_left.bind (run row19567Orientation.signs 62 0x83a993a8a3989365a8739562a3426532873142314321a8903240213063205310a296926481435062a042604242314031432150218490324021303210a296214390626042603242314031432121303240a8946394609492648493924390434231903140314321213091a4a17432407430a29492439143a04342314031) = box19567_11_gram35_run32 :=
  run_from_eq row19567Orientation.signs 32 30 0x83a993a8a3989365a8739562a3426532873142314321a8903240213063205310a296926481435062a042604242314031432150218490324021303210a296214390626042603242314031432121303240a8946394609492648493924390434231903140314321213091a4a17432407430a29492439143a04342314031 box19567_11_gram35_run0_eq (box19567_11_gram35_run32_eq)

def box19567_11_gram35 : Tree 12 := .close 62 0x83a993a8a3989365a8739562a3426532873142314321a8903240213063205310a296926481435062a042604242314031432150218490324021303210a296214390626042603242314031432121303240a8946394609492648493924390434231903140314321213091a4a17432407430a29492439143a04342314031
private theorem box19567_11_gram35_checked : box19567_11_gram35.checkToFrom row19567Orientation.signs (fun _ => false) box19567_11_gram34_left = true :=
  Tree.checkToFrom_close_eq box19567_11_gram35_run (by decide +kernel)

private def box19567_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_11_gram34_right.bind (run row19567Orientation.signs 18 0x60426032403232414231603143212130321021a443a2a132a264a26363a9a39463944231))).map Grid.toRows)
private def box19567_11_gram36_run0 : Option (Grid 12) := box19567_11_gram36_run0Rows.map Grid.ofRows
private theorem box19567_11_gram36_run0_eq : (box19567_11_gram34_right.bind (run row19567Orientation.signs 18 0x60426032403232414231603143212130321021a443a2a132a264a26363a9a39463944231)) = box19567_11_gram36_run0 := by decide +kernel

private theorem box19567_11_gram36_run : box19567_11_gram34_right.bind (run row19567Orientation.signs 18 0x60426032403232414231603143212130321021a443a2a132a264a26363a9a39463944231) = box19567_11_gram36_run0 :=
  box19567_11_gram36_run0_eq

def box19567_11_gram36 : Tree 12 := .close 18 0x60426032403232414231603143212130321021a443a2a132a264a26363a9a39463944231
private theorem box19567_11_gram36_checked : box19567_11_gram36.checkToFrom row19567Orientation.signs (fun _ => false) box19567_11_gram34_right = true :=
  Tree.checkToFrom_close_eq box19567_11_gram36_run (by decide +kernel)

def box19567_11_gram34 : Tree 12 := .split 1 0x43a9 3 4 (156178551497813) box19567_11_gram35 box19567_11_gram36
private theorem box19567_11_gram34_checked : box19567_11_gram34.checkToFrom row19567Orientation.signs (fun _ => false) box19567_11_gram30_right = true :=
  Tree.checkToFrom_split_eq box19567_11_gram34_run box19567_11_gram34_left_eq box19567_11_gram34_right_eq box19567_11_gram35_checked box19567_11_gram36_checked

def box19567_11_gram30 : Tree 12 := .split 0 0x0 3 9 (162539828117554) box19567_11_gram31 box19567_11_gram34
private theorem box19567_11_gram30_checked : box19567_11_gram30.checkToFrom row19567Orientation.signs (fun _ => false) box19567_11_gram8_right = true :=
  Tree.checkToFrom_split_eq box19567_11_gram30_run box19567_11_gram30_left_eq box19567_11_gram30_right_eq box19567_11_gram31_checked box19567_11_gram34_checked

def box19567_11_gram8 : Tree 12 := .split 14 0x21303210215321303210215321303210215321303210215321303210 3 4 (117116582792476) box19567_11_gram9 box19567_11_gram30
private theorem box19567_11_gram8_checked : box19567_11_gram8.checkToFrom row19567Orientation.signs (fun _ => false) box19567_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box19567_11_gram8_run box19567_11_gram8_left_eq box19567_11_gram8_right_eq box19567_11_gram9_checked box19567_11_gram30_checked

def box19567_11_gram0 : Tree 12 := .split 17 0x21532130321091a4a17474a1a174215374a121303210a1742153ba71635121303210 3 9 (116858542213402) box19567_11_gram1 box19567_11_gram8
private theorem box19567_11_gram0_checked : box19567_11_gram0.checkToFrom row19567Orientation.signs (fun _ => false) box19567_11_start = true :=
  Tree.checkToFrom_split_eq box19567_11_gram0_run box19567_11_gram0_left_eq box19567_11_gram0_right_eq box19567_11_gram1_checked box19567_11_gram8_checked

def box19567_11 : CoherenceTree 12 := .box box19567_11_gram0

theorem box19567_11_checked : box19567_11.withAngles row19567Pattern row19567Orientation.signs row19567Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19567Pattern) (s := row19567Orientation.signs) (cuts := row19567Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box19567_11_gram0)
    box19567_11_start_eq box19567_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
