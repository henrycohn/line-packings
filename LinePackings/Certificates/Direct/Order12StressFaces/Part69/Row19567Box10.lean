module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19567 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19567_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19567Pattern row19567Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box19567_10_start : Option (Grid 12) := box19567_10_startRows.map Grid.ofRows
private theorem box19567_10_start_eq : (some (angleStart row19567Pattern row19567Cuts (207482242207841, 207851678114774))) = box19567_10_start := by decide +kernel

private def box19567_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_10_start.bind (run row19567Orientation.signs 8 0x21532130321091a4a1742153ba716351))).map Grid.toRows)
private def box19567_10_gram0_run0 : Option (Grid 12) := box19567_10_gram0_run0Rows.map Grid.ofRows
private theorem box19567_10_gram0_run0_eq : (box19567_10_start.bind (run row19567Orientation.signs 8 0x21532130321091a4a1742153ba716351)) = box19567_10_gram0_run0 := by decide +kernel

private theorem box19567_10_gram0_run : box19567_10_start.bind (run row19567Orientation.signs 8 0x21532130321091a4a1742153ba716351) = box19567_10_gram0_run0 :=
  box19567_10_gram0_run0_eq

private def box19567_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_10_gram0_run0 0 0 3 9 (116128698489512) false).map Grid.toRows)
private def box19567_10_gram0_left : Option (Grid 12) := box19567_10_gram0_leftRows.map Grid.ofRows
private theorem box19567_10_gram0_left_eq : splitChild? row19567Orientation.signs box19567_10_gram0_run0 0 0 3 9 (116128698489512) false = box19567_10_gram0_left := by decide +kernel

private def box19567_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_10_gram0_run0 0 0 3 9 (116128698489512) true).map Grid.toRows)
private def box19567_10_gram0_right : Option (Grid 12) := box19567_10_gram0_rightRows.map Grid.ofRows
private theorem box19567_10_gram0_right_eq : splitChild? row19567Orientation.signs box19567_10_gram0_run0 0 0 3 9 (116128698489512) true = box19567_10_gram0_right := by decide +kernel

private def box19567_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_10_gram0_left.bind (run row19567Orientation.signs 11 0x321021532130321021532130321043a9215321303210))).map Grid.toRows)
private def box19567_10_gram1_run0 : Option (Grid 12) := box19567_10_gram1_run0Rows.map Grid.ofRows
private theorem box19567_10_gram1_run0_eq : (box19567_10_gram0_left.bind (run row19567Orientation.signs 11 0x321021532130321021532130321043a9215321303210)) = box19567_10_gram1_run0 := by decide +kernel

private theorem box19567_10_gram1_run : box19567_10_gram0_left.bind (run row19567Orientation.signs 11 0x321021532130321021532130321043a9215321303210) = box19567_10_gram1_run0 :=
  box19567_10_gram1_run0_eq

private def box19567_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_10_gram1_run0 0 0 3 4 (99473008160643) false).map Grid.toRows)
private def box19567_10_gram1_left : Option (Grid 12) := box19567_10_gram1_leftRows.map Grid.ofRows
private theorem box19567_10_gram1_left_eq : splitChild? row19567Orientation.signs box19567_10_gram1_run0 0 0 3 4 (99473008160643) false = box19567_10_gram1_left := by decide +kernel

private def box19567_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_10_gram1_run0 0 0 3 4 (99473008160643) true).map Grid.toRows)
private def box19567_10_gram1_right : Option (Grid 12) := box19567_10_gram1_rightRows.map Grid.ofRows
private theorem box19567_10_gram1_right_eq : splitChild? row19567Orientation.signs box19567_10_gram1_run0 0 0 3 4 (99473008160643) true = box19567_10_gram1_right := by decide +kernel

private def box19567_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_10_gram1_left.bind (run row19567Orientation.signs 3 0x502163949243))).map Grid.toRows)
private def box19567_10_gram2_run0 : Option (Grid 12) := box19567_10_gram2_run0Rows.map Grid.ofRows
private theorem box19567_10_gram2_run0_eq : (box19567_10_gram1_left.bind (run row19567Orientation.signs 3 0x502163949243)) = box19567_10_gram2_run0 := by decide +kernel

private theorem box19567_10_gram2_run : box19567_10_gram1_left.bind (run row19567Orientation.signs 3 0x502163949243) = box19567_10_gram2_run0 :=
  box19567_10_gram2_run0_eq

private def box19567_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_10_gram2_run0 0 0 3 9 (70267208676881) false).map Grid.toRows)
private def box19567_10_gram2_left : Option (Grid 12) := box19567_10_gram2_leftRows.map Grid.ofRows
private theorem box19567_10_gram2_left_eq : splitChild? row19567Orientation.signs box19567_10_gram2_run0 0 0 3 9 (70267208676881) false = box19567_10_gram2_left := by decide +kernel

private def box19567_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_10_gram2_run0 0 0 3 9 (70267208676881) true).map Grid.toRows)
private def box19567_10_gram2_right : Option (Grid 12) := box19567_10_gram2_rightRows.map Grid.ofRows
private theorem box19567_10_gram2_right_eq : splitChild? row19567Orientation.signs box19567_10_gram2_run0 0 0 3 9 (70267208676881) true = box19567_10_gram2_right := by decide +kernel

private def box19567_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_10_gram2_left.bind (run row19567Orientation.signs 8 0x92656593926392439562953265329531))).map Grid.toRows)
private def box19567_10_gram3_run0 : Option (Grid 12) := box19567_10_gram3_run0Rows.map Grid.ofRows
private theorem box19567_10_gram3_run0_eq : (box19567_10_gram2_left.bind (run row19567Orientation.signs 8 0x92656593926392439562953265329531)) = box19567_10_gram3_run0 := by decide +kernel

private theorem box19567_10_gram3_run : box19567_10_gram2_left.bind (run row19567Orientation.signs 8 0x92656593926392439562953265329531) = box19567_10_gram3_run0 :=
  box19567_10_gram3_run0_eq

def box19567_10_gram3 : Tree 12 := .close 8 0x92656593926392439562953265329531
private theorem box19567_10_gram3_checked : box19567_10_gram3.checkToFrom row19567Orientation.signs (fun _ => false) box19567_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box19567_10_gram3_run (by decide +kernel)

private def box19567_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_10_gram2_right.bind (run row19567Orientation.signs 6 0x549695626532924332102153))).map Grid.toRows)
private def box19567_10_gram4_run0 : Option (Grid 12) := box19567_10_gram4_run0Rows.map Grid.ofRows
private theorem box19567_10_gram4_run0_eq : (box19567_10_gram2_right.bind (run row19567Orientation.signs 6 0x549695626532924332102153)) = box19567_10_gram4_run0 := by decide +kernel

private theorem box19567_10_gram4_run : box19567_10_gram2_right.bind (run row19567Orientation.signs 6 0x549695626532924332102153) = box19567_10_gram4_run0 :=
  box19567_10_gram4_run0_eq

private def box19567_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_10_gram4_run0 0 0 3 4 (64035594280492) false).map Grid.toRows)
private def box19567_10_gram4_left : Option (Grid 12) := box19567_10_gram4_leftRows.map Grid.ofRows
private theorem box19567_10_gram4_left_eq : splitChild? row19567Orientation.signs box19567_10_gram4_run0 0 0 3 4 (64035594280492) false = box19567_10_gram4_left := by decide +kernel

private def box19567_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_10_gram4_run0 0 0 3 4 (64035594280492) true).map Grid.toRows)
private def box19567_10_gram4_right : Option (Grid 12) := box19567_10_gram4_rightRows.map Grid.ofRows
private theorem box19567_10_gram4_right_eq : splitChild? row19567Orientation.signs box19567_10_gram4_run0 0 0 3 4 (64035594280492) true = box19567_10_gram4_right := by decide +kernel

private def box19567_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_10_gram4_left.bind (run row19567Orientation.signs 8 0x61535362653253613240639440515431))).map Grid.toRows)
private def box19567_10_gram5_run0 : Option (Grid 12) := box19567_10_gram5_run0Rows.map Grid.ofRows
private theorem box19567_10_gram5_run0_eq : (box19567_10_gram4_left.bind (run row19567Orientation.signs 8 0x61535362653253613240639440515431)) = box19567_10_gram5_run0 := by decide +kernel

private theorem box19567_10_gram5_run : box19567_10_gram4_left.bind (run row19567Orientation.signs 8 0x61535362653253613240639440515431) = box19567_10_gram5_run0 :=
  box19567_10_gram5_run0_eq

def box19567_10_gram5 : Tree 12 := .close 8 0x61535362653253613240639440515431
private theorem box19567_10_gram5_checked : box19567_10_gram5.checkToFrom row19567Orientation.signs (fun _ => false) box19567_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box19567_10_gram5_run (by decide +kernel)

private def box19567_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_10_gram4_right.bind (run row19567Orientation.signs 5 0x61535362324063944031))).map Grid.toRows)
private def box19567_10_gram6_run0 : Option (Grid 12) := box19567_10_gram6_run0Rows.map Grid.ofRows
private theorem box19567_10_gram6_run0_eq : (box19567_10_gram4_right.bind (run row19567Orientation.signs 5 0x61535362324063944031)) = box19567_10_gram6_run0 := by decide +kernel

private theorem box19567_10_gram6_run : box19567_10_gram4_right.bind (run row19567Orientation.signs 5 0x61535362324063944031) = box19567_10_gram6_run0 :=
  box19567_10_gram6_run0_eq

def box19567_10_gram6 : Tree 12 := .close 5 0x61535362324063944031
private theorem box19567_10_gram6_checked : box19567_10_gram6.checkToFrom row19567Orientation.signs (fun _ => false) box19567_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box19567_10_gram6_run (by decide +kernel)

def box19567_10_gram4 : Tree 12 := .split 6 0x549695626532924332102153 3 4 (64035594280492) box19567_10_gram5 box19567_10_gram6
private theorem box19567_10_gram4_checked : box19567_10_gram4.checkToFrom row19567Orientation.signs (fun _ => false) box19567_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box19567_10_gram4_run box19567_10_gram4_left_eq box19567_10_gram4_right_eq box19567_10_gram5_checked box19567_10_gram6_checked

def box19567_10_gram2 : Tree 12 := .split 3 0x502163949243 3 9 (70267208676881) box19567_10_gram3 box19567_10_gram4
private theorem box19567_10_gram2_checked : box19567_10_gram2.checkToFrom row19567Orientation.signs (fun _ => false) box19567_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box19567_10_gram2_run box19567_10_gram2_left_eq box19567_10_gram2_right_eq box19567_10_gram3_checked box19567_10_gram4_checked

private def box19567_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_10_gram1_right.bind (run row19567Orientation.signs 8 0x4321213032a9a296a394a29492439341))).map Grid.toRows)
private def box19567_10_gram7_run0 : Option (Grid 12) := box19567_10_gram7_run0Rows.map Grid.ofRows
private theorem box19567_10_gram7_run0_eq : (box19567_10_gram1_right.bind (run row19567Orientation.signs 8 0x4321213032a9a296a394a29492439341)) = box19567_10_gram7_run0 := by decide +kernel

private theorem box19567_10_gram7_run : box19567_10_gram1_right.bind (run row19567Orientation.signs 8 0x4321213032a9a296a394a29492439341) = box19567_10_gram7_run0 :=
  box19567_10_gram7_run0_eq

def box19567_10_gram7 : Tree 12 := .close 8 0x4321213032a9a296a394a29492439341
private theorem box19567_10_gram7_checked : box19567_10_gram7.checkToFrom row19567Orientation.signs (fun _ => false) box19567_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box19567_10_gram7_run (by decide +kernel)

def box19567_10_gram1 : Tree 12 := .split 11 0x321021532130321021532130321043a9215321303210 3 4 (99473008160643) box19567_10_gram2 box19567_10_gram7
private theorem box19567_10_gram1_checked : box19567_10_gram1.checkToFrom row19567Orientation.signs (fun _ => false) box19567_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box19567_10_gram1_run box19567_10_gram1_left_eq box19567_10_gram1_right_eq box19567_10_gram2_checked box19567_10_gram7_checked

private def box19567_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_10_gram0_right.bind (run row19567Orientation.signs 19 0x5021823021303210215321303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box19567_10_gram8_run0 : Option (Grid 12) := box19567_10_gram8_run0Rows.map Grid.ofRows
private theorem box19567_10_gram8_run0_eq : (box19567_10_gram0_right.bind (run row19567Orientation.signs 19 0x5021823021303210215321303210215321303210215321303210215321303210215321303210)) = box19567_10_gram8_run0 := by decide +kernel

private theorem box19567_10_gram8_run : box19567_10_gram0_right.bind (run row19567Orientation.signs 19 0x5021823021303210215321303210215321303210215321303210215321303210215321303210) = box19567_10_gram8_run0 :=
  box19567_10_gram8_run0_eq

private def box19567_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_10_gram8_run0 0 0 3 4 (117061413710058) false).map Grid.toRows)
private def box19567_10_gram8_left : Option (Grid 12) := box19567_10_gram8_leftRows.map Grid.ofRows
private theorem box19567_10_gram8_left_eq : splitChild? row19567Orientation.signs box19567_10_gram8_run0 0 0 3 4 (117061413710058) false = box19567_10_gram8_left := by decide +kernel

private def box19567_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_10_gram8_run0 0 0 3 4 (117061413710058) true).map Grid.toRows)
private def box19567_10_gram8_right : Option (Grid 12) := box19567_10_gram8_rightRows.map Grid.ofRows
private theorem box19567_10_gram8_right_eq : splitChild? row19567Orientation.signs box19567_10_gram8_run0 0 0 3 4 (117061413710058) true = box19567_10_gram8_right := by decide +kernel

private theorem box19567_10_gram9_run : box19567_10_gram8_left.bind (run row19567Orientation.signs 0 0x0) = box19567_10_gram8_left :=
  run_from_zero row19567Orientation.signs 0 box19567_10_gram8_left

private def box19567_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_10_gram8_left 0 0 3 9 (161990188302143) false).map Grid.toRows)
private def box19567_10_gram9_left : Option (Grid 12) := box19567_10_gram9_leftRows.map Grid.ofRows
private theorem box19567_10_gram9_left_eq : splitChild? row19567Orientation.signs box19567_10_gram8_left 0 0 3 9 (161990188302143) false = box19567_10_gram9_left := by decide +kernel

private def box19567_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_10_gram8_left 0 0 3 9 (161990188302143) true).map Grid.toRows)
private def box19567_10_gram9_right : Option (Grid 12) := box19567_10_gram9_rightRows.map Grid.ofRows
private theorem box19567_10_gram9_right_eq : splitChild? row19567Orientation.signs box19567_10_gram8_left 0 0 3 9 (161990188302143) true = box19567_10_gram9_right := by decide +kernel

private def box19567_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_10_gram9_left.bind (run row19567Orientation.signs 1 0x9031))).map Grid.toRows)
private def box19567_10_gram10_run0 : Option (Grid 12) := box19567_10_gram10_run0Rows.map Grid.ofRows
private theorem box19567_10_gram10_run0_eq : (box19567_10_gram9_left.bind (run row19567Orientation.signs 1 0x9031)) = box19567_10_gram10_run0 := by decide +kernel

private theorem box19567_10_gram10_run : box19567_10_gram9_left.bind (run row19567Orientation.signs 1 0x9031) = box19567_10_gram10_run0 :=
  box19567_10_gram10_run0_eq

private def box19567_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_10_gram10_run0 0 0 3 4 (72829797055200) false).map Grid.toRows)
private def box19567_10_gram10_left : Option (Grid 12) := box19567_10_gram10_leftRows.map Grid.ofRows
private theorem box19567_10_gram10_left_eq : splitChild? row19567Orientation.signs box19567_10_gram10_run0 0 0 3 4 (72829797055200) false = box19567_10_gram10_left := by decide +kernel

private def box19567_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_10_gram10_run0 0 0 3 4 (72829797055200) true).map Grid.toRows)
private def box19567_10_gram10_right : Option (Grid 12) := box19567_10_gram10_rightRows.map Grid.ofRows
private theorem box19567_10_gram10_right_eq : splitChild? row19567Orientation.signs box19567_10_gram10_run0 0 0 3 4 (72829797055200) true = box19567_10_gram10_right := by decide +kernel

private def box19567_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_10_gram10_left.bind (run row19567Orientation.signs 11 0x76a474a14051a041a294a19492439143814354325431))).map Grid.toRows)
private def box19567_10_gram11_run0 : Option (Grid 12) := box19567_10_gram11_run0Rows.map Grid.ofRows
private theorem box19567_10_gram11_run0_eq : (box19567_10_gram10_left.bind (run row19567Orientation.signs 11 0x76a474a14051a041a294a19492439143814354325431)) = box19567_10_gram11_run0 := by decide +kernel

private theorem box19567_10_gram11_run : box19567_10_gram10_left.bind (run row19567Orientation.signs 11 0x76a474a14051a041a294a19492439143814354325431) = box19567_10_gram11_run0 :=
  box19567_10_gram11_run0_eq

private def box19567_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_10_gram11_run0 0 0 3 9 (139059443395827) false).map Grid.toRows)
private def box19567_10_gram11_left : Option (Grid 12) := box19567_10_gram11_leftRows.map Grid.ofRows
private theorem box19567_10_gram11_left_eq : splitChild? row19567Orientation.signs box19567_10_gram11_run0 0 0 3 9 (139059443395827) false = box19567_10_gram11_left := by decide +kernel

private def box19567_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_10_gram11_run0 0 0 3 9 (139059443395827) true).map Grid.toRows)
private def box19567_10_gram11_right : Option (Grid 12) := box19567_10_gram11_rightRows.map Grid.ofRows
private theorem box19567_10_gram11_right_eq : splitChild? row19567Orientation.signs box19567_10_gram11_run0 0 0 3 9 (139059443395827) true = box19567_10_gram11_right := by decide +kernel

private def box19567_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_10_gram11_left.bind (run row19567Orientation.signs 32 0x70a990a8a098a084976497837483a87387614051a398a8739763706376a1a398549676a47483a87360526532a89087b380439562a042b3a7a296a8948694a3946394a194a09484938193924391439043))).map Grid.toRows)
private def box19567_10_gram12_run0 : Option (Grid 12) := box19567_10_gram12_run0Rows.map Grid.ofRows
private theorem box19567_10_gram12_run0_eq : (box19567_10_gram11_left.bind (run row19567Orientation.signs 32 0x70a990a8a098a084976497837483a87387614051a398a8739763706376a1a398549676a47483a87360526532a89087b380439562a042b3a7a296a8948694a3946394a194a09484938193924391439043)) = box19567_10_gram12_run0 := by decide +kernel

private def box19567_10_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_10_gram12_run0.bind (run row19567Orientation.signs 8 0x70a990a8a098a084976497837483a873))).map Grid.toRows)
private def box19567_10_gram12_run32 : Option (Grid 12) := box19567_10_gram12_run32Rows.map Grid.ofRows
private theorem box19567_10_gram12_run32_eq : (box19567_10_gram12_run0.bind (run row19567Orientation.signs 8 0x70a990a8a098a084976497837483a873)) = box19567_10_gram12_run32 := by decide +kernel

private theorem box19567_10_gram12_run : box19567_10_gram11_left.bind (run row19567Orientation.signs 40 0x70a990a8a098a084976497837483a87387614051a398a8739763706376a1a398549676a47483a87360526532a89087b380439562a042b3a7a296a8948694a3946394a194a09484938193924391439043) = box19567_10_gram12_run32 :=
  run_from_eq row19567Orientation.signs 32 8 0x70a990a8a098a084976497837483a87387614051a398a8739763706376a1a398549676a47483a87360526532a89087b380439562a042b3a7a296a8948694a3946394a194a09484938193924391439043 box19567_10_gram12_run0_eq (box19567_10_gram12_run32_eq)

def box19567_10_gram12 : Tree 12 := .close 40 0x70a990a8a098a084976497837483a87387614051a398a8739763706376a1a398549676a47483a87360526532a89087b380439562a042b3a7a296a8948694a3946394a194a09484938193924391439043
private theorem box19567_10_gram12_checked : box19567_10_gram12.checkToFrom row19567Orientation.signs (fun _ => false) box19567_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box19567_10_gram12_run (by decide +kernel)

private def box19567_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_10_gram11_right.bind (run row19567Orientation.signs 14 0xa197978397a187619764976376a174a186946394a194849381939143))).map Grid.toRows)
private def box19567_10_gram13_run0 : Option (Grid 12) := box19567_10_gram13_run0Rows.map Grid.ofRows
private theorem box19567_10_gram13_run0_eq : (box19567_10_gram11_right.bind (run row19567Orientation.signs 14 0xa197978397a187619764976376a174a186946394a194849381939143)) = box19567_10_gram13_run0 := by decide +kernel

private theorem box19567_10_gram13_run : box19567_10_gram11_right.bind (run row19567Orientation.signs 14 0xa197978397a187619764976376a174a186946394a194849381939143) = box19567_10_gram13_run0 :=
  box19567_10_gram13_run0_eq

def box19567_10_gram13 : Tree 12 := .close 14 0xa197978397a187619764976376a174a186946394a194849381939143
private theorem box19567_10_gram13_checked : box19567_10_gram13.checkToFrom row19567Orientation.signs (fun _ => false) box19567_10_gram11_right = true :=
  Tree.checkToFrom_close_eq box19567_10_gram13_run (by decide +kernel)

def box19567_10_gram11 : Tree 12 := .split 11 0x76a474a14051a041a294a19492439143814354325431 3 9 (139059443395827) box19567_10_gram12 box19567_10_gram13
private theorem box19567_10_gram11_checked : box19567_10_gram11.checkToFrom row19567Orientation.signs (fun _ => false) box19567_10_gram10_left = true :=
  Tree.checkToFrom_split_eq box19567_10_gram11_run box19567_10_gram11_left_eq box19567_10_gram11_right_eq box19567_10_gram12_checked box19567_10_gram13_checked

private def box19567_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_10_gram10_right.bind (run row19567Orientation.signs 8 0x21306532a04132406394a29492434031))).map Grid.toRows)
private def box19567_10_gram14_run0 : Option (Grid 12) := box19567_10_gram14_run0Rows.map Grid.ofRows
private theorem box19567_10_gram14_run0_eq : (box19567_10_gram10_right.bind (run row19567Orientation.signs 8 0x21306532a04132406394a29492434031)) = box19567_10_gram14_run0 := by decide +kernel

private theorem box19567_10_gram14_run : box19567_10_gram10_right.bind (run row19567Orientation.signs 8 0x21306532a04132406394a29492434031) = box19567_10_gram14_run0 :=
  box19567_10_gram14_run0_eq

private def box19567_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_10_gram14_run0 0 0 3 9 (139059443395827) false).map Grid.toRows)
private def box19567_10_gram14_left : Option (Grid 12) := box19567_10_gram14_leftRows.map Grid.ofRows
private theorem box19567_10_gram14_left_eq : splitChild? row19567Orientation.signs box19567_10_gram14_run0 0 0 3 9 (139059443395827) false = box19567_10_gram14_left := by decide +kernel

private def box19567_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_10_gram14_run0 0 0 3 9 (139059443395827) true).map Grid.toRows)
private def box19567_10_gram14_right : Option (Grid 12) := box19567_10_gram14_rightRows.map Grid.ofRows
private theorem box19567_10_gram14_right_eq : splitChild? row19567Orientation.signs box19567_10_gram14_run0 0 0 3 9 (139059443395827) true = box19567_10_gram14_right := by decide +kernel

private def box19567_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_10_gram14_left.bind (run row19567Orientation.signs 28 0xa8909062609490626094906254966094804390626052653250218490215395625362a0425361a296a894a3946394a0946094849392439043))).map Grid.toRows)
private def box19567_10_gram15_run0 : Option (Grid 12) := box19567_10_gram15_run0Rows.map Grid.ofRows
private theorem box19567_10_gram15_run0_eq : (box19567_10_gram14_left.bind (run row19567Orientation.signs 28 0xa8909062609490626094906254966094804390626052653250218490215395625362a0425361a296a894a3946394a0946094849392439043)) = box19567_10_gram15_run0 := by decide +kernel

private theorem box19567_10_gram15_run : box19567_10_gram14_left.bind (run row19567Orientation.signs 28 0xa8909062609490626094906254966094804390626052653250218490215395625362a0425361a296a894a3946394a0946094849392439043) = box19567_10_gram15_run0 :=
  box19567_10_gram15_run0_eq

private def box19567_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_10_gram15_run0 0 0 3 4 (94945605382629) false).map Grid.toRows)
private def box19567_10_gram15_left : Option (Grid 12) := box19567_10_gram15_leftRows.map Grid.ofRows
private theorem box19567_10_gram15_left_eq : splitChild? row19567Orientation.signs box19567_10_gram15_run0 0 0 3 4 (94945605382629) false = box19567_10_gram15_left := by decide +kernel

private def box19567_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_10_gram15_run0 0 0 3 4 (94945605382629) true).map Grid.toRows)
private def box19567_10_gram15_right : Option (Grid 12) := box19567_10_gram15_rightRows.map Grid.ofRows
private theorem box19567_10_gram15_right_eq : splitChild? row19567Orientation.signs box19567_10_gram15_run0 0 0 3 4 (94945605382629) true = box19567_10_gram15_right := by decide +kernel

private def box19567_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_10_gram15_left.bind (run row19567Orientation.signs 9 0x93a8a398a873875385435362a34254313240))).map Grid.toRows)
private def box19567_10_gram16_run0 : Option (Grid 12) := box19567_10_gram16_run0Rows.map Grid.ofRows
private theorem box19567_10_gram16_run0_eq : (box19567_10_gram15_left.bind (run row19567Orientation.signs 9 0x93a8a398a873875385435362a34254313240)) = box19567_10_gram16_run0 := by decide +kernel

private theorem box19567_10_gram16_run : box19567_10_gram15_left.bind (run row19567Orientation.signs 9 0x93a8a398a873875385435362a34254313240) = box19567_10_gram16_run0 :=
  box19567_10_gram16_run0_eq

def box19567_10_gram16 : Tree 12 := .close 9 0x93a8a398a873875385435362a34254313240
private theorem box19567_10_gram16_checked : box19567_10_gram16.checkToFrom row19567Orientation.signs (fun _ => false) box19567_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box19567_10_gram16_run (by decide +kernel)

private def box19567_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_10_gram15_right.bind (run row19567Orientation.signs 32 0xa983a873a34287614231a8908690324021303210a29676a461a48694a394a194a094609484938193748387532153854392439143904380435362a142a042423140313240))).map Grid.toRows)
private def box19567_10_gram17_run0 : Option (Grid 12) := box19567_10_gram17_run0Rows.map Grid.ofRows
private theorem box19567_10_gram17_run0_eq : (box19567_10_gram15_right.bind (run row19567Orientation.signs 32 0xa983a873a34287614231a8908690324021303210a29676a461a48694a394a194a094609484938193748387532153854392439143904380435362a142a042423140313240)) = box19567_10_gram17_run0 := by decide +kernel

private def box19567_10_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_10_gram17_run0.bind (run row19567Orientation.signs 2 0xa983a873))).map Grid.toRows)
private def box19567_10_gram17_run32 : Option (Grid 12) := box19567_10_gram17_run32Rows.map Grid.ofRows
private theorem box19567_10_gram17_run32_eq : (box19567_10_gram17_run0.bind (run row19567Orientation.signs 2 0xa983a873)) = box19567_10_gram17_run32 := by decide +kernel

private theorem box19567_10_gram17_run : box19567_10_gram15_right.bind (run row19567Orientation.signs 34 0xa983a873a34287614231a8908690324021303210a29676a461a48694a394a194a094609484938193748387532153854392439143904380435362a142a042423140313240) = box19567_10_gram17_run32 :=
  run_from_eq row19567Orientation.signs 32 2 0xa983a873a34287614231a8908690324021303210a29676a461a48694a394a194a094609484938193748387532153854392439143904380435362a142a042423140313240 box19567_10_gram17_run0_eq (box19567_10_gram17_run32_eq)

def box19567_10_gram17 : Tree 12 := .close 34 0xa983a873a34287614231a8908690324021303210a29676a461a48694a394a194a094609484938193748387532153854392439143904380435362a142a042423140313240
private theorem box19567_10_gram17_checked : box19567_10_gram17.checkToFrom row19567Orientation.signs (fun _ => false) box19567_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box19567_10_gram17_run (by decide +kernel)

def box19567_10_gram15 : Tree 12 := .split 28 0xa8909062609490626094906254966094804390626052653250218490215395625362a0425361a296a894a3946394a0946094849392439043 3 4 (94945605382629) box19567_10_gram16 box19567_10_gram17
private theorem box19567_10_gram15_checked : box19567_10_gram15.checkToFrom row19567Orientation.signs (fun _ => false) box19567_10_gram14_left = true :=
  Tree.checkToFrom_split_eq box19567_10_gram15_run box19567_10_gram15_left_eq box19567_10_gram15_right_eq box19567_10_gram16_checked box19567_10_gram17_checked

private def box19567_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_10_gram14_right.bind (run row19567Orientation.signs 7 0x978370818731a894849381939143))).map Grid.toRows)
private def box19567_10_gram18_run0 : Option (Grid 12) := box19567_10_gram18_run0Rows.map Grid.ofRows
private theorem box19567_10_gram18_run0_eq : (box19567_10_gram14_right.bind (run row19567Orientation.signs 7 0x978370818731a894849381939143)) = box19567_10_gram18_run0 := by decide +kernel

private theorem box19567_10_gram18_run : box19567_10_gram14_right.bind (run row19567Orientation.signs 7 0x978370818731a894849381939143) = box19567_10_gram18_run0 :=
  box19567_10_gram18_run0_eq

private def box19567_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_10_gram18_run0 0 0 3 4 (94945605382629) false).map Grid.toRows)
private def box19567_10_gram18_left : Option (Grid 12) := box19567_10_gram18_leftRows.map Grid.ofRows
private theorem box19567_10_gram18_left_eq : splitChild? row19567Orientation.signs box19567_10_gram18_run0 0 0 3 4 (94945605382629) false = box19567_10_gram18_left := by decide +kernel

private def box19567_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_10_gram18_run0 0 0 3 4 (94945605382629) true).map Grid.toRows)
private def box19567_10_gram18_right : Option (Grid 12) := box19567_10_gram18_rightRows.map Grid.ofRows
private theorem box19567_10_gram18_right_eq : splitChild? row19567Orientation.signs box19567_10_gram18_run0 0 0 3 4 (94945605382629) true = box19567_10_gram18_right := by decide +kernel

private def box19567_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_10_gram18_left.bind (run row19567Orientation.signs 28 0x80a7a097a08470a39783a873975387539543854395625362708154615361a8903240a39463946194a0948493914381439043804354314031))).map Grid.toRows)
private def box19567_10_gram19_run0 : Option (Grid 12) := box19567_10_gram19_run0Rows.map Grid.ofRows
private theorem box19567_10_gram19_run0_eq : (box19567_10_gram18_left.bind (run row19567Orientation.signs 28 0x80a7a097a08470a39783a873975387539543854395625362708154615361a8903240a39463946194a0948493914381439043804354314031)) = box19567_10_gram19_run0 := by decide +kernel

private theorem box19567_10_gram19_run : box19567_10_gram18_left.bind (run row19567Orientation.signs 28 0x80a7a097a08470a39783a873975387539543854395625362708154615361a8903240a39463946194a0948493914381439043804354314031) = box19567_10_gram19_run0 :=
  box19567_10_gram19_run0_eq

def box19567_10_gram19 : Tree 12 := .close 28 0x80a7a097a08470a39783a873975387539543854395625362708154615361a8903240a39463946194a0948493914381439043804354314031
private theorem box19567_10_gram19_checked : box19567_10_gram19.checkToFrom row19567Orientation.signs (fun _ => false) box19567_10_gram18_left = true :=
  Tree.checkToFrom_close_eq box19567_10_gram19_run (by decide +kernel)

private def box19567_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_10_gram18_right.bind (run row19567Orientation.signs 16 0xa09790a4a08470a39783a8738731a89070a9a394a09484938193914390434031))).map Grid.toRows)
private def box19567_10_gram20_run0 : Option (Grid 12) := box19567_10_gram20_run0Rows.map Grid.ofRows
private theorem box19567_10_gram20_run0_eq : (box19567_10_gram18_right.bind (run row19567Orientation.signs 16 0xa09790a4a08470a39783a8738731a89070a9a394a09484938193914390434031)) = box19567_10_gram20_run0 := by decide +kernel

private theorem box19567_10_gram20_run : box19567_10_gram18_right.bind (run row19567Orientation.signs 16 0xa09790a4a08470a39783a8738731a89070a9a394a09484938193914390434031) = box19567_10_gram20_run0 :=
  box19567_10_gram20_run0_eq

def box19567_10_gram20 : Tree 12 := .close 16 0xa09790a4a08470a39783a8738731a89070a9a394a09484938193914390434031
private theorem box19567_10_gram20_checked : box19567_10_gram20.checkToFrom row19567Orientation.signs (fun _ => false) box19567_10_gram18_right = true :=
  Tree.checkToFrom_close_eq box19567_10_gram20_run (by decide +kernel)

def box19567_10_gram18 : Tree 12 := .split 7 0x978370818731a894849381939143 3 4 (94945605382629) box19567_10_gram19 box19567_10_gram20
private theorem box19567_10_gram18_checked : box19567_10_gram18.checkToFrom row19567Orientation.signs (fun _ => false) box19567_10_gram14_right = true :=
  Tree.checkToFrom_split_eq box19567_10_gram18_run box19567_10_gram18_left_eq box19567_10_gram18_right_eq box19567_10_gram19_checked box19567_10_gram20_checked

def box19567_10_gram14 : Tree 12 := .split 8 0x21306532a04132406394a29492434031 3 9 (139059443395827) box19567_10_gram15 box19567_10_gram18
private theorem box19567_10_gram14_checked : box19567_10_gram14.checkToFrom row19567Orientation.signs (fun _ => false) box19567_10_gram10_right = true :=
  Tree.checkToFrom_split_eq box19567_10_gram14_run box19567_10_gram14_left_eq box19567_10_gram14_right_eq box19567_10_gram15_checked box19567_10_gram18_checked

def box19567_10_gram10 : Tree 12 := .split 1 0x9031 3 4 (72829797055200) box19567_10_gram11 box19567_10_gram14
private theorem box19567_10_gram10_checked : box19567_10_gram10.checkToFrom row19567Orientation.signs (fun _ => false) box19567_10_gram9_left = true :=
  Tree.checkToFrom_split_eq box19567_10_gram10_run box19567_10_gram10_left_eq box19567_10_gram10_right_eq box19567_10_gram11_checked box19567_10_gram14_checked

private def box19567_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_10_gram9_right.bind (run row19567Orientation.signs 3 0x903181939143))).map Grid.toRows)
private def box19567_10_gram21_run0 : Option (Grid 12) := box19567_10_gram21_run0Rows.map Grid.ofRows
private theorem box19567_10_gram21_run0_eq : (box19567_10_gram9_right.bind (run row19567Orientation.signs 3 0x903181939143)) = box19567_10_gram21_run0 := by decide +kernel

private theorem box19567_10_gram21_run : box19567_10_gram9_right.bind (run row19567Orientation.signs 3 0x903181939143) = box19567_10_gram21_run0 :=
  box19567_10_gram21_run0_eq

private def box19567_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_10_gram21_run0 0 0 3 4 (72829797055200) false).map Grid.toRows)
private def box19567_10_gram21_left : Option (Grid 12) := box19567_10_gram21_leftRows.map Grid.ofRows
private theorem box19567_10_gram21_left_eq : splitChild? row19567Orientation.signs box19567_10_gram21_run0 0 0 3 4 (72829797055200) false = box19567_10_gram21_left := by decide +kernel

private def box19567_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_10_gram21_run0 0 0 3 4 (72829797055200) true).map Grid.toRows)
private def box19567_10_gram21_right : Option (Grid 12) := box19567_10_gram21_rightRows.map Grid.ofRows
private theorem box19567_10_gram21_right_eq : splitChild? row19567Orientation.signs box19567_10_gram21_run0 0 0 3 4 (72829797055200) true = box19567_10_gram21_right := by decide +kernel

private def box19567_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_10_gram21_left.bind (run row19567Orientation.signs 25 0x7653536265326371756176a971a991a7978397a1876186949764978376a174a184906394a194619491438143904363418431))).map Grid.toRows)
private def box19567_10_gram22_run0 : Option (Grid 12) := box19567_10_gram22_run0Rows.map Grid.ofRows
private theorem box19567_10_gram22_run0_eq : (box19567_10_gram21_left.bind (run row19567Orientation.signs 25 0x7653536265326371756176a971a991a7978397a1876186949764978376a174a184906394a194619491438143904363418431)) = box19567_10_gram22_run0 := by decide +kernel

private theorem box19567_10_gram22_run : box19567_10_gram21_left.bind (run row19567Orientation.signs 25 0x7653536265326371756176a971a991a7978397a1876186949764978376a174a184906394a194619491438143904363418431) = box19567_10_gram22_run0 :=
  box19567_10_gram22_run0_eq

def box19567_10_gram22 : Tree 12 := .close 25 0x7653536265326371756176a971a991a7978397a1876186949764978376a174a184906394a194619491438143904363418431
private theorem box19567_10_gram22_checked : box19567_10_gram22.checkToFrom row19567Orientation.signs (fun _ => false) box19567_10_gram21_left = true :=
  Tree.checkToFrom_close_eq box19567_10_gram22_run (by decide +kernel)

private def box19567_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_10_gram21_right.bind (run row19567Orientation.signs 2 0xa0414031))).map Grid.toRows)
private def box19567_10_gram23_run0 : Option (Grid 12) := box19567_10_gram23_run0Rows.map Grid.ofRows
private theorem box19567_10_gram23_run0_eq : (box19567_10_gram21_right.bind (run row19567Orientation.signs 2 0xa0414031)) = box19567_10_gram23_run0 := by decide +kernel

private theorem box19567_10_gram23_run : box19567_10_gram21_right.bind (run row19567Orientation.signs 2 0xa0414031) = box19567_10_gram23_run0 :=
  box19567_10_gram23_run0_eq

private def box19567_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_10_gram23_run0 0 0 3 9 (184920933208458) false).map Grid.toRows)
private def box19567_10_gram23_left : Option (Grid 12) := box19567_10_gram23_leftRows.map Grid.ofRows
private theorem box19567_10_gram23_left_eq : splitChild? row19567Orientation.signs box19567_10_gram23_run0 0 0 3 9 (184920933208458) false = box19567_10_gram23_left := by decide +kernel

private def box19567_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_10_gram23_run0 0 0 3 9 (184920933208458) true).map Grid.toRows)
private def box19567_10_gram23_right : Option (Grid 12) := box19567_10_gram23_rightRows.map Grid.ofRows
private theorem box19567_10_gram23_right_eq : splitChild? row19567Orientation.signs box19567_10_gram23_run0 0 0 3 9 (184920933208458) true = box19567_10_gram23_right := by decide +kernel

private def box19567_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_10_gram23_left.bind (run row19567Orientation.signs 2 0xa8948493))).map Grid.toRows)
private def box19567_10_gram24_run0 : Option (Grid 12) := box19567_10_gram24_run0Rows.map Grid.ofRows
private theorem box19567_10_gram24_run0_eq : (box19567_10_gram23_left.bind (run row19567Orientation.signs 2 0xa8948493)) = box19567_10_gram24_run0 := by decide +kernel

private theorem box19567_10_gram24_run : box19567_10_gram23_left.bind (run row19567Orientation.signs 2 0xa8948493) = box19567_10_gram24_run0 :=
  box19567_10_gram24_run0_eq

private def box19567_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_10_gram24_run0 0 0 3 4 (94945605382629) false).map Grid.toRows)
private def box19567_10_gram24_left : Option (Grid 12) := box19567_10_gram24_leftRows.map Grid.ofRows
private theorem box19567_10_gram24_left_eq : splitChild? row19567Orientation.signs box19567_10_gram24_run0 0 0 3 4 (94945605382629) false = box19567_10_gram24_left := by decide +kernel

private def box19567_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_10_gram24_run0 0 0 3 4 (94945605382629) true).map Grid.toRows)
private def box19567_10_gram24_right : Option (Grid 12) := box19567_10_gram24_rightRows.map Grid.ofRows
private theorem box19567_10_gram24_right_eq : splitChild? row19567Orientation.signs box19567_10_gram24_run0 0 0 3 4 (94945605382629) true = box19567_10_gram24_right := by decide +kernel

private def box19567_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_10_gram24_left.bind (run row19567Orientation.signs 14 0xa87387a1a398a8738731a890a394a194a09491438143904380434031))).map Grid.toRows)
private def box19567_10_gram25_run0 : Option (Grid 12) := box19567_10_gram25_run0Rows.map Grid.ofRows
private theorem box19567_10_gram25_run0_eq : (box19567_10_gram24_left.bind (run row19567Orientation.signs 14 0xa87387a1a398a8738731a890a394a194a09491438143904380434031)) = box19567_10_gram25_run0 := by decide +kernel

private theorem box19567_10_gram25_run : box19567_10_gram24_left.bind (run row19567Orientation.signs 14 0xa87387a1a398a8738731a890a394a194a09491438143904380434031) = box19567_10_gram25_run0 :=
  box19567_10_gram25_run0_eq

def box19567_10_gram25 : Tree 12 := .close 14 0xa87387a1a398a8738731a890a394a194a09491438143904380434031
private theorem box19567_10_gram25_checked : box19567_10_gram25.checkToFrom row19567Orientation.signs (fun _ => false) box19567_10_gram24_left = true :=
  Tree.checkToFrom_close_eq box19567_10_gram25_run (by decide +kernel)

private def box19567_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_10_gram24_right.bind (run row19567Orientation.signs 18 0xa19891a7a19797649783a87376a18731a89076a4a394a1946194a0947483914381439043))).map Grid.toRows)
private def box19567_10_gram26_run0 : Option (Grid 12) := box19567_10_gram26_run0Rows.map Grid.ofRows
private theorem box19567_10_gram26_run0_eq : (box19567_10_gram24_right.bind (run row19567Orientation.signs 18 0xa19891a7a19797649783a87376a18731a89076a4a394a1946194a0947483914381439043)) = box19567_10_gram26_run0 := by decide +kernel

private theorem box19567_10_gram26_run : box19567_10_gram24_right.bind (run row19567Orientation.signs 18 0xa19891a7a19797649783a87376a18731a89076a4a394a1946194a0947483914381439043) = box19567_10_gram26_run0 :=
  box19567_10_gram26_run0_eq

def box19567_10_gram26 : Tree 12 := .close 18 0xa19891a7a19797649783a87376a18731a89076a4a394a1946194a0947483914381439043
private theorem box19567_10_gram26_checked : box19567_10_gram26.checkToFrom row19567Orientation.signs (fun _ => false) box19567_10_gram24_right = true :=
  Tree.checkToFrom_close_eq box19567_10_gram26_run (by decide +kernel)

def box19567_10_gram24 : Tree 12 := .split 2 0xa8948493 3 4 (94945605382629) box19567_10_gram25 box19567_10_gram26
private theorem box19567_10_gram24_checked : box19567_10_gram24.checkToFrom row19567Orientation.signs (fun _ => false) box19567_10_gram23_left = true :=
  Tree.checkToFrom_split_eq box19567_10_gram24_run box19567_10_gram24_left_eq box19567_10_gram24_right_eq box19567_10_gram25_checked box19567_10_gram26_checked

private def box19567_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_10_gram23_right.bind (run row19567Orientation.signs 2 0xa8948493))).map Grid.toRows)
private def box19567_10_gram27_run0 : Option (Grid 12) := box19567_10_gram27_run0Rows.map Grid.ofRows
private theorem box19567_10_gram27_run0_eq : (box19567_10_gram23_right.bind (run row19567Orientation.signs 2 0xa8948493)) = box19567_10_gram27_run0 := by decide +kernel

private theorem box19567_10_gram27_run : box19567_10_gram23_right.bind (run row19567Orientation.signs 2 0xa8948493) = box19567_10_gram27_run0 :=
  box19567_10_gram27_run0_eq

private def box19567_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_10_gram27_run0 0 0 3 4 (94945605382629) false).map Grid.toRows)
private def box19567_10_gram27_left : Option (Grid 12) := box19567_10_gram27_leftRows.map Grid.ofRows
private theorem box19567_10_gram27_left_eq : splitChild? row19567Orientation.signs box19567_10_gram27_run0 0 0 3 4 (94945605382629) false = box19567_10_gram27_left := by decide +kernel

private def box19567_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_10_gram27_run0 0 0 3 4 (94945605382629) true).map Grid.toRows)
private def box19567_10_gram27_right : Option (Grid 12) := box19567_10_gram27_rightRows.map Grid.ofRows
private theorem box19567_10_gram27_right_eq : splitChild? row19567Orientation.signs box19567_10_gram27_run0 0 0 3 4 (94945605382629) true = box19567_10_gram27_right := by decide +kernel

private def box19567_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_10_gram27_left.bind (run row19567Orientation.signs 19 0x74a676a4748374a176818671876186947163814376a184906394a19461949143904380434031))).map Grid.toRows)
private def box19567_10_gram28_run0 : Option (Grid 12) := box19567_10_gram28_run0Rows.map Grid.ofRows
private theorem box19567_10_gram28_run0_eq : (box19567_10_gram27_left.bind (run row19567Orientation.signs 19 0x74a676a4748374a176818671876186947163814376a184906394a19461949143904380434031)) = box19567_10_gram28_run0 := by decide +kernel

private theorem box19567_10_gram28_run : box19567_10_gram27_left.bind (run row19567Orientation.signs 19 0x74a676a4748374a176818671876186947163814376a184906394a19461949143904380434031) = box19567_10_gram28_run0 :=
  box19567_10_gram28_run0_eq

def box19567_10_gram28 : Tree 12 := .close 19 0x74a676a4748374a176818671876186947163814376a184906394a19461949143904380434031
private theorem box19567_10_gram28_checked : box19567_10_gram28.checkToFrom row19567Orientation.signs (fun _ => false) box19567_10_gram27_left = true :=
  Tree.checkToFrom_close_eq box19567_10_gram28_run (by decide +kernel)

private def box19567_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_10_gram27_right.bind (run row19567Orientation.signs 32 0x927676a472849264826497837483824374a27281876182617261423184909240213086a981a971a990a891a7a197a89686a486949764a26497837483a87372632163824376a1a261873142316321a890849032402130a29676a4a3946394a294a1946194a09474839243914381439043804340313240))).map Grid.toRows)
private def box19567_10_gram29_run0 : Option (Grid 12) := box19567_10_gram29_run0Rows.map Grid.ofRows
private theorem box19567_10_gram29_run0_eq : (box19567_10_gram27_right.bind (run row19567Orientation.signs 32 0x927676a472849264826497837483824374a27281876182617261423184909240213086a981a971a990a891a7a197a89686a486949764a26497837483a87372632163824376a1a261873142316321a890849032402130a29676a4a3946394a294a1946194a09474839243914381439043804340313240)) = box19567_10_gram29_run0 := by decide +kernel

private def box19567_10_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_10_gram29_run0.bind (run row19567Orientation.signs 27 0x927676a472849264826497837483824374a27281876182617261423184909240213086a981a971a990a891a7a197a89686a486949764))).map Grid.toRows)
private def box19567_10_gram29_run32 : Option (Grid 12) := box19567_10_gram29_run32Rows.map Grid.ofRows
private theorem box19567_10_gram29_run32_eq : (box19567_10_gram29_run0.bind (run row19567Orientation.signs 27 0x927676a472849264826497837483824374a27281876182617261423184909240213086a981a971a990a891a7a197a89686a486949764)) = box19567_10_gram29_run32 := by decide +kernel

private theorem box19567_10_gram29_run : box19567_10_gram27_right.bind (run row19567Orientation.signs 59 0x927676a472849264826497837483824374a27281876182617261423184909240213086a981a971a990a891a7a197a89686a486949764a26497837483a87372632163824376a1a261873142316321a890849032402130a29676a4a3946394a294a1946194a09474839243914381439043804340313240) = box19567_10_gram29_run32 :=
  run_from_eq row19567Orientation.signs 32 27 0x927676a472849264826497837483824374a27281876182617261423184909240213086a981a971a990a891a7a197a89686a486949764a26497837483a87372632163824376a1a261873142316321a890849032402130a29676a4a3946394a294a1946194a09474839243914381439043804340313240 box19567_10_gram29_run0_eq (box19567_10_gram29_run32_eq)

def box19567_10_gram29 : Tree 12 := .close 59 0x927676a472849264826497837483824374a27281876182617261423184909240213086a981a971a990a891a7a197a89686a486949764a26497837483a87372632163824376a1a261873142316321a890849032402130a29676a4a3946394a294a1946194a09474839243914381439043804340313240
private theorem box19567_10_gram29_checked : box19567_10_gram29.checkToFrom row19567Orientation.signs (fun _ => false) box19567_10_gram27_right = true :=
  Tree.checkToFrom_close_eq box19567_10_gram29_run (by decide +kernel)

def box19567_10_gram27 : Tree 12 := .split 2 0xa8948493 3 4 (94945605382629) box19567_10_gram28 box19567_10_gram29
private theorem box19567_10_gram27_checked : box19567_10_gram27.checkToFrom row19567Orientation.signs (fun _ => false) box19567_10_gram23_right = true :=
  Tree.checkToFrom_split_eq box19567_10_gram27_run box19567_10_gram27_left_eq box19567_10_gram27_right_eq box19567_10_gram28_checked box19567_10_gram29_checked

def box19567_10_gram23 : Tree 12 := .split 2 0xa0414031 3 9 (184920933208458) box19567_10_gram24 box19567_10_gram27
private theorem box19567_10_gram23_checked : box19567_10_gram23.checkToFrom row19567Orientation.signs (fun _ => false) box19567_10_gram21_right = true :=
  Tree.checkToFrom_split_eq box19567_10_gram23_run box19567_10_gram23_left_eq box19567_10_gram23_right_eq box19567_10_gram24_checked box19567_10_gram27_checked

def box19567_10_gram21 : Tree 12 := .split 3 0x903181939143 3 4 (72829797055200) box19567_10_gram22 box19567_10_gram23
private theorem box19567_10_gram21_checked : box19567_10_gram21.checkToFrom row19567Orientation.signs (fun _ => false) box19567_10_gram9_right = true :=
  Tree.checkToFrom_split_eq box19567_10_gram21_run box19567_10_gram21_left_eq box19567_10_gram21_right_eq box19567_10_gram22_checked box19567_10_gram23_checked

def box19567_10_gram9 : Tree 12 := .split 0 0x0 3 9 (161990188302143) box19567_10_gram10 box19567_10_gram21
private theorem box19567_10_gram9_checked : box19567_10_gram9.checkToFrom row19567Orientation.signs (fun _ => false) box19567_10_gram8_left = true :=
  Tree.checkToFrom_split_eq box19567_10_gram9_run box19567_10_gram9_left_eq box19567_10_gram9_right_eq box19567_10_gram10_checked box19567_10_gram21_checked

private theorem box19567_10_gram30_run : box19567_10_gram8_right.bind (run row19567Orientation.signs 0 0x0) = box19567_10_gram8_right :=
  run_from_zero row19567Orientation.signs 0 box19567_10_gram8_right

private def box19567_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_10_gram8_right 0 0 3 9 (161990188302143) false).map Grid.toRows)
private def box19567_10_gram30_left : Option (Grid 12) := box19567_10_gram30_leftRows.map Grid.ofRows
private theorem box19567_10_gram30_left_eq : splitChild? row19567Orientation.signs box19567_10_gram8_right 0 0 3 9 (161990188302143) false = box19567_10_gram30_left := by decide +kernel

private def box19567_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_10_gram8_right 0 0 3 9 (161990188302143) true).map Grid.toRows)
private def box19567_10_gram30_right : Option (Grid 12) := box19567_10_gram30_rightRows.map Grid.ofRows
private theorem box19567_10_gram30_right_eq : splitChild? row19567Orientation.signs box19567_10_gram8_right 0 0 3 9 (161990188302143) true = box19567_10_gram30_right := by decide +kernel

private def box19567_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_10_gram30_left.bind (run row19567Orientation.signs 9 0xa296a294926484939243a0434231403143a9))).map Grid.toRows)
private def box19567_10_gram31_run0 : Option (Grid 12) := box19567_10_gram31_run0Rows.map Grid.ofRows
private theorem box19567_10_gram31_run0_eq : (box19567_10_gram30_left.bind (run row19567Orientation.signs 9 0xa296a294926484939243a0434231403143a9)) = box19567_10_gram31_run0 := by decide +kernel

private theorem box19567_10_gram31_run : box19567_10_gram30_left.bind (run row19567Orientation.signs 9 0xa296a294926484939243a0434231403143a9) = box19567_10_gram31_run0 :=
  box19567_10_gram31_run0_eq

private def box19567_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_10_gram31_run0 0 0 3 4 (148672365430234) false).map Grid.toRows)
private def box19567_10_gram31_left : Option (Grid 12) := box19567_10_gram31_leftRows.map Grid.ofRows
private theorem box19567_10_gram31_left_eq : splitChild? row19567Orientation.signs box19567_10_gram31_run0 0 0 3 4 (148672365430234) false = box19567_10_gram31_left := by decide +kernel

private def box19567_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_10_gram31_run0 0 0 3 4 (148672365430234) true).map Grid.toRows)
private def box19567_10_gram31_right : Option (Grid 12) := box19567_10_gram31_rightRows.map Grid.ofRows
private theorem box19567_10_gram31_right_eq : splitChild? row19567Orientation.signs box19567_10_gram31_run0 0 0 3 4 (148672365430234) true = box19567_10_gram31_right := by decide +kernel

private def box19567_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_10_gram31_left.bind (run row19567Orientation.signs 32 0xa873a3423241873142314321a890215081302130321080a9a87321439043906250626052a342a04260426532324187314231403143215021a8902130a296a0949264814321439043a84142314321849032402130321090a46394a19491438143214390a260a2a04240313240))).map Grid.toRows)
private def box19567_10_gram32_run0 : Option (Grid 12) := box19567_10_gram32_run0Rows.map Grid.ofRows
private theorem box19567_10_gram32_run0_eq : (box19567_10_gram31_left.bind (run row19567Orientation.signs 32 0xa873a3423241873142314321a890215081302130321080a9a87321439043906250626052a342a04260426532324187314231403143215021a8902130a296a0949264814321439043a84142314321849032402130321090a46394a19491438143214390a260a2a04240313240)) = box19567_10_gram32_run0 := by decide +kernel

private def box19567_10_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_10_gram32_run0.bind (run row19567Orientation.signs 22 0xa873a3423241873142314321a890215081302130321080a9a87321439043906250626052a342a04260426532))).map Grid.toRows)
private def box19567_10_gram32_run32 : Option (Grid 12) := box19567_10_gram32_run32Rows.map Grid.ofRows
private theorem box19567_10_gram32_run32_eq : (box19567_10_gram32_run0.bind (run row19567Orientation.signs 22 0xa873a3423241873142314321a890215081302130321080a9a87321439043906250626052a342a04260426532)) = box19567_10_gram32_run32 := by decide +kernel

private theorem box19567_10_gram32_run : box19567_10_gram31_left.bind (run row19567Orientation.signs 54 0xa873a3423241873142314321a890215081302130321080a9a87321439043906250626052a342a04260426532324187314231403143215021a8902130a296a0949264814321439043a84142314321849032402130321090a46394a19491438143214390a260a2a04240313240) = box19567_10_gram32_run32 :=
  run_from_eq row19567Orientation.signs 32 22 0xa873a3423241873142314321a890215081302130321080a9a87321439043906250626052a342a04260426532324187314231403143215021a8902130a296a0949264814321439043a84142314321849032402130321090a46394a19491438143214390a260a2a04240313240 box19567_10_gram32_run0_eq (box19567_10_gram32_run32_eq)

def box19567_10_gram32 : Tree 12 := .close 54 0xa873a3423241873142314321a890215081302130321080a9a87321439043906250626052a342a04260426532324187314231403143215021a8902130a296a0949264814321439043a84142314321849032402130321090a46394a19491438143214390a260a2a04240313240
private theorem box19567_10_gram32_checked : box19567_10_gram32.checkToFrom row19567Orientation.signs (fun _ => false) box19567_10_gram31_left = true :=
  Tree.checkToFrom_close_eq box19567_10_gram32_run (by decide +kernel)

private def box19567_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_10_gram31_right.bind (run row19567Orientation.signs 6 0x43212130321021a4a1949143))).map Grid.toRows)
private def box19567_10_gram33_run0 : Option (Grid 12) := box19567_10_gram33_run0Rows.map Grid.ofRows
private theorem box19567_10_gram33_run0_eq : (box19567_10_gram31_right.bind (run row19567Orientation.signs 6 0x43212130321021a4a1949143)) = box19567_10_gram33_run0 := by decide +kernel

private theorem box19567_10_gram33_run : box19567_10_gram31_right.bind (run row19567Orientation.signs 6 0x43212130321021a4a1949143) = box19567_10_gram33_run0 :=
  box19567_10_gram33_run0_eq

def box19567_10_gram33 : Tree 12 := .close 6 0x43212130321021a4a1949143
private theorem box19567_10_gram33_checked : box19567_10_gram33.checkToFrom row19567Orientation.signs (fun _ => false) box19567_10_gram31_right = true :=
  Tree.checkToFrom_close_eq box19567_10_gram33_run (by decide +kernel)

def box19567_10_gram31 : Tree 12 := .split 9 0xa296a294926484939243a0434231403143a9 3 4 (148672365430234) box19567_10_gram32 box19567_10_gram33
private theorem box19567_10_gram31_checked : box19567_10_gram31.checkToFrom row19567Orientation.signs (fun _ => false) box19567_10_gram30_left = true :=
  Tree.checkToFrom_split_eq box19567_10_gram31_run box19567_10_gram31_left_eq box19567_10_gram31_right_eq box19567_10_gram32_checked box19567_10_gram33_checked

private def box19567_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_10_gram30_right.bind (run row19567Orientation.signs 1 0x43a9))).map Grid.toRows)
private def box19567_10_gram34_run0 : Option (Grid 12) := box19567_10_gram34_run0Rows.map Grid.ofRows
private theorem box19567_10_gram34_run0_eq : (box19567_10_gram30_right.bind (run row19567Orientation.signs 1 0x43a9)) = box19567_10_gram34_run0 := by decide +kernel

private theorem box19567_10_gram34_run : box19567_10_gram30_right.bind (run row19567Orientation.signs 1 0x43a9) = box19567_10_gram34_run0 :=
  box19567_10_gram34_run0_eq

private def box19567_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_10_gram34_run0 0 0 3 4 (156666042725510) false).map Grid.toRows)
private def box19567_10_gram34_left : Option (Grid 12) := box19567_10_gram34_leftRows.map Grid.ofRows
private theorem box19567_10_gram34_left_eq : splitChild? row19567Orientation.signs box19567_10_gram34_run0 0 0 3 4 (156666042725510) false = box19567_10_gram34_left := by decide +kernel

private def box19567_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_10_gram34_run0 0 0 3 4 (156666042725510) true).map Grid.toRows)
private def box19567_10_gram34_right : Option (Grid 12) := box19567_10_gram34_rightRows.map Grid.ofRows
private theorem box19567_10_gram34_right_eq : splitChild? row19567Orientation.signs box19567_10_gram34_run0 0 0 3 4 (156666042725510) true = box19567_10_gram34_right := by decide +kernel

private def box19567_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_10_gram34_left.bind (run row19567Orientation.signs 32 0x91a791a6a196916561a49764a16476a3978374a2956293626152a342a14265327432a132324187314231432172a07230213063205310321070a9a296639492649783975381432143956290625062a342a042604287314231403143215021324021303210a2969264849381432143324142316031403143212130924332406394a29484939243a043704342314031))).map Grid.toRows)
private def box19567_10_gram35_run0 : Option (Grid 12) := box19567_10_gram35_run0Rows.map Grid.ofRows
private theorem box19567_10_gram35_run0_eq : (box19567_10_gram34_left.bind (run row19567Orientation.signs 32 0x91a791a6a196916561a49764a16476a3978374a2956293626152a342a14265327432a132324187314231432172a07230213063205310321070a9a296639492649783975381432143956290625062a342a042604287314231403143215021324021303210a2969264849381432143324142316031403143212130924332406394a29484939243a043704342314031)) = box19567_10_gram35_run0 := by decide +kernel

private def box19567_10_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_10_gram35_run0.bind (run row19567Orientation.signs 32 0x91a791a6a196916561a49764a16476a3978374a2956293626152a342a14265327432a132324187314231432172a07230213063205310321070a9a296639492649783975381432143956290625062))).map Grid.toRows)
private def box19567_10_gram35_run32 : Option (Grid 12) := box19567_10_gram35_run32Rows.map Grid.ofRows
private theorem box19567_10_gram35_run32_eq : (box19567_10_gram35_run0.bind (run row19567Orientation.signs 32 0x91a791a6a196916561a49764a16476a3978374a2956293626152a342a14265327432a132324187314231432172a07230213063205310321070a9a296639492649783975381432143956290625062)) = box19567_10_gram35_run32 := by decide +kernel

private def box19567_10_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_10_gram35_run32.bind (run row19567Orientation.signs 7 0x91a791a6a196916561a49764a164))).map Grid.toRows)
private def box19567_10_gram35_run64 : Option (Grid 12) := box19567_10_gram35_run64Rows.map Grid.ofRows
private theorem box19567_10_gram35_run64_eq : (box19567_10_gram35_run32.bind (run row19567Orientation.signs 7 0x91a791a6a196916561a49764a164)) = box19567_10_gram35_run64 := by decide +kernel

private theorem box19567_10_gram35_run : box19567_10_gram34_left.bind (run row19567Orientation.signs 71 0x91a791a6a196916561a49764a16476a3978374a2956293626152a342a14265327432a132324187314231432172a07230213063205310321070a9a296639492649783975381432143956290625062a342a042604287314231403143215021324021303210a2969264849381432143324142316031403143212130924332406394a29484939243a043704342314031) = box19567_10_gram35_run64 :=
  run_from_eq row19567Orientation.signs 32 39 0x91a791a6a196916561a49764a16476a3978374a2956293626152a342a14265327432a132324187314231432172a07230213063205310321070a9a296639492649783975381432143956290625062a342a042604287314231403143215021324021303210a2969264849381432143324142316031403143212130924332406394a29484939243a043704342314031 box19567_10_gram35_run0_eq (run_from_eq row19567Orientation.signs 32 7 0x91a791a6a196916561a49764a16476a3978374a2956293626152a342a14265327432a132324187314231432172a07230213063205310321070a9a296639492649783975381432143956290625062 box19567_10_gram35_run32_eq (box19567_10_gram35_run64_eq))

def box19567_10_gram35 : Tree 12 := .close 71 0x91a791a6a196916561a49764a16476a3978374a2956293626152a342a14265327432a132324187314231432172a07230213063205310321070a9a296639492649783975381432143956290625062a342a042604287314231403143215021324021303210a2969264849381432143324142316031403143212130924332406394a29484939243a043704342314031
private theorem box19567_10_gram35_checked : box19567_10_gram35.checkToFrom row19567Orientation.signs (fun _ => false) box19567_10_gram34_left = true :=
  Tree.checkToFrom_close_eq box19567_10_gram35_run (by decide +kernel)

private def box19567_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_10_gram34_right.bind (run row19567Orientation.signs 12 0x43212130321021a443a2a132a264a26363a9a39463944231))).map Grid.toRows)
private def box19567_10_gram36_run0 : Option (Grid 12) := box19567_10_gram36_run0Rows.map Grid.ofRows
private theorem box19567_10_gram36_run0_eq : (box19567_10_gram34_right.bind (run row19567Orientation.signs 12 0x43212130321021a443a2a132a264a26363a9a39463944231)) = box19567_10_gram36_run0 := by decide +kernel

private theorem box19567_10_gram36_run : box19567_10_gram34_right.bind (run row19567Orientation.signs 12 0x43212130321021a443a2a132a264a26363a9a39463944231) = box19567_10_gram36_run0 :=
  box19567_10_gram36_run0_eq

def box19567_10_gram36 : Tree 12 := .close 12 0x43212130321021a443a2a132a264a26363a9a39463944231
private theorem box19567_10_gram36_checked : box19567_10_gram36.checkToFrom row19567Orientation.signs (fun _ => false) box19567_10_gram34_right = true :=
  Tree.checkToFrom_close_eq box19567_10_gram36_run (by decide +kernel)

def box19567_10_gram34 : Tree 12 := .split 1 0x43a9 3 4 (156666042725510) box19567_10_gram35 box19567_10_gram36
private theorem box19567_10_gram34_checked : box19567_10_gram34.checkToFrom row19567Orientation.signs (fun _ => false) box19567_10_gram30_right = true :=
  Tree.checkToFrom_split_eq box19567_10_gram34_run box19567_10_gram34_left_eq box19567_10_gram34_right_eq box19567_10_gram35_checked box19567_10_gram36_checked

def box19567_10_gram30 : Tree 12 := .split 0 0x0 3 9 (161990188302143) box19567_10_gram31 box19567_10_gram34
private theorem box19567_10_gram30_checked : box19567_10_gram30.checkToFrom row19567Orientation.signs (fun _ => false) box19567_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box19567_10_gram30_run box19567_10_gram30_left_eq box19567_10_gram30_right_eq box19567_10_gram31_checked box19567_10_gram34_checked

def box19567_10_gram8 : Tree 12 := .split 19 0x5021823021303210215321303210215321303210215321303210215321303210215321303210 3 4 (117061413710058) box19567_10_gram9 box19567_10_gram30
private theorem box19567_10_gram8_checked : box19567_10_gram8.checkToFrom row19567Orientation.signs (fun _ => false) box19567_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box19567_10_gram8_run box19567_10_gram8_left_eq box19567_10_gram8_right_eq box19567_10_gram9_checked box19567_10_gram30_checked

def box19567_10_gram0 : Tree 12 := .split 8 0x21532130321091a4a1742153ba716351 3 9 (116128698489512) box19567_10_gram1 box19567_10_gram8
private theorem box19567_10_gram0_checked : box19567_10_gram0.checkToFrom row19567Orientation.signs (fun _ => false) box19567_10_start = true :=
  Tree.checkToFrom_split_eq box19567_10_gram0_run box19567_10_gram0_left_eq box19567_10_gram0_right_eq box19567_10_gram1_checked box19567_10_gram8_checked

def box19567_10 : CoherenceTree 12 := .box box19567_10_gram0

theorem box19567_10_checked : box19567_10.withAngles row19567Pattern row19567Orientation.signs row19567Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19567Pattern) (s := row19567Orientation.signs) (cuts := row19567Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box19567_10_gram0)
    box19567_10_start_eq box19567_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
