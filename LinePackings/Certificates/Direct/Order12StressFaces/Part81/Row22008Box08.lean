module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22008 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22008_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22008Pattern row22008Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box22008_8_start : Option (Grid 12) := box22008_8_startRows.map Grid.ofRows
private theorem box22008_8_start_eq : (some (angleStart row22008Pattern row22008Cuts (207482242207841, 207851678114774))) = box22008_8_start := by decide +kernel

private def box22008_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_start.bind (run row22008Orientation.signs 13 0x8051502121307120321070942130321073852153946021303210))).map Grid.toRows)
private def box22008_8_gram0_run0 : Option (Grid 12) := box22008_8_gram0_run0Rows.map Grid.ofRows
private theorem box22008_8_gram0_run0_eq : (box22008_8_start.bind (run row22008Orientation.signs 13 0x8051502121307120321070942130321073852153946021303210)) = box22008_8_gram0_run0 := by decide +kernel

private theorem box22008_8_gram0_run : box22008_8_start.bind (run row22008Orientation.signs 13 0x8051502121307120321070942130321073852153946021303210) = box22008_8_gram0_run0 :=
  box22008_8_gram0_run0_eq

private def box22008_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_8_gram0_run0 0 0 1 11 (114965182942012) false).map Grid.toRows)
private def box22008_8_gram0_left : Option (Grid 12) := box22008_8_gram0_leftRows.map Grid.ofRows
private theorem box22008_8_gram0_left_eq : splitChild? row22008Orientation.signs box22008_8_gram0_run0 0 0 1 11 (114965182942012) false = box22008_8_gram0_left := by decide +kernel

private def box22008_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_8_gram0_run0 0 0 1 11 (114965182942012) true).map Grid.toRows)
private def box22008_8_gram0_right : Option (Grid 12) := box22008_8_gram0_rightRows.map Grid.ofRows
private theorem box22008_8_gram0_right_eq : splitChild? row22008Orientation.signs box22008_8_gram0_run0 0 0 1 11 (114965182942012) true = box22008_8_gram0_right := by decide +kernel

private def box22008_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram0_left.bind (run row22008Orientation.signs 13 0x5021213032102153213032102153213032102153213032102153))).map Grid.toRows)
private def box22008_8_gram1_run0 : Option (Grid 12) := box22008_8_gram1_run0Rows.map Grid.ofRows
private theorem box22008_8_gram1_run0_eq : (box22008_8_gram0_left.bind (run row22008Orientation.signs 13 0x5021213032102153213032102153213032102153213032102153)) = box22008_8_gram1_run0 := by decide +kernel

private theorem box22008_8_gram1_run : box22008_8_gram0_left.bind (run row22008Orientation.signs 13 0x5021213032102153213032102153213032102153213032102153) = box22008_8_gram1_run0 :=
  box22008_8_gram1_run0_eq

private def box22008_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_8_gram1_run0 0 0 3 11 (-132916896548760) false).map Grid.toRows)
private def box22008_8_gram1_left : Option (Grid 12) := box22008_8_gram1_leftRows.map Grid.ofRows
private theorem box22008_8_gram1_left_eq : splitChild? row22008Orientation.signs box22008_8_gram1_run0 0 0 3 11 (-132916896548760) false = box22008_8_gram1_left := by decide +kernel

private def box22008_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_8_gram1_run0 0 0 3 11 (-132916896548760) true).map Grid.toRows)
private def box22008_8_gram1_right : Option (Grid 12) := box22008_8_gram1_rightRows.map Grid.ofRows
private theorem box22008_8_gram1_right_eq : splitChild? row22008Orientation.signs box22008_8_gram1_run0 0 0 3 11 (-132916896548760) true = box22008_8_gram1_right := by decide +kernel

private theorem box22008_8_gram2_run : box22008_8_gram1_left.bind (run row22008Orientation.signs 0 0x0) = box22008_8_gram1_left :=
  run_from_zero row22008Orientation.signs 0 box22008_8_gram1_left

private def box22008_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_8_gram1_left 0 0 1 11 (68627683050168) false).map Grid.toRows)
private def box22008_8_gram2_left : Option (Grid 12) := box22008_8_gram2_leftRows.map Grid.ofRows
private theorem box22008_8_gram2_left_eq : splitChild? row22008Orientation.signs box22008_8_gram1_left 0 0 1 11 (68627683050168) false = box22008_8_gram2_left := by decide +kernel

private def box22008_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_8_gram1_left 0 0 1 11 (68627683050168) true).map Grid.toRows)
private def box22008_8_gram2_right : Option (Grid 12) := box22008_8_gram2_rightRows.map Grid.ofRows
private theorem box22008_8_gram2_right_eq : splitChild? row22008Orientation.signs box22008_8_gram1_left 0 0 1 11 (68627683050168) true = box22008_8_gram2_right := by decide +kernel

private def box22008_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram2_left.bind (run row22008Orientation.signs 1 0xa1b8))).map Grid.toRows)
private def box22008_8_gram3_run0 : Option (Grid 12) := box22008_8_gram3_run0Rows.map Grid.ofRows
private theorem box22008_8_gram3_run0_eq : (box22008_8_gram2_left.bind (run row22008Orientation.signs 1 0xa1b8)) = box22008_8_gram3_run0 := by decide +kernel

private theorem box22008_8_gram3_run : box22008_8_gram2_left.bind (run row22008Orientation.signs 1 0xa1b8) = box22008_8_gram3_run0 :=
  box22008_8_gram3_run0_eq

private def box22008_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_8_gram3_run0 0 0 3 11 (-170384287331767) false).map Grid.toRows)
private def box22008_8_gram3_left : Option (Grid 12) := box22008_8_gram3_leftRows.map Grid.ofRows
private theorem box22008_8_gram3_left_eq : splitChild? row22008Orientation.signs box22008_8_gram3_run0 0 0 3 11 (-170384287331767) false = box22008_8_gram3_left := by decide +kernel

private def box22008_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_8_gram3_run0 0 0 3 11 (-170384287331767) true).map Grid.toRows)
private def box22008_8_gram3_right : Option (Grid 12) := box22008_8_gram3_rightRows.map Grid.ofRows
private theorem box22008_8_gram3_right_eq : splitChild? row22008Orientation.signs box22008_8_gram3_run0 0 0 3 11 (-170384287331767) true = box22008_8_gram3_right := by decide +kernel

private def box22008_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram3_left.bind (run row22008Orientation.signs 8 0x312021b3b253b35253b1321021b3b253))).map Grid.toRows)
private def box22008_8_gram4_run0 : Option (Grid 12) := box22008_8_gram4_run0Rows.map Grid.ofRows
private theorem box22008_8_gram4_run0_eq : (box22008_8_gram3_left.bind (run row22008Orientation.signs 8 0x312021b3b253b35253b1321021b3b253)) = box22008_8_gram4_run0 := by decide +kernel

private theorem box22008_8_gram4_run : box22008_8_gram3_left.bind (run row22008Orientation.signs 8 0x312021b3b253b35253b1321021b3b253) = box22008_8_gram4_run0 :=
  box22008_8_gram4_run0_eq

def box22008_8_gram4 : Tree 12 := .close 8 0x312021b3b253b35253b1321021b3b253
private theorem box22008_8_gram4_checked : box22008_8_gram4.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box22008_8_gram4_run (by decide +kernel)

private def box22008_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram3_right.bind (run row22008Orientation.signs 2 0x98a3a3b8))).map Grid.toRows)
private def box22008_8_gram5_run0 : Option (Grid 12) := box22008_8_gram5_run0Rows.map Grid.ofRows
private theorem box22008_8_gram5_run0_eq : (box22008_8_gram3_right.bind (run row22008Orientation.signs 2 0x98a3a3b8)) = box22008_8_gram5_run0 := by decide +kernel

private theorem box22008_8_gram5_run : box22008_8_gram3_right.bind (run row22008Orientation.signs 2 0x98a3a3b8) = box22008_8_gram5_run0 :=
  box22008_8_gram5_run0_eq

private def box22008_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_8_gram5_run0 0 0 1 11 (46516700957209) false).map Grid.toRows)
private def box22008_8_gram5_left : Option (Grid 12) := box22008_8_gram5_leftRows.map Grid.ofRows
private theorem box22008_8_gram5_left_eq : splitChild? row22008Orientation.signs box22008_8_gram5_run0 0 0 1 11 (46516700957209) false = box22008_8_gram5_left := by decide +kernel

private def box22008_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_8_gram5_run0 0 0 1 11 (46516700957209) true).map Grid.toRows)
private def box22008_8_gram5_right : Option (Grid 12) := box22008_8_gram5_rightRows.map Grid.ofRows
private theorem box22008_8_gram5_right_eq : splitChild? row22008Orientation.signs box22008_8_gram5_run0 0 0 1 11 (46516700957209) true = box22008_8_gram5_right := by decide +kernel

private def box22008_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram5_left.bind (run row22008Orientation.signs 5 0xa1b8a2b5a1b5a5b1b251))).map Grid.toRows)
private def box22008_8_gram6_run0 : Option (Grid 12) := box22008_8_gram6_run0Rows.map Grid.ofRows
private theorem box22008_8_gram6_run0_eq : (box22008_8_gram5_left.bind (run row22008Orientation.signs 5 0xa1b8a2b5a1b5a5b1b251)) = box22008_8_gram6_run0 := by decide +kernel

private theorem box22008_8_gram6_run : box22008_8_gram5_left.bind (run row22008Orientation.signs 5 0xa1b8a2b5a1b5a5b1b251) = box22008_8_gram6_run0 :=
  box22008_8_gram6_run0_eq

private def box22008_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_8_gram6_run0 0 0 3 11 (-151650591940264) false).map Grid.toRows)
private def box22008_8_gram6_left : Option (Grid 12) := box22008_8_gram6_leftRows.map Grid.ofRows
private theorem box22008_8_gram6_left_eq : splitChild? row22008Orientation.signs box22008_8_gram6_run0 0 0 3 11 (-151650591940264) false = box22008_8_gram6_left := by decide +kernel

private def box22008_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_8_gram6_run0 0 0 3 11 (-151650591940264) true).map Grid.toRows)
private def box22008_8_gram6_right : Option (Grid 12) := box22008_8_gram6_rightRows.map Grid.ofRows
private theorem box22008_8_gram6_right_eq : splitChild? row22008Orientation.signs box22008_8_gram6_run0 0 0 3 11 (-151650591940264) true = box22008_8_gram6_right := by decide +kernel

private def box22008_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram6_left.bind (run row22008Orientation.signs 8 0xa9b8a09898a39183a3b898b3a0b3b083))).map Grid.toRows)
private def box22008_8_gram7_run0 : Option (Grid 12) := box22008_8_gram7_run0Rows.map Grid.ofRows
private theorem box22008_8_gram7_run0_eq : (box22008_8_gram6_left.bind (run row22008Orientation.signs 8 0xa9b8a09898a39183a3b898b3a0b3b083)) = box22008_8_gram7_run0 := by decide +kernel

private theorem box22008_8_gram7_run : box22008_8_gram6_left.bind (run row22008Orientation.signs 8 0xa9b8a09898a39183a3b898b3a0b3b083) = box22008_8_gram7_run0 :=
  box22008_8_gram7_run0_eq

private def box22008_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_8_gram7_run0 0 0 1 11 (35461209910729) false).map Grid.toRows)
private def box22008_8_gram7_left : Option (Grid 12) := box22008_8_gram7_leftRows.map Grid.ofRows
private theorem box22008_8_gram7_left_eq : splitChild? row22008Orientation.signs box22008_8_gram7_run0 0 0 1 11 (35461209910729) false = box22008_8_gram7_left := by decide +kernel

private def box22008_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_8_gram7_run0 0 0 1 11 (35461209910729) true).map Grid.toRows)
private def box22008_8_gram7_right : Option (Grid 12) := box22008_8_gram7_rightRows.map Grid.ofRows
private theorem box22008_8_gram7_right_eq : splitChild? row22008Orientation.signs box22008_8_gram7_run0 0 0 1 11 (35461209910729) true = box22008_8_gram7_right := by decide +kernel

private def box22008_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram7_left.bind (run row22008Orientation.signs 11 0xa490946090a3a08340b1b4a18031a1b8a1b581b5b031))).map Grid.toRows)
private def box22008_8_gram8_run0 : Option (Grid 12) := box22008_8_gram8_run0Rows.map Grid.ofRows
private theorem box22008_8_gram8_run0_eq : (box22008_8_gram7_left.bind (run row22008Orientation.signs 11 0xa490946090a3a08340b1b4a18031a1b8a1b581b5b031)) = box22008_8_gram8_run0 := by decide +kernel

private theorem box22008_8_gram8_run : box22008_8_gram7_left.bind (run row22008Orientation.signs 11 0xa490946090a3a08340b1b4a18031a1b8a1b581b5b031) = box22008_8_gram8_run0 :=
  box22008_8_gram8_run0_eq

def box22008_8_gram8 : Tree 12 := .close 11 0xa490946090a3a08340b1b4a18031a1b8a1b581b5b031
private theorem box22008_8_gram8_checked : box22008_8_gram8.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box22008_8_gram8_run (by decide +kernel)

private def box22008_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram7_right.bind (run row22008Orientation.signs 32 0xa194a16494a343a2432161b094a0b690a690946021303210a1b890a38193a253215343a2a0b1a0514051503121303210a1b891b3b0832153a5b154b153b180b1b031))).map Grid.toRows)
private def box22008_8_gram9_run0 : Option (Grid 12) := box22008_8_gram9_run0Rows.map Grid.ofRows
private theorem box22008_8_gram9_run0_eq : (box22008_8_gram7_right.bind (run row22008Orientation.signs 32 0xa194a16494a343a2432161b094a0b690a690946021303210a1b890a38193a253215343a2a0b1a0514051503121303210a1b891b3b0832153a5b154b153b180b1b031)) = box22008_8_gram9_run0 := by decide +kernel

private def box22008_8_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram9_run0.bind (run row22008Orientation.signs 1 0xa194))).map Grid.toRows)
private def box22008_8_gram9_run32 : Option (Grid 12) := box22008_8_gram9_run32Rows.map Grid.ofRows
private theorem box22008_8_gram9_run32_eq : (box22008_8_gram9_run0.bind (run row22008Orientation.signs 1 0xa194)) = box22008_8_gram9_run32 := by decide +kernel

private theorem box22008_8_gram9_run : box22008_8_gram7_right.bind (run row22008Orientation.signs 33 0xa194a16494a343a2432161b094a0b690a690946021303210a1b890a38193a253215343a2a0b1a0514051503121303210a1b891b3b0832153a5b154b153b180b1b031) = box22008_8_gram9_run32 :=
  run_from_eq row22008Orientation.signs 32 1 0xa194a16494a343a2432161b094a0b690a690946021303210a1b890a38193a253215343a2a0b1a0514051503121303210a1b891b3b0832153a5b154b153b180b1b031 box22008_8_gram9_run0_eq (box22008_8_gram9_run32_eq)

def box22008_8_gram9 : Tree 12 := .close 33 0xa194a16494a343a2432161b094a0b690a690946021303210a1b890a38193a253215343a2a0b1a0514051503121303210a1b891b3b0832153a5b154b153b180b1b031
private theorem box22008_8_gram9_checked : box22008_8_gram9.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box22008_8_gram9_run (by decide +kernel)

def box22008_8_gram7 : Tree 12 := .split 8 0xa9b8a09898a39183a3b898b3a0b3b083 1 11 (35461209910729) box22008_8_gram8 box22008_8_gram9
private theorem box22008_8_gram7_checked : box22008_8_gram7.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box22008_8_gram7_run box22008_8_gram7_left_eq box22008_8_gram7_right_eq box22008_8_gram8_checked box22008_8_gram9_checked

private def box22008_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram6_right.bind (run row22008Orientation.signs 5 0xa253a9b8a3b898b3b083))).map Grid.toRows)
private def box22008_8_gram10_run0 : Option (Grid 12) := box22008_8_gram10_run0Rows.map Grid.ofRows
private theorem box22008_8_gram10_run0_eq : (box22008_8_gram6_right.bind (run row22008Orientation.signs 5 0xa253a9b8a3b898b3b083)) = box22008_8_gram10_run0 := by decide +kernel

private theorem box22008_8_gram10_run : box22008_8_gram6_right.bind (run row22008Orientation.signs 5 0xa253a9b8a3b898b3b083) = box22008_8_gram10_run0 :=
  box22008_8_gram10_run0_eq

private def box22008_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_8_gram10_run0 0 0 1 11 (35461209910729) false).map Grid.toRows)
private def box22008_8_gram10_left : Option (Grid 12) := box22008_8_gram10_leftRows.map Grid.ofRows
private theorem box22008_8_gram10_left_eq : splitChild? row22008Orientation.signs box22008_8_gram10_run0 0 0 1 11 (35461209910729) false = box22008_8_gram10_left := by decide +kernel

private def box22008_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_8_gram10_run0 0 0 1 11 (35461209910729) true).map Grid.toRows)
private def box22008_8_gram10_right : Option (Grid 12) := box22008_8_gram10_rightRows.map Grid.ofRows
private theorem box22008_8_gram10_right_eq : splitChild? row22008Orientation.signs box22008_8_gram10_run0 0 0 1 11 (35461209910729) true = box22008_8_gram10_right := by decide +kernel

private def box22008_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram10_left.bind (run row22008Orientation.signs 3 0xb83181b581b3))).map Grid.toRows)
private def box22008_8_gram11_run0 : Option (Grid 12) := box22008_8_gram11_run0Rows.map Grid.ofRows
private theorem box22008_8_gram11_run0_eq : (box22008_8_gram10_left.bind (run row22008Orientation.signs 3 0xb83181b581b3)) = box22008_8_gram11_run0 := by decide +kernel

private theorem box22008_8_gram11_run : box22008_8_gram10_left.bind (run row22008Orientation.signs 3 0xb83181b581b3) = box22008_8_gram11_run0 :=
  box22008_8_gram11_run0_eq

def box22008_8_gram11 : Tree 12 := .close 3 0xb83181b581b3
private theorem box22008_8_gram11_checked : box22008_8_gram11.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box22008_8_gram11_run (by decide +kernel)

private def box22008_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram10_right.bind (run row22008Orientation.signs 10 0xa1b4b4a1a051a2b5a1b4a5b1b4a1a1b8a1b4b4a1))).map Grid.toRows)
private def box22008_8_gram12_run0 : Option (Grid 12) := box22008_8_gram12_run0Rows.map Grid.ofRows
private theorem box22008_8_gram12_run0_eq : (box22008_8_gram10_right.bind (run row22008Orientation.signs 10 0xa1b4b4a1a051a2b5a1b4a5b1b4a1a1b8a1b4b4a1)) = box22008_8_gram12_run0 := by decide +kernel

private theorem box22008_8_gram12_run : box22008_8_gram10_right.bind (run row22008Orientation.signs 10 0xa1b4b4a1a051a2b5a1b4a5b1b4a1a1b8a1b4b4a1) = box22008_8_gram12_run0 :=
  box22008_8_gram12_run0_eq

private def box22008_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_8_gram12_run0 0 0 3 11 (-142283744244512) false).map Grid.toRows)
private def box22008_8_gram12_left : Option (Grid 12) := box22008_8_gram12_leftRows.map Grid.ofRows
private theorem box22008_8_gram12_left_eq : splitChild? row22008Orientation.signs box22008_8_gram12_run0 0 0 3 11 (-142283744244512) false = box22008_8_gram12_left := by decide +kernel

private def box22008_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_8_gram12_run0 0 0 3 11 (-142283744244512) true).map Grid.toRows)
private def box22008_8_gram12_right : Option (Grid 12) := box22008_8_gram12_rightRows.map Grid.ofRows
private theorem box22008_8_gram12_right_eq : splitChild? row22008Orientation.signs box22008_8_gram12_run0 0 0 3 11 (-142283744244512) true = box22008_8_gram12_right := by decide +kernel

private def box22008_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram12_left.bind (run row22008Orientation.signs 18 0xa194a164a9b3918361b094a0b690a6909460a9b8a3b898b391b3a0b390a3a0b140b1b031))).map Grid.toRows)
private def box22008_8_gram13_run0 : Option (Grid 12) := box22008_8_gram13_run0Rows.map Grid.ofRows
private theorem box22008_8_gram13_run0_eq : (box22008_8_gram12_left.bind (run row22008Orientation.signs 18 0xa194a164a9b3918361b094a0b690a6909460a9b8a3b898b391b3a0b390a3a0b140b1b031)) = box22008_8_gram13_run0 := by decide +kernel

private theorem box22008_8_gram13_run : box22008_8_gram12_left.bind (run row22008Orientation.signs 18 0xa194a164a9b3918361b094a0b690a6909460a9b8a3b898b391b3a0b390a3a0b140b1b031) = box22008_8_gram13_run0 :=
  box22008_8_gram13_run0_eq

def box22008_8_gram13 : Tree 12 := .close 18 0xa194a164a9b3918361b094a0b690a6909460a9b8a3b898b391b3a0b390a3a0b140b1b031
private theorem box22008_8_gram13_checked : box22008_8_gram13.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box22008_8_gram13_run (by decide +kernel)

private def box22008_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram12_right.bind (run row22008Orientation.signs 21 0xa49343a243b1432143b0b4a094a0b490946021303210a9b8a3b821a498b3a1b3a0b390a3a0b140b1b031))).map Grid.toRows)
private def box22008_8_gram14_run0 : Option (Grid 12) := box22008_8_gram14_run0Rows.map Grid.ofRows
private theorem box22008_8_gram14_run0_eq : (box22008_8_gram12_right.bind (run row22008Orientation.signs 21 0xa49343a243b1432143b0b4a094a0b490946021303210a9b8a3b821a498b3a1b3a0b390a3a0b140b1b031)) = box22008_8_gram14_run0 := by decide +kernel

private theorem box22008_8_gram14_run : box22008_8_gram12_right.bind (run row22008Orientation.signs 21 0xa49343a243b1432143b0b4a094a0b490946021303210a9b8a3b821a498b3a1b3a0b390a3a0b140b1b031) = box22008_8_gram14_run0 :=
  box22008_8_gram14_run0_eq

def box22008_8_gram14 : Tree 12 := .close 21 0xa49343a243b1432143b0b4a094a0b490946021303210a9b8a3b821a498b3a1b3a0b390a3a0b140b1b031
private theorem box22008_8_gram14_checked : box22008_8_gram14.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box22008_8_gram14_run (by decide +kernel)

def box22008_8_gram12 : Tree 12 := .split 10 0xa1b4b4a1a051a2b5a1b4a5b1b4a1a1b8a1b4b4a1 3 11 (-142283744244512) box22008_8_gram13 box22008_8_gram14
private theorem box22008_8_gram12_checked : box22008_8_gram12.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box22008_8_gram12_run box22008_8_gram12_left_eq box22008_8_gram12_right_eq box22008_8_gram13_checked box22008_8_gram14_checked

def box22008_8_gram10 : Tree 12 := .split 5 0xa253a9b8a3b898b3b083 1 11 (35461209910729) box22008_8_gram11 box22008_8_gram12
private theorem box22008_8_gram10_checked : box22008_8_gram10.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box22008_8_gram10_run box22008_8_gram10_left_eq box22008_8_gram10_right_eq box22008_8_gram11_checked box22008_8_gram12_checked

def box22008_8_gram6 : Tree 12 := .split 5 0xa1b8a2b5a1b5a5b1b251 3 11 (-151650591940264) box22008_8_gram7 box22008_8_gram10
private theorem box22008_8_gram6_checked : box22008_8_gram6.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box22008_8_gram6_run box22008_8_gram6_left_eq box22008_8_gram6_right_eq box22008_8_gram7_checked box22008_8_gram10_checked

private def box22008_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram5_right.bind (run row22008Orientation.signs 3 0xa2b5a5b1b251))).map Grid.toRows)
private def box22008_8_gram15_run0 : Option (Grid 12) := box22008_8_gram15_run0Rows.map Grid.ofRows
private theorem box22008_8_gram15_run0_eq : (box22008_8_gram5_right.bind (run row22008Orientation.signs 3 0xa2b5a5b1b251)) = box22008_8_gram15_run0 := by decide +kernel

private theorem box22008_8_gram15_run : box22008_8_gram5_right.bind (run row22008Orientation.signs 3 0xa2b5a5b1b251) = box22008_8_gram15_run0 :=
  box22008_8_gram15_run0_eq

private def box22008_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_8_gram15_run0 0 0 3 11 (-151650591940264) false).map Grid.toRows)
private def box22008_8_gram15_left : Option (Grid 12) := box22008_8_gram15_leftRows.map Grid.ofRows
private theorem box22008_8_gram15_left_eq : splitChild? row22008Orientation.signs box22008_8_gram15_run0 0 0 3 11 (-151650591940264) false = box22008_8_gram15_left := by decide +kernel

private def box22008_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_8_gram15_run0 0 0 3 11 (-151650591940264) true).map Grid.toRows)
private def box22008_8_gram15_right : Option (Grid 12) := box22008_8_gram15_rightRows.map Grid.ofRows
private theorem box22008_8_gram15_right_eq : splitChild? row22008Orientation.signs box22008_8_gram15_run0 0 0 3 11 (-151650591940264) true = box22008_8_gram15_right := by decide +kernel

private def box22008_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram15_left.bind (run row22008Orientation.signs 29 0x91a4a164a69061909460a1b890a381939183a0834051543150314321502121303210a9b8a3b843b8a09898b391b3a0b380b3b083215353b1b031))).map Grid.toRows)
private def box22008_8_gram16_run0 : Option (Grid 12) := box22008_8_gram16_run0Rows.map Grid.ofRows
private theorem box22008_8_gram16_run0_eq : (box22008_8_gram15_left.bind (run row22008Orientation.signs 29 0x91a4a164a69061909460a1b890a381939183a0834051543150314321502121303210a9b8a3b843b8a09898b391b3a0b380b3b083215353b1b031)) = box22008_8_gram16_run0 := by decide +kernel

private theorem box22008_8_gram16_run : box22008_8_gram15_left.bind (run row22008Orientation.signs 29 0x91a4a164a69061909460a1b890a381939183a0834051543150314321502121303210a9b8a3b843b8a09898b391b3a0b380b3b083215353b1b031) = box22008_8_gram16_run0 :=
  box22008_8_gram16_run0_eq

def box22008_8_gram16 : Tree 12 := .close 29 0x91a4a164a69061909460a1b890a381939183a0834051543150314321502121303210a9b8a3b843b8a09898b391b3a0b380b3b083215353b1b031
private theorem box22008_8_gram16_checked : box22008_8_gram16.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box22008_8_gram16_run (by decide +kernel)

private def box22008_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram15_right.bind (run row22008Orientation.signs 4 0x98a3a3b898b3b083))).map Grid.toRows)
private def box22008_8_gram17_run0 : Option (Grid 12) := box22008_8_gram17_run0Rows.map Grid.ofRows
private theorem box22008_8_gram17_run0_eq : (box22008_8_gram15_right.bind (run row22008Orientation.signs 4 0x98a3a3b898b3b083)) = box22008_8_gram17_run0 := by decide +kernel

private theorem box22008_8_gram17_run : box22008_8_gram15_right.bind (run row22008Orientation.signs 4 0x98a3a3b898b3b083) = box22008_8_gram17_run0 :=
  box22008_8_gram17_run0_eq

private def box22008_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_8_gram17_run0 0 0 1 11 (57572192003688) false).map Grid.toRows)
private def box22008_8_gram17_left : Option (Grid 12) := box22008_8_gram17_leftRows.map Grid.ofRows
private theorem box22008_8_gram17_left_eq : splitChild? row22008Orientation.signs box22008_8_gram17_run0 0 0 1 11 (57572192003688) false = box22008_8_gram17_left := by decide +kernel

private def box22008_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_8_gram17_run0 0 0 1 11 (57572192003688) true).map Grid.toRows)
private def box22008_8_gram17_right : Option (Grid 12) := box22008_8_gram17_rightRows.map Grid.ofRows
private theorem box22008_8_gram17_right_eq : splitChild? row22008Orientation.signs box22008_8_gram17_run0 0 0 1 11 (57572192003688) true = box22008_8_gram17_right := by decide +kernel

private def box22008_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram17_left.bind (run row22008Orientation.signs 3 0xa5b180b1b031))).map Grid.toRows)
private def box22008_8_gram18_run0 : Option (Grid 12) := box22008_8_gram18_run0Rows.map Grid.ofRows
private theorem box22008_8_gram18_run0_eq : (box22008_8_gram17_left.bind (run row22008Orientation.signs 3 0xa5b180b1b031)) = box22008_8_gram18_run0 := by decide +kernel

private theorem box22008_8_gram18_run : box22008_8_gram17_left.bind (run row22008Orientation.signs 3 0xa5b180b1b031) = box22008_8_gram18_run0 :=
  box22008_8_gram18_run0_eq

private def box22008_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_8_gram18_run0 0 0 3 11 (-142283744244512) false).map Grid.toRows)
private def box22008_8_gram18_left : Option (Grid 12) := box22008_8_gram18_leftRows.map Grid.ofRows
private theorem box22008_8_gram18_left_eq : splitChild? row22008Orientation.signs box22008_8_gram18_run0 0 0 3 11 (-142283744244512) false = box22008_8_gram18_left := by decide +kernel

private def box22008_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_8_gram18_run0 0 0 3 11 (-142283744244512) true).map Grid.toRows)
private def box22008_8_gram18_right : Option (Grid 12) := box22008_8_gram18_rightRows.map Grid.ofRows
private theorem box22008_8_gram18_right_eq : splitChild? row22008Orientation.signs box22008_8_gram18_run0 0 0 3 11 (-142283744244512) true = box22008_8_gram18_right := by decide +kernel

private def box22008_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram18_left.bind (run row22008Orientation.signs 17 0xa16461b0b690a690a1b8a094a9b3a0b3a08390839460a3b880b3b083908380b1b031))).map Grid.toRows)
private def box22008_8_gram19_run0 : Option (Grid 12) := box22008_8_gram19_run0Rows.map Grid.ofRows
private theorem box22008_8_gram19_run0_eq : (box22008_8_gram18_left.bind (run row22008Orientation.signs 17 0xa16461b0b690a690a1b8a094a9b3a0b3a08390839460a3b880b3b083908380b1b031)) = box22008_8_gram19_run0 := by decide +kernel

private theorem box22008_8_gram19_run : box22008_8_gram18_left.bind (run row22008Orientation.signs 17 0xa16461b0b690a690a1b8a094a9b3a0b3a08390839460a3b880b3b083908380b1b031) = box22008_8_gram19_run0 :=
  box22008_8_gram19_run0_eq

def box22008_8_gram19 : Tree 12 := .close 17 0xa16461b0b690a690a1b8a094a9b3a0b3a08390839460a3b880b3b083908380b1b031
private theorem box22008_8_gram19_checked : box22008_8_gram19.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_gram18_left = true :=
  Tree.checkToFrom_close_eq box22008_8_gram19_run (by decide +kernel)

private def box22008_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram18_right.bind (run row22008Orientation.signs 25 0xa943439143a991a4a16461b094a0b690a6909460a083908343a2a1b8a9b3a0b380b381939183a253b031a3b898b391b3b083))).map Grid.toRows)
private def box22008_8_gram20_run0 : Option (Grid 12) := box22008_8_gram20_run0Rows.map Grid.ofRows
private theorem box22008_8_gram20_run0_eq : (box22008_8_gram18_right.bind (run row22008Orientation.signs 25 0xa943439143a991a4a16461b094a0b690a6909460a083908343a2a1b8a9b3a0b380b381939183a253b031a3b898b391b3b083)) = box22008_8_gram20_run0 := by decide +kernel

private theorem box22008_8_gram20_run : box22008_8_gram18_right.bind (run row22008Orientation.signs 25 0xa943439143a991a4a16461b094a0b690a6909460a083908343a2a1b8a9b3a0b380b381939183a253b031a3b898b391b3b083) = box22008_8_gram20_run0 :=
  box22008_8_gram20_run0_eq

def box22008_8_gram20 : Tree 12 := .close 25 0xa943439143a991a4a16461b094a0b690a6909460a083908343a2a1b8a9b3a0b380b381939183a253b031a3b898b391b3b083
private theorem box22008_8_gram20_checked : box22008_8_gram20.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_gram18_right = true :=
  Tree.checkToFrom_close_eq box22008_8_gram20_run (by decide +kernel)

def box22008_8_gram18 : Tree 12 := .split 3 0xa5b180b1b031 3 11 (-142283744244512) box22008_8_gram19 box22008_8_gram20
private theorem box22008_8_gram18_checked : box22008_8_gram18.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_gram17_left = true :=
  Tree.checkToFrom_split_eq box22008_8_gram18_run box22008_8_gram18_left_eq box22008_8_gram18_right_eq box22008_8_gram19_checked box22008_8_gram20_checked

private def box22008_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram17_right.bind (run row22008Orientation.signs 9 0xb4a19460a1b88193908391b380b380b1b031))).map Grid.toRows)
private def box22008_8_gram21_run0 : Option (Grid 12) := box22008_8_gram21_run0Rows.map Grid.ofRows
private theorem box22008_8_gram21_run0_eq : (box22008_8_gram17_right.bind (run row22008Orientation.signs 9 0xb4a19460a1b88193908391b380b380b1b031)) = box22008_8_gram21_run0 := by decide +kernel

private theorem box22008_8_gram21_run : box22008_8_gram17_right.bind (run row22008Orientation.signs 9 0xb4a19460a1b88193908391b380b380b1b031) = box22008_8_gram21_run0 :=
  box22008_8_gram21_run0_eq

private def box22008_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_8_gram21_run0 0 0 3 11 (-142283744244512) false).map Grid.toRows)
private def box22008_8_gram21_left : Option (Grid 12) := box22008_8_gram21_leftRows.map Grid.ofRows
private theorem box22008_8_gram21_left_eq : splitChild? row22008Orientation.signs box22008_8_gram21_run0 0 0 3 11 (-142283744244512) false = box22008_8_gram21_left := by decide +kernel

private def box22008_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_8_gram21_run0 0 0 3 11 (-142283744244512) true).map Grid.toRows)
private def box22008_8_gram21_right : Option (Grid 12) := box22008_8_gram21_rightRows.map Grid.ofRows
private theorem box22008_8_gram21_right_eq : splitChild? row22008Orientation.signs box22008_8_gram21_run0 0 0 3 11 (-142283744244512) true = box22008_8_gram21_right := by decide +kernel

private def box22008_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram21_left.bind (run row22008Orientation.signs 24 0x906494a390a3a04343b140b1432143b0b4a094a0b490946021303210a9b8a3b8a0b3b083a0839083215353b180b1b031))).map Grid.toRows)
private def box22008_8_gram22_run0 : Option (Grid 12) := box22008_8_gram22_run0Rows.map Grid.ofRows
private theorem box22008_8_gram22_run0_eq : (box22008_8_gram21_left.bind (run row22008Orientation.signs 24 0x906494a390a3a04343b140b1432143b0b4a094a0b490946021303210a9b8a3b8a0b3b083a0839083215353b180b1b031)) = box22008_8_gram22_run0 := by decide +kernel

private theorem box22008_8_gram22_run : box22008_8_gram21_left.bind (run row22008Orientation.signs 24 0x906494a390a3a04343b140b1432143b0b4a094a0b490946021303210a9b8a3b8a0b3b083a0839083215353b180b1b031) = box22008_8_gram22_run0 :=
  box22008_8_gram22_run0_eq

def box22008_8_gram22 : Tree 12 := .close 24 0x906494a390a3a04343b140b1432143b0b4a094a0b490946021303210a9b8a3b8a0b3b083a0839083215353b180b1b031
private theorem box22008_8_gram22_checked : box22008_8_gram22.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_gram21_left = true :=
  Tree.checkToFrom_close_eq box22008_8_gram22_run (by decide +kernel)

private def box22008_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram21_right.bind (run row22008Orientation.signs 22 0xa19494a09460a1b8a094a9b3a0b381939183a083908340b1b4a0b490a3b8a098a9b398b391b3a0b380b3b083))).map Grid.toRows)
private def box22008_8_gram23_run0 : Option (Grid 12) := box22008_8_gram23_run0Rows.map Grid.ofRows
private theorem box22008_8_gram23_run0_eq : (box22008_8_gram21_right.bind (run row22008Orientation.signs 22 0xa19494a09460a1b8a094a9b3a0b381939183a083908340b1b4a0b490a3b8a098a9b398b391b3a0b380b3b083)) = box22008_8_gram23_run0 := by decide +kernel

private theorem box22008_8_gram23_run : box22008_8_gram21_right.bind (run row22008Orientation.signs 22 0xa19494a09460a1b8a094a9b3a0b381939183a083908340b1b4a0b490a3b8a098a9b398b391b3a0b380b3b083) = box22008_8_gram23_run0 :=
  box22008_8_gram23_run0_eq

def box22008_8_gram23 : Tree 12 := .close 22 0xa19494a09460a1b8a094a9b3a0b381939183a083908340b1b4a0b490a3b8a098a9b398b391b3a0b380b3b083
private theorem box22008_8_gram23_checked : box22008_8_gram23.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_gram21_right = true :=
  Tree.checkToFrom_close_eq box22008_8_gram23_run (by decide +kernel)

def box22008_8_gram21 : Tree 12 := .split 9 0xb4a19460a1b88193908391b380b380b1b031 3 11 (-142283744244512) box22008_8_gram22 box22008_8_gram23
private theorem box22008_8_gram21_checked : box22008_8_gram21.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_gram17_right = true :=
  Tree.checkToFrom_split_eq box22008_8_gram21_run box22008_8_gram21_left_eq box22008_8_gram21_right_eq box22008_8_gram22_checked box22008_8_gram23_checked

def box22008_8_gram17 : Tree 12 := .split 4 0x98a3a3b898b3b083 1 11 (57572192003688) box22008_8_gram18 box22008_8_gram21
private theorem box22008_8_gram17_checked : box22008_8_gram17.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_gram15_right = true :=
  Tree.checkToFrom_split_eq box22008_8_gram17_run box22008_8_gram17_left_eq box22008_8_gram17_right_eq box22008_8_gram18_checked box22008_8_gram21_checked

def box22008_8_gram15 : Tree 12 := .split 3 0xa2b5a5b1b251 3 11 (-151650591940264) box22008_8_gram16 box22008_8_gram17
private theorem box22008_8_gram15_checked : box22008_8_gram15.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box22008_8_gram15_run box22008_8_gram15_left_eq box22008_8_gram15_right_eq box22008_8_gram16_checked box22008_8_gram17_checked

def box22008_8_gram5 : Tree 12 := .split 2 0x98a3a3b8 1 11 (46516700957209) box22008_8_gram6 box22008_8_gram15
private theorem box22008_8_gram5_checked : box22008_8_gram5.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box22008_8_gram5_run box22008_8_gram5_left_eq box22008_8_gram5_right_eq box22008_8_gram6_checked box22008_8_gram15_checked

def box22008_8_gram3 : Tree 12 := .split 1 0xa1b8 3 11 (-170384287331767) box22008_8_gram4 box22008_8_gram5
private theorem box22008_8_gram3_checked : box22008_8_gram3.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box22008_8_gram3_run box22008_8_gram3_left_eq box22008_8_gram3_right_eq box22008_8_gram4_checked box22008_8_gram5_checked

private def box22008_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram2_right.bind (run row22008Orientation.signs 1 0x71b5))).map Grid.toRows)
private def box22008_8_gram24_run0 : Option (Grid 12) := box22008_8_gram24_run0Rows.map Grid.ofRows
private theorem box22008_8_gram24_run0_eq : (box22008_8_gram2_right.bind (run row22008Orientation.signs 1 0x71b5)) = box22008_8_gram24_run0 := by decide +kernel

private theorem box22008_8_gram24_run : box22008_8_gram2_right.bind (run row22008Orientation.signs 1 0x71b5) = box22008_8_gram24_run0 :=
  box22008_8_gram24_run0_eq

private def box22008_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_8_gram24_run0 0 0 3 11 (-161593710431376) false).map Grid.toRows)
private def box22008_8_gram24_left : Option (Grid 12) := box22008_8_gram24_leftRows.map Grid.ofRows
private theorem box22008_8_gram24_left_eq : splitChild? row22008Orientation.signs box22008_8_gram24_run0 0 0 3 11 (-161593710431376) false = box22008_8_gram24_left := by decide +kernel

private def box22008_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_8_gram24_run0 0 0 3 11 (-161593710431376) true).map Grid.toRows)
private def box22008_8_gram24_right : Option (Grid 12) := box22008_8_gram24_rightRows.map Grid.ofRows
private theorem box22008_8_gram24_right_eq : splitChild? row22008Orientation.signs box22008_8_gram24_run0 0 0 3 11 (-161593710431376) true = box22008_8_gram24_right := by decide +kernel

private def box22008_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram24_left.bind (run row22008Orientation.signs 1 0xb031))).map Grid.toRows)
private def box22008_8_gram25_run0 : Option (Grid 12) := box22008_8_gram25_run0Rows.map Grid.ofRows
private theorem box22008_8_gram25_run0_eq : (box22008_8_gram24_left.bind (run row22008Orientation.signs 1 0xb031)) = box22008_8_gram25_run0 := by decide +kernel

private theorem box22008_8_gram25_run : box22008_8_gram24_left.bind (run row22008Orientation.signs 1 0xb031) = box22008_8_gram25_run0 :=
  box22008_8_gram25_run0_eq

def box22008_8_gram25 : Tree 12 := .close 1 0xb031
private theorem box22008_8_gram25_checked : box22008_8_gram25.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_gram24_left = true :=
  Tree.checkToFrom_close_eq box22008_8_gram25_run (by decide +kernel)

private def box22008_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram24_right.bind (run row22008Orientation.signs 32 0x86428432826182414231432186402130321084ba43b8b4a82196618492a3a25384914091b490946086402130321084bab4a8a273a2538491409194818271b49094602130321084baa7b8b4a8867521b373b14091b7816581b490946084bab27671b386914091b031b690b49061909460a783b1839183908373b1b0318031a9b898a3b19381939183b083809173b9a3b898b3a5b391b3))).map Grid.toRows)
private def box22008_8_gram26_run0 : Option (Grid 12) := box22008_8_gram26_run0Rows.map Grid.ofRows
private theorem box22008_8_gram26_run0_eq : (box22008_8_gram24_right.bind (run row22008Orientation.signs 32 0x86428432826182414231432186402130321084ba43b8b4a82196618492a3a25384914091b490946086402130321084bab4a8a273a2538491409194818271b49094602130321084baa7b8b4a8867521b373b14091b7816581b490946084bab27671b386914091b031b690b49061909460a783b1839183908373b1b0318031a9b898a3b19381939183b083809173b9a3b898b3a5b391b3)) = box22008_8_gram26_run0 := by decide +kernel

private def box22008_8_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram26_run0.bind (run row22008Orientation.signs 32 0x86428432826182414231432186402130321084ba43b8b4a82196618492a3a25384914091b490946086402130321084bab4a8a273a2538491409194818271b49094602130321084baa7b8b4a8867521b373b14091b781))).map Grid.toRows)
private def box22008_8_gram26_run32 : Option (Grid 12) := box22008_8_gram26_run32Rows.map Grid.ofRows
private theorem box22008_8_gram26_run32_eq : (box22008_8_gram26_run0.bind (run row22008Orientation.signs 32 0x86428432826182414231432186402130321084ba43b8b4a82196618492a3a25384914091b490946086402130321084bab4a8a273a2538491409194818271b49094602130321084baa7b8b4a8867521b373b14091b781)) = box22008_8_gram26_run32 := by decide +kernel

private def box22008_8_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram26_run32.bind (run row22008Orientation.signs 11 0x86428432826182414231432186402130321084ba43b8))).map Grid.toRows)
private def box22008_8_gram26_run64 : Option (Grid 12) := box22008_8_gram26_run64Rows.map Grid.ofRows
private theorem box22008_8_gram26_run64_eq : (box22008_8_gram26_run32.bind (run row22008Orientation.signs 11 0x86428432826182414231432186402130321084ba43b8)) = box22008_8_gram26_run64 := by decide +kernel

private theorem box22008_8_gram26_run : box22008_8_gram24_right.bind (run row22008Orientation.signs 75 0x86428432826182414231432186402130321084ba43b8b4a82196618492a3a25384914091b490946086402130321084bab4a8a273a2538491409194818271b49094602130321084baa7b8b4a8867521b373b14091b7816581b490946084bab27671b386914091b031b690b49061909460a783b1839183908373b1b0318031a9b898a3b19381939183b083809173b9a3b898b3a5b391b3) = box22008_8_gram26_run64 :=
  run_from_eq row22008Orientation.signs 32 43 0x86428432826182414231432186402130321084ba43b8b4a82196618492a3a25384914091b490946086402130321084bab4a8a273a2538491409194818271b49094602130321084baa7b8b4a8867521b373b14091b7816581b490946084bab27671b386914091b031b690b49061909460a783b1839183908373b1b0318031a9b898a3b19381939183b083809173b9a3b898b3a5b391b3 box22008_8_gram26_run0_eq (run_from_eq row22008Orientation.signs 32 11 0x86428432826182414231432186402130321084ba43b8b4a82196618492a3a25384914091b490946086402130321084bab4a8a273a2538491409194818271b49094602130321084baa7b8b4a8867521b373b14091b781 box22008_8_gram26_run32_eq (box22008_8_gram26_run64_eq))

def box22008_8_gram26 : Tree 12 := .close 75 0x86428432826182414231432186402130321084ba43b8b4a82196618492a3a25384914091b490946086402130321084bab4a8a273a2538491409194818271b49094602130321084baa7b8b4a8867521b373b14091b7816581b490946084bab27671b386914091b031b690b49061909460a783b1839183908373b1b0318031a9b898a3b19381939183b083809173b9a3b898b3a5b391b3
private theorem box22008_8_gram26_checked : box22008_8_gram26.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_gram24_right = true :=
  Tree.checkToFrom_close_eq box22008_8_gram26_run (by decide +kernel)

def box22008_8_gram24 : Tree 12 := .split 1 0x71b5 3 11 (-161593710431376) box22008_8_gram25 box22008_8_gram26
private theorem box22008_8_gram24_checked : box22008_8_gram24.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box22008_8_gram24_run box22008_8_gram24_left_eq box22008_8_gram24_right_eq box22008_8_gram25_checked box22008_8_gram26_checked

def box22008_8_gram2 : Tree 12 := .split 0 0x0 1 11 (68627683050168) box22008_8_gram3 box22008_8_gram24
private theorem box22008_8_gram2_checked : box22008_8_gram2.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box22008_8_gram2_run box22008_8_gram2_left_eq box22008_8_gram2_right_eq box22008_8_gram3_checked box22008_8_gram24_checked

private def box22008_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram1_right.bind (run row22008Orientation.signs 1 0x73b8))).map Grid.toRows)
private def box22008_8_gram27_run0 : Option (Grid 12) := box22008_8_gram27_run0Rows.map Grid.ofRows
private theorem box22008_8_gram27_run0_eq : (box22008_8_gram1_right.bind (run row22008Orientation.signs 1 0x73b8)) = box22008_8_gram27_run0 := by decide +kernel

private theorem box22008_8_gram27_run : box22008_8_gram1_right.bind (run row22008Orientation.signs 1 0x73b8) = box22008_8_gram27_run0 :=
  box22008_8_gram27_run0_eq

private def box22008_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_8_gram27_run0 0 0 1 11 (69685450903131) false).map Grid.toRows)
private def box22008_8_gram27_left : Option (Grid 12) := box22008_8_gram27_leftRows.map Grid.ofRows
private theorem box22008_8_gram27_left_eq : splitChild? row22008Orientation.signs box22008_8_gram27_run0 0 0 1 11 (69685450903131) false = box22008_8_gram27_left := by decide +kernel

private def box22008_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_8_gram27_run0 0 0 1 11 (69685450903131) true).map Grid.toRows)
private def box22008_8_gram27_right : Option (Grid 12) := box22008_8_gram27_rightRows.map Grid.ofRows
private theorem box22008_8_gram27_right_eq : splitChild? row22008Orientation.signs box22008_8_gram27_run0 0 0 1 11 (69685450903131) true = box22008_8_gram27_right := by decide +kernel

private theorem box22008_8_gram28_run : box22008_8_gram27_left.bind (run row22008Orientation.signs 0 0x0) = box22008_8_gram27_left :=
  run_from_zero row22008Orientation.signs 0 box22008_8_gram27_left

private def box22008_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_8_gram27_left 0 0 3 11 (-97879716184334) false).map Grid.toRows)
private def box22008_8_gram28_left : Option (Grid 12) := box22008_8_gram28_leftRows.map Grid.ofRows
private theorem box22008_8_gram28_left_eq : splitChild? row22008Orientation.signs box22008_8_gram27_left 0 0 3 11 (-97879716184334) false = box22008_8_gram28_left := by decide +kernel

private def box22008_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_8_gram27_left 0 0 3 11 (-97879716184334) true).map Grid.toRows)
private def box22008_8_gram28_right : Option (Grid 12) := box22008_8_gram28_rightRows.map Grid.ofRows
private theorem box22008_8_gram28_right_eq : splitChild? row22008Orientation.signs box22008_8_gram27_left 0 0 3 11 (-97879716184334) true = box22008_8_gram28_right := by decide +kernel

private def box22008_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram28_left.bind (run row22008Orientation.signs 3 0xa3b898b3b083))).map Grid.toRows)
private def box22008_8_gram29_run0 : Option (Grid 12) := box22008_8_gram29_run0Rows.map Grid.ofRows
private theorem box22008_8_gram29_run0_eq : (box22008_8_gram28_left.bind (run row22008Orientation.signs 3 0xa3b898b3b083)) = box22008_8_gram29_run0 := by decide +kernel

private theorem box22008_8_gram29_run : box22008_8_gram28_left.bind (run row22008Orientation.signs 3 0xa3b898b3b083) = box22008_8_gram29_run0 :=
  box22008_8_gram29_run0_eq

private def box22008_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_8_gram29_run0 0 0 1 11 (47045584883690) false).map Grid.toRows)
private def box22008_8_gram29_left : Option (Grid 12) := box22008_8_gram29_leftRows.map Grid.ofRows
private theorem box22008_8_gram29_left_eq : splitChild? row22008Orientation.signs box22008_8_gram29_run0 0 0 1 11 (47045584883690) false = box22008_8_gram29_left := by decide +kernel

private def box22008_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_8_gram29_run0 0 0 1 11 (47045584883690) true).map Grid.toRows)
private def box22008_8_gram29_right : Option (Grid 12) := box22008_8_gram29_rightRows.map Grid.ofRows
private theorem box22008_8_gram29_right_eq : splitChild? row22008Orientation.signs box22008_8_gram29_run0 0 0 1 11 (47045584883690) true = box22008_8_gram29_right := by decide +kernel

private def box22008_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram29_left.bind (run row22008Orientation.signs 7 0xa25391b8a2b5a1b5a5b154b1b251))).map Grid.toRows)
private def box22008_8_gram30_run0 : Option (Grid 12) := box22008_8_gram30_run0Rows.map Grid.ofRows
private theorem box22008_8_gram30_run0_eq : (box22008_8_gram29_left.bind (run row22008Orientation.signs 7 0xa25391b8a2b5a1b5a5b154b1b251)) = box22008_8_gram30_run0 := by decide +kernel

private theorem box22008_8_gram30_run : box22008_8_gram29_left.bind (run row22008Orientation.signs 7 0xa25391b8a2b5a1b5a5b154b1b251) = box22008_8_gram30_run0 :=
  box22008_8_gram30_run0_eq

private def box22008_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_8_gram30_run0 0 0 3 11 (-115398306366547) false).map Grid.toRows)
private def box22008_8_gram30_left : Option (Grid 12) := box22008_8_gram30_leftRows.map Grid.ofRows
private theorem box22008_8_gram30_left_eq : splitChild? row22008Orientation.signs box22008_8_gram30_run0 0 0 3 11 (-115398306366547) false = box22008_8_gram30_left := by decide +kernel

private def box22008_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_8_gram30_run0 0 0 3 11 (-115398306366547) true).map Grid.toRows)
private def box22008_8_gram30_right : Option (Grid 12) := box22008_8_gram30_rightRows.map Grid.ofRows
private theorem box22008_8_gram30_right_eq : splitChild? row22008Orientation.signs box22008_8_gram30_run0 0 0 3 11 (-115398306366547) true = box22008_8_gram30_right := by decide +kernel

private def box22008_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram30_left.bind (run row22008Orientation.signs 21 0x943143a994a343a2439194a0946091b39083a253a5b1a0518051a9b8a3b8a1b891b898b381b3a0b3b031))).map Grid.toRows)
private def box22008_8_gram31_run0 : Option (Grid 12) := box22008_8_gram31_run0Rows.map Grid.ofRows
private theorem box22008_8_gram31_run0_eq : (box22008_8_gram30_left.bind (run row22008Orientation.signs 21 0x943143a994a343a2439194a0946091b39083a253a5b1a0518051a9b8a3b8a1b891b898b381b3a0b3b031)) = box22008_8_gram31_run0 := by decide +kernel

private theorem box22008_8_gram31_run : box22008_8_gram30_left.bind (run row22008Orientation.signs 21 0x943143a994a343a2439194a0946091b39083a253a5b1a0518051a9b8a3b8a1b891b898b381b3a0b3b031) = box22008_8_gram31_run0 :=
  box22008_8_gram31_run0_eq

def box22008_8_gram31 : Tree 12 := .close 21 0x943143a994a343a2439194a0946091b39083a253a5b1a0518051a9b8a3b8a1b891b898b381b3a0b3b031
private theorem box22008_8_gram31_checked : box22008_8_gram31.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_gram30_left = true :=
  Tree.checkToFrom_close_eq box22008_8_gram31_run (by decide +kernel)

private def box22008_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram30_right.bind (run row22008Orientation.signs 17 0x54b3b4a354a343a2a5b143b1a2b1b4a154a14391b210a3b8a1b891b381b3b052b031))).map Grid.toRows)
private def box22008_8_gram32_run0 : Option (Grid 12) := box22008_8_gram32_run0Rows.map Grid.ofRows
private theorem box22008_8_gram32_run0_eq : (box22008_8_gram30_right.bind (run row22008Orientation.signs 17 0x54b3b4a354a343a2a5b143b1a2b1b4a154a14391b210a3b8a1b891b381b3b052b031)) = box22008_8_gram32_run0 := by decide +kernel

private theorem box22008_8_gram32_run : box22008_8_gram30_right.bind (run row22008Orientation.signs 17 0x54b3b4a354a343a2a5b143b1a2b1b4a154a14391b210a3b8a1b891b381b3b052b031) = box22008_8_gram32_run0 :=
  box22008_8_gram32_run0_eq

def box22008_8_gram32 : Tree 12 := .close 17 0x54b3b4a354a343a2a5b143b1a2b1b4a154a14391b210a3b8a1b891b381b3b052b031
private theorem box22008_8_gram32_checked : box22008_8_gram32.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_gram30_right = true :=
  Tree.checkToFrom_close_eq box22008_8_gram32_run (by decide +kernel)

def box22008_8_gram30 : Tree 12 := .split 7 0xa25391b8a2b5a1b5a5b154b1b251 3 11 (-115398306366547) box22008_8_gram31 box22008_8_gram32
private theorem box22008_8_gram30_checked : box22008_8_gram30.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_gram29_left = true :=
  Tree.checkToFrom_split_eq box22008_8_gram30_run box22008_8_gram30_left_eq box22008_8_gram30_right_eq box22008_8_gram31_checked box22008_8_gram32_checked

private def box22008_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram29_right.bind (run row22008Orientation.signs 1 0xb051))).map Grid.toRows)
private def box22008_8_gram33_run0 : Option (Grid 12) := box22008_8_gram33_run0Rows.map Grid.ofRows
private theorem box22008_8_gram33_run0_eq : (box22008_8_gram29_right.bind (run row22008Orientation.signs 1 0xb051)) = box22008_8_gram33_run0 := by decide +kernel

private theorem box22008_8_gram33_run : box22008_8_gram29_right.bind (run row22008Orientation.signs 1 0xb051) = box22008_8_gram33_run0 :=
  box22008_8_gram33_run0_eq

private def box22008_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_8_gram33_run0 0 0 3 11 (-115398306366547) false).map Grid.toRows)
private def box22008_8_gram33_left : Option (Grid 12) := box22008_8_gram33_leftRows.map Grid.ofRows
private theorem box22008_8_gram33_left_eq : splitChild? row22008Orientation.signs box22008_8_gram33_run0 0 0 3 11 (-115398306366547) false = box22008_8_gram33_left := by decide +kernel

private def box22008_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_8_gram33_run0 0 0 3 11 (-115398306366547) true).map Grid.toRows)
private def box22008_8_gram33_right : Option (Grid 12) := box22008_8_gram33_rightRows.map Grid.ofRows
private theorem box22008_8_gram33_right_eq : splitChild? row22008Orientation.signs box22008_8_gram33_run0 0 0 3 11 (-115398306366547) true = box22008_8_gram33_right := by decide +kernel

private def box22008_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram33_left.bind (run row22008Orientation.signs 4 0xa9b8a3b898b3b083))).map Grid.toRows)
private def box22008_8_gram34_run0 : Option (Grid 12) := box22008_8_gram34_run0Rows.map Grid.ofRows
private theorem box22008_8_gram34_run0_eq : (box22008_8_gram33_left.bind (run row22008Orientation.signs 4 0xa9b8a3b898b3b083)) = box22008_8_gram34_run0 := by decide +kernel

private theorem box22008_8_gram34_run : box22008_8_gram33_left.bind (run row22008Orientation.signs 4 0xa9b8a3b898b3b083) = box22008_8_gram34_run0 :=
  box22008_8_gram34_run0_eq

private def box22008_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_8_gram34_run0 0 0 1 11 (58365517893410) false).map Grid.toRows)
private def box22008_8_gram34_left : Option (Grid 12) := box22008_8_gram34_leftRows.map Grid.ofRows
private theorem box22008_8_gram34_left_eq : splitChild? row22008Orientation.signs box22008_8_gram34_run0 0 0 1 11 (58365517893410) false = box22008_8_gram34_left := by decide +kernel

private def box22008_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_8_gram34_run0 0 0 1 11 (58365517893410) true).map Grid.toRows)
private def box22008_8_gram34_right : Option (Grid 12) := box22008_8_gram34_rightRows.map Grid.ofRows
private theorem box22008_8_gram34_right_eq : splitChild? row22008Orientation.signs box22008_8_gram34_run0 0 0 1 11 (58365517893410) true = box22008_8_gram34_right := by decide +kernel

private def box22008_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram34_left.bind (run row22008Orientation.signs 24 0xb4a0b41040a9b1a4a164a0b3a193a0b140b191b061b0b4a094a0b690a690b4909460a1b8a0b3a083908380b1b051b031))).map Grid.toRows)
private def box22008_8_gram35_run0 : Option (Grid 12) := box22008_8_gram35_run0Rows.map Grid.ofRows
private theorem box22008_8_gram35_run0_eq : (box22008_8_gram34_left.bind (run row22008Orientation.signs 24 0xb4a0b41040a9b1a4a164a0b3a193a0b140b191b061b0b4a094a0b690a690b4909460a1b8a0b3a083908380b1b051b031)) = box22008_8_gram35_run0 := by decide +kernel

private theorem box22008_8_gram35_run : box22008_8_gram34_left.bind (run row22008Orientation.signs 24 0xb4a0b41040a9b1a4a164a0b3a193a0b140b191b061b0b4a094a0b690a690b4909460a1b8a0b3a083908380b1b051b031) = box22008_8_gram35_run0 :=
  box22008_8_gram35_run0_eq

def box22008_8_gram35 : Tree 12 := .close 24 0xb4a0b41040a9b1a4a164a0b3a193a0b140b191b061b0b4a094a0b690a690b4909460a1b8a0b3a083908380b1b051b031
private theorem box22008_8_gram35_checked : box22008_8_gram35.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_gram34_left = true :=
  Tree.checkToFrom_close_eq box22008_8_gram35_run (by decide +kernel)

private def box22008_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram34_right.bind (run row22008Orientation.signs 11 0xb4a884bab690b49094609083a1b880b3a08380b1b051))).map Grid.toRows)
private def box22008_8_gram36_run0 : Option (Grid 12) := box22008_8_gram36_run0Rows.map Grid.ofRows
private theorem box22008_8_gram36_run0_eq : (box22008_8_gram34_right.bind (run row22008Orientation.signs 11 0xb4a884bab690b49094609083a1b880b3a08380b1b051)) = box22008_8_gram36_run0 := by decide +kernel

private theorem box22008_8_gram36_run : box22008_8_gram34_right.bind (run row22008Orientation.signs 11 0xb4a884bab690b49094609083a1b880b3a08380b1b051) = box22008_8_gram36_run0 :=
  box22008_8_gram36_run0_eq

private def box22008_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_8_gram36_run0 0 0 3 11 (-124157601457654) false).map Grid.toRows)
private def box22008_8_gram36_left : Option (Grid 12) := box22008_8_gram36_leftRows.map Grid.ofRows
private theorem box22008_8_gram36_left_eq : splitChild? row22008Orientation.signs box22008_8_gram36_run0 0 0 3 11 (-124157601457654) false = box22008_8_gram36_left := by decide +kernel

private def box22008_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_8_gram36_run0 0 0 3 11 (-124157601457654) true).map Grid.toRows)
private def box22008_8_gram36_right : Option (Grid 12) := box22008_8_gram36_rightRows.map Grid.ofRows
private theorem box22008_8_gram36_right_eq : splitChild? row22008Orientation.signs box22008_8_gram36_run0 0 0 3 11 (-124157601457654) true = box22008_8_gram36_right := by decide +kernel

private def box22008_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram36_left.bind (run row22008Orientation.signs 14 0x91a4a194a164918361b094a0a690a9b8a09898b391b3a0b380b3b083))).map Grid.toRows)
private def box22008_8_gram37_run0 : Option (Grid 12) := box22008_8_gram37_run0Rows.map Grid.ofRows
private theorem box22008_8_gram37_run0_eq : (box22008_8_gram36_left.bind (run row22008Orientation.signs 14 0x91a4a194a164918361b094a0a690a9b8a09898b391b3a0b380b3b083)) = box22008_8_gram37_run0 := by decide +kernel

private theorem box22008_8_gram37_run : box22008_8_gram36_left.bind (run row22008Orientation.signs 14 0x91a4a194a164918361b094a0a690a9b8a09898b391b3a0b380b3b083) = box22008_8_gram37_run0 :=
  box22008_8_gram37_run0_eq

def box22008_8_gram37 : Tree 12 := .close 14 0x91a4a194a164918361b094a0a690a9b8a09898b391b3a0b380b3b083
private theorem box22008_8_gram37_checked : box22008_8_gram37.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_gram36_left = true :=
  Tree.checkToFrom_close_eq box22008_8_gram37_run (by decide +kernel)

private def box22008_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram36_right.bind (run row22008Orientation.signs 5 0x90a4a9b3a0b340b1b031))).map Grid.toRows)
private def box22008_8_gram38_run0 : Option (Grid 12) := box22008_8_gram38_run0Rows.map Grid.ofRows
private theorem box22008_8_gram38_run0_eq : (box22008_8_gram36_right.bind (run row22008Orientation.signs 5 0x90a4a9b3a0b340b1b031)) = box22008_8_gram38_run0 := by decide +kernel

private theorem box22008_8_gram38_run : box22008_8_gram36_right.bind (run row22008Orientation.signs 5 0x90a4a9b3a0b340b1b031) = box22008_8_gram38_run0 :=
  box22008_8_gram38_run0_eq

def box22008_8_gram38 : Tree 12 := .close 5 0x90a4a9b3a0b340b1b031
private theorem box22008_8_gram38_checked : box22008_8_gram38.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_gram36_right = true :=
  Tree.checkToFrom_close_eq box22008_8_gram38_run (by decide +kernel)

def box22008_8_gram36 : Tree 12 := .split 11 0xb4a884bab690b49094609083a1b880b3a08380b1b051 3 11 (-124157601457654) box22008_8_gram37 box22008_8_gram38
private theorem box22008_8_gram36_checked : box22008_8_gram36.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_gram34_right = true :=
  Tree.checkToFrom_split_eq box22008_8_gram36_run box22008_8_gram36_left_eq box22008_8_gram36_right_eq box22008_8_gram37_checked box22008_8_gram38_checked

def box22008_8_gram34 : Tree 12 := .split 4 0xa9b8a3b898b3b083 1 11 (58365517893410) box22008_8_gram35 box22008_8_gram36
private theorem box22008_8_gram34_checked : box22008_8_gram34.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_gram33_left = true :=
  Tree.checkToFrom_split_eq box22008_8_gram34_run box22008_8_gram34_left_eq box22008_8_gram34_right_eq box22008_8_gram35_checked box22008_8_gram36_checked

private def box22008_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram33_right.bind (run row22008Orientation.signs 19 0x5042543243b140b1b4a154a14391a1b5a5b3a1b391b3a19350b1508191b0a3b881b380b3b031))).map Grid.toRows)
private def box22008_8_gram39_run0 : Option (Grid 12) := box22008_8_gram39_run0Rows.map Grid.ofRows
private theorem box22008_8_gram39_run0_eq : (box22008_8_gram33_right.bind (run row22008Orientation.signs 19 0x5042543243b140b1b4a154a14391a1b5a5b3a1b391b3a19350b1508191b0a3b881b380b3b031)) = box22008_8_gram39_run0 := by decide +kernel

private theorem box22008_8_gram39_run : box22008_8_gram33_right.bind (run row22008Orientation.signs 19 0x5042543243b140b1b4a154a14391a1b5a5b3a1b391b3a19350b1508191b0a3b881b380b3b031) = box22008_8_gram39_run0 :=
  box22008_8_gram39_run0_eq

def box22008_8_gram39 : Tree 12 := .close 19 0x5042543243b140b1b4a154a14391a1b5a5b3a1b391b3a19350b1508191b0a3b881b380b3b031
private theorem box22008_8_gram39_checked : box22008_8_gram39.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_gram33_right = true :=
  Tree.checkToFrom_close_eq box22008_8_gram39_run (by decide +kernel)

def box22008_8_gram33 : Tree 12 := .split 1 0xb051 3 11 (-115398306366547) box22008_8_gram34 box22008_8_gram39
private theorem box22008_8_gram33_checked : box22008_8_gram33.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_gram29_right = true :=
  Tree.checkToFrom_split_eq box22008_8_gram33_run box22008_8_gram33_left_eq box22008_8_gram33_right_eq box22008_8_gram34_checked box22008_8_gram39_checked

def box22008_8_gram29 : Tree 12 := .split 3 0xa3b898b3b083 1 11 (47045584883690) box22008_8_gram30 box22008_8_gram33
private theorem box22008_8_gram29_checked : box22008_8_gram29.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_gram28_left = true :=
  Tree.checkToFrom_split_eq box22008_8_gram29_run box22008_8_gram29_left_eq box22008_8_gram29_right_eq box22008_8_gram30_checked box22008_8_gram33_checked

private def box22008_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram28_right.bind (run row22008Orientation.signs 3 0x73b5b37575b3))).map Grid.toRows)
private def box22008_8_gram40_run0 : Option (Grid 12) := box22008_8_gram40_run0Rows.map Grid.ofRows
private theorem box22008_8_gram40_run0_eq : (box22008_8_gram28_right.bind (run row22008Orientation.signs 3 0x73b5b37575b3)) = box22008_8_gram40_run0 := by decide +kernel

private theorem box22008_8_gram40_run : box22008_8_gram28_right.bind (run row22008Orientation.signs 3 0x73b5b37575b3) = box22008_8_gram40_run0 :=
  box22008_8_gram40_run0_eq

def box22008_8_gram40 : Tree 12 := .close 3 0x73b5b37575b3
private theorem box22008_8_gram40_checked : box22008_8_gram40.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_gram28_right = true :=
  Tree.checkToFrom_close_eq box22008_8_gram40_run (by decide +kernel)

def box22008_8_gram28 : Tree 12 := .split 0 0x0 3 11 (-97879716184334) box22008_8_gram29 box22008_8_gram40
private theorem box22008_8_gram28_checked : box22008_8_gram28.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_gram27_left = true :=
  Tree.checkToFrom_split_eq box22008_8_gram28_run box22008_8_gram28_left_eq box22008_8_gram28_right_eq box22008_8_gram29_checked box22008_8_gram40_checked

private def box22008_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram27_right.bind (run row22008Orientation.signs 2 0x71b871b5))).map Grid.toRows)
private def box22008_8_gram41_run0 : Option (Grid 12) := box22008_8_gram41_run0Rows.map Grid.ofRows
private theorem box22008_8_gram41_run0_eq : (box22008_8_gram27_right.bind (run row22008Orientation.signs 2 0x71b871b5)) = box22008_8_gram41_run0 := by decide +kernel

private theorem box22008_8_gram41_run : box22008_8_gram27_right.bind (run row22008Orientation.signs 2 0x71b871b5) = box22008_8_gram41_run0 :=
  box22008_8_gram41_run0_eq

private def box22008_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_8_gram41_run0 0 0 3 11 (-97921518767723) false).map Grid.toRows)
private def box22008_8_gram41_left : Option (Grid 12) := box22008_8_gram41_leftRows.map Grid.ofRows
private theorem box22008_8_gram41_left_eq : splitChild? row22008Orientation.signs box22008_8_gram41_run0 0 0 3 11 (-97921518767723) false = box22008_8_gram41_left := by decide +kernel

private def box22008_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_8_gram41_run0 0 0 3 11 (-97921518767723) true).map Grid.toRows)
private def box22008_8_gram41_right : Option (Grid 12) := box22008_8_gram41_rightRows.map Grid.ofRows
private theorem box22008_8_gram41_right_eq : splitChild? row22008Orientation.signs box22008_8_gram41_run0 0 0 3 11 (-97921518767723) true = box22008_8_gram41_right := by decide +kernel

private def box22008_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram41_left.bind (run row22008Orientation.signs 1 0xa3b8))).map Grid.toRows)
private def box22008_8_gram42_run0 : Option (Grid 12) := box22008_8_gram42_run0Rows.map Grid.ofRows
private theorem box22008_8_gram42_run0_eq : (box22008_8_gram41_left.bind (run row22008Orientation.signs 1 0xa3b8)) = box22008_8_gram42_run0 := by decide +kernel

private theorem box22008_8_gram42_run : box22008_8_gram41_left.bind (run row22008Orientation.signs 1 0xa3b8) = box22008_8_gram42_run0 :=
  box22008_8_gram42_run0_eq

private def box22008_8_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_8_gram42_run0 0 0 1 11 (92325316922571) false).map Grid.toRows)
private def box22008_8_gram42_left : Option (Grid 12) := box22008_8_gram42_leftRows.map Grid.ofRows
private theorem box22008_8_gram42_left_eq : splitChild? row22008Orientation.signs box22008_8_gram42_run0 0 0 1 11 (92325316922571) false = box22008_8_gram42_left := by decide +kernel

private def box22008_8_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_8_gram42_run0 0 0 1 11 (92325316922571) true).map Grid.toRows)
private def box22008_8_gram42_right : Option (Grid 12) := box22008_8_gram42_rightRows.map Grid.ofRows
private theorem box22008_8_gram42_right_eq : splitChild? row22008Orientation.signs box22008_8_gram42_run0 0 0 1 11 (92325316922571) true = box22008_8_gram42_right := by decide +kernel

private def box22008_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram42_left.bind (run row22008Orientation.signs 2 0xa1b8a7b3))).map Grid.toRows)
private def box22008_8_gram43_run0 : Option (Grid 12) := box22008_8_gram43_run0Rows.map Grid.ofRows
private theorem box22008_8_gram43_run0_eq : (box22008_8_gram42_left.bind (run row22008Orientation.signs 2 0xa1b8a7b3)) = box22008_8_gram43_run0 := by decide +kernel

private theorem box22008_8_gram43_run : box22008_8_gram42_left.bind (run row22008Orientation.signs 2 0xa1b8a7b3) = box22008_8_gram43_run0 :=
  box22008_8_gram43_run0_eq

private def box22008_8_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_8_gram43_run0 0 0 3 11 (-115419207658242) false).map Grid.toRows)
private def box22008_8_gram43_left : Option (Grid 12) := box22008_8_gram43_leftRows.map Grid.ofRows
private theorem box22008_8_gram43_left_eq : splitChild? row22008Orientation.signs box22008_8_gram43_run0 0 0 3 11 (-115419207658242) false = box22008_8_gram43_left := by decide +kernel

private def box22008_8_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_8_gram43_run0 0 0 3 11 (-115419207658242) true).map Grid.toRows)
private def box22008_8_gram43_right : Option (Grid 12) := box22008_8_gram43_rightRows.map Grid.ofRows
private theorem box22008_8_gram43_right_eq : splitChild? row22008Orientation.signs box22008_8_gram43_run0 0 0 3 11 (-115419207658242) true = box22008_8_gram43_right := by decide +kernel

private def box22008_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram43_left.bind (run row22008Orientation.signs 8 0x9460b08390838091a9b8a3b898b391b3))).map Grid.toRows)
private def box22008_8_gram44_run0 : Option (Grid 12) := box22008_8_gram44_run0Rows.map Grid.ofRows
private theorem box22008_8_gram44_run0_eq : (box22008_8_gram43_left.bind (run row22008Orientation.signs 8 0x9460b08390838091a9b8a3b898b391b3)) = box22008_8_gram44_run0 := by decide +kernel

private theorem box22008_8_gram44_run : box22008_8_gram43_left.bind (run row22008Orientation.signs 8 0x9460b08390838091a9b8a3b898b391b3) = box22008_8_gram44_run0 :=
  box22008_8_gram44_run0_eq

private def box22008_8_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_8_gram44_run0 0 0 1 11 (81005383912851) false).map Grid.toRows)
private def box22008_8_gram44_left : Option (Grid 12) := box22008_8_gram44_leftRows.map Grid.ofRows
private theorem box22008_8_gram44_left_eq : splitChild? row22008Orientation.signs box22008_8_gram44_run0 0 0 1 11 (81005383912851) false = box22008_8_gram44_left := by decide +kernel

private def box22008_8_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_8_gram44_run0 0 0 1 11 (81005383912851) true).map Grid.toRows)
private def box22008_8_gram44_right : Option (Grid 12) := box22008_8_gram44_rightRows.map Grid.ofRows
private theorem box22008_8_gram44_right_eq : splitChild? row22008Orientation.signs box22008_8_gram44_run0 0 0 1 11 (81005383912851) true = box22008_8_gram44_right := by decide +kernel

private def box22008_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram44_left.bind (run row22008Orientation.signs 32 0xb65265b1b691b671b261b251b690619091602130b610321071b6217661a4b0a3a69071b6b27661a4a094a064a69361b0b690a690946063b9a097a0b3b083a0839083b690a1b891b780b3908380b170b1b051))).map Grid.toRows)
private def box22008_8_gram45_run0 : Option (Grid 12) := box22008_8_gram45_run0Rows.map Grid.ofRows
private theorem box22008_8_gram45_run0_eq : (box22008_8_gram44_left.bind (run row22008Orientation.signs 32 0xb65265b1b691b671b261b251b690619091602130b610321071b6217661a4b0a3a69071b6b27661a4a094a064a69361b0b690a690946063b9a097a0b3b083a0839083b690a1b891b780b3908380b170b1b051)) = box22008_8_gram45_run0 := by decide +kernel

private def box22008_8_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram45_run0.bind (run row22008Orientation.signs 9 0xb65265b1b691b671b261b251b69061909160))).map Grid.toRows)
private def box22008_8_gram45_run32 : Option (Grid 12) := box22008_8_gram45_run32Rows.map Grid.ofRows
private theorem box22008_8_gram45_run32_eq : (box22008_8_gram45_run0.bind (run row22008Orientation.signs 9 0xb65265b1b691b671b261b251b69061909160)) = box22008_8_gram45_run32 := by decide +kernel

private theorem box22008_8_gram45_run : box22008_8_gram44_left.bind (run row22008Orientation.signs 41 0xb65265b1b691b671b261b251b690619091602130b610321071b6217661a4b0a3a69071b6b27661a4a094a064a69361b0b690a690946063b9a097a0b3b083a0839083b690a1b891b780b3908380b170b1b051) = box22008_8_gram45_run32 :=
  run_from_eq row22008Orientation.signs 32 9 0xb65265b1b691b671b261b251b690619091602130b610321071b6217661a4b0a3a69071b6b27661a4a094a064a69361b0b690a690946063b9a097a0b3b083a0839083b690a1b891b780b3908380b170b1b051 box22008_8_gram45_run0_eq (box22008_8_gram45_run32_eq)

def box22008_8_gram45 : Tree 12 := .close 41 0xb65265b1b691b671b261b251b690619091602130b610321071b6217661a4b0a3a69071b6b27661a4a094a064a69361b0b690a690946063b9a097a0b3b083a0839083b690a1b891b780b3908380b170b1b051
private theorem box22008_8_gram45_checked : box22008_8_gram45.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_gram44_left = true :=
  Tree.checkToFrom_close_eq box22008_8_gram45_run (by decide +kernel)

private def box22008_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram44_right.bind (run row22008Orientation.signs 32 0xa34242b1b4a1b251a231432121303210219691a461a4a194a16492a3a273a6906190946021303210a7b891b7a097a094a0b370b3b083a0839083a253215373b1b7815371a1b871b871b591b380b3b051))).map Grid.toRows)
private def box22008_8_gram46_run0 : Option (Grid 12) := box22008_8_gram46_run0Rows.map Grid.ofRows
private theorem box22008_8_gram46_run0_eq : (box22008_8_gram44_right.bind (run row22008Orientation.signs 32 0xa34242b1b4a1b251a231432121303210219691a461a4a194a16492a3a273a6906190946021303210a7b891b7a097a094a0b370b3b083a0839083a253215373b1b7815371a1b871b871b591b380b3b051)) = box22008_8_gram46_run0 := by decide +kernel

private def box22008_8_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram46_run0.bind (run row22008Orientation.signs 8 0xa34242b1b4a1b251a231432121303210))).map Grid.toRows)
private def box22008_8_gram46_run32 : Option (Grid 12) := box22008_8_gram46_run32Rows.map Grid.ofRows
private theorem box22008_8_gram46_run32_eq : (box22008_8_gram46_run0.bind (run row22008Orientation.signs 8 0xa34242b1b4a1b251a231432121303210)) = box22008_8_gram46_run32 := by decide +kernel

private theorem box22008_8_gram46_run : box22008_8_gram44_right.bind (run row22008Orientation.signs 40 0xa34242b1b4a1b251a231432121303210219691a461a4a194a16492a3a273a6906190946021303210a7b891b7a097a094a0b370b3b083a0839083a253215373b1b7815371a1b871b871b591b380b3b051) = box22008_8_gram46_run32 :=
  run_from_eq row22008Orientation.signs 32 8 0xa34242b1b4a1b251a231432121303210219691a461a4a194a16492a3a273a6906190946021303210a7b891b7a097a094a0b370b3b083a0839083a253215373b1b7815371a1b871b871b591b380b3b051 box22008_8_gram46_run0_eq (box22008_8_gram46_run32_eq)

def box22008_8_gram46 : Tree 12 := .close 40 0xa34242b1b4a1b251a231432121303210219691a461a4a194a16492a3a273a6906190946021303210a7b891b7a097a094a0b370b3b083a0839083a253215373b1b7815371a1b871b871b591b380b3b051
private theorem box22008_8_gram46_checked : box22008_8_gram46.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_gram44_right = true :=
  Tree.checkToFrom_close_eq box22008_8_gram46_run (by decide +kernel)

def box22008_8_gram44 : Tree 12 := .split 8 0x9460b08390838091a9b8a3b898b391b3 1 11 (81005383912851) box22008_8_gram45 box22008_8_gram46
private theorem box22008_8_gram44_checked : box22008_8_gram44.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_gram43_left = true :=
  Tree.checkToFrom_split_eq box22008_8_gram44_run box22008_8_gram44_left_eq box22008_8_gram44_right_eq box22008_8_gram45_checked box22008_8_gram46_checked

private def box22008_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram43_right.bind (run row22008Orientation.signs 20 0xa342423143212130321021a4a27343a22130321021a4a273a253a587a1b5a7b3a5b3a273a3b873b8))).map Grid.toRows)
private def box22008_8_gram47_run0 : Option (Grid 12) := box22008_8_gram47_run0Rows.map Grid.ofRows
private theorem box22008_8_gram47_run0_eq : (box22008_8_gram43_right.bind (run row22008Orientation.signs 20 0xa342423143212130321021a4a27343a22130321021a4a273a253a587a1b5a7b3a5b3a273a3b873b8)) = box22008_8_gram47_run0 := by decide +kernel

private theorem box22008_8_gram47_run : box22008_8_gram43_right.bind (run row22008Orientation.signs 20 0xa342423143212130321021a4a27343a22130321021a4a273a253a587a1b5a7b3a5b3a273a3b873b8) = box22008_8_gram47_run0 :=
  box22008_8_gram47_run0_eq

def box22008_8_gram47 : Tree 12 := .close 20 0xa342423143212130321021a4a27343a22130321021a4a273a253a587a1b5a7b3a5b3a273a3b873b8
private theorem box22008_8_gram47_checked : box22008_8_gram47.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_gram43_right = true :=
  Tree.checkToFrom_close_eq box22008_8_gram47_run (by decide +kernel)

def box22008_8_gram43 : Tree 12 := .split 2 0xa1b8a7b3 3 11 (-115419207658242) box22008_8_gram44 box22008_8_gram47
private theorem box22008_8_gram43_checked : box22008_8_gram43.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_gram42_left = true :=
  Tree.checkToFrom_split_eq box22008_8_gram43_run box22008_8_gram43_left_eq box22008_8_gram43_right_eq box22008_8_gram44_checked box22008_8_gram47_checked

private def box22008_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram42_right.bind (run row22008Orientation.signs 28 0x716561a4a164a653657263726172a5b175b1658153713210a1b8a1b781b721b5b1752153617275b1b7815371b271a7b871b871b5a7b3b781))).map Grid.toRows)
private def box22008_8_gram48_run0 : Option (Grid 12) := box22008_8_gram48_run0Rows.map Grid.ofRows
private theorem box22008_8_gram48_run0_eq : (box22008_8_gram42_right.bind (run row22008Orientation.signs 28 0x716561a4a164a653657263726172a5b175b1658153713210a1b8a1b781b721b5b1752153617275b1b7815371b271a7b871b871b5a7b3b781)) = box22008_8_gram48_run0 := by decide +kernel

private theorem box22008_8_gram48_run : box22008_8_gram42_right.bind (run row22008Orientation.signs 28 0x716561a4a164a653657263726172a5b175b1658153713210a1b8a1b781b721b5b1752153617275b1b7815371b271a7b871b871b5a7b3b781) = box22008_8_gram48_run0 :=
  box22008_8_gram48_run0_eq

def box22008_8_gram48 : Tree 12 := .close 28 0x716561a4a164a653657263726172a5b175b1658153713210a1b8a1b781b721b5b1752153617275b1b7815371b271a7b871b871b5a7b3b781
private theorem box22008_8_gram48_checked : box22008_8_gram48.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_gram42_right = true :=
  Tree.checkToFrom_close_eq box22008_8_gram48_run (by decide +kernel)

def box22008_8_gram42 : Tree 12 := .split 1 0xa3b8 1 11 (92325316922571) box22008_8_gram43 box22008_8_gram48
private theorem box22008_8_gram42_checked : box22008_8_gram42.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_gram41_left = true :=
  Tree.checkToFrom_split_eq box22008_8_gram42_run box22008_8_gram42_left_eq box22008_8_gram42_right_eq box22008_8_gram43_checked box22008_8_gram48_checked

private def box22008_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram41_right.bind (run row22008Orientation.signs 3 0x73b5b37575b3))).map Grid.toRows)
private def box22008_8_gram49_run0 : Option (Grid 12) := box22008_8_gram49_run0Rows.map Grid.ofRows
private theorem box22008_8_gram49_run0_eq : (box22008_8_gram41_right.bind (run row22008Orientation.signs 3 0x73b5b37575b3)) = box22008_8_gram49_run0 := by decide +kernel

private theorem box22008_8_gram49_run : box22008_8_gram41_right.bind (run row22008Orientation.signs 3 0x73b5b37575b3) = box22008_8_gram49_run0 :=
  box22008_8_gram49_run0_eq

def box22008_8_gram49 : Tree 12 := .close 3 0x73b5b37575b3
private theorem box22008_8_gram49_checked : box22008_8_gram49.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_gram41_right = true :=
  Tree.checkToFrom_close_eq box22008_8_gram49_run (by decide +kernel)

def box22008_8_gram41 : Tree 12 := .split 2 0x71b871b5 3 11 (-97921518767723) box22008_8_gram42 box22008_8_gram49
private theorem box22008_8_gram41_checked : box22008_8_gram41.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_gram27_right = true :=
  Tree.checkToFrom_split_eq box22008_8_gram41_run box22008_8_gram41_left_eq box22008_8_gram41_right_eq box22008_8_gram42_checked box22008_8_gram49_checked

def box22008_8_gram27 : Tree 12 := .split 1 0x73b8 1 11 (69685450903131) box22008_8_gram28 box22008_8_gram41
private theorem box22008_8_gram27_checked : box22008_8_gram27.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box22008_8_gram27_run box22008_8_gram27_left_eq box22008_8_gram27_right_eq box22008_8_gram28_checked box22008_8_gram41_checked

def box22008_8_gram1 : Tree 12 := .split 13 0x5021213032102153213032102153213032102153213032102153 3 11 (-132916896548760) box22008_8_gram2 box22008_8_gram27
private theorem box22008_8_gram1_checked : box22008_8_gram1.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box22008_8_gram1_run box22008_8_gram1_left_eq box22008_8_gram1_right_eq box22008_8_gram2_checked box22008_8_gram27_checked

private def box22008_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_8_gram0_right.bind (run row22008Orientation.signs 6 0x31b5b375b17573b871b8b351))).map Grid.toRows)
private def box22008_8_gram50_run0 : Option (Grid 12) := box22008_8_gram50_run0Rows.map Grid.ofRows
private theorem box22008_8_gram50_run0_eq : (box22008_8_gram0_right.bind (run row22008Orientation.signs 6 0x31b5b375b17573b871b8b351)) = box22008_8_gram50_run0 := by decide +kernel

private theorem box22008_8_gram50_run : box22008_8_gram0_right.bind (run row22008Orientation.signs 6 0x31b5b375b17573b871b8b351) = box22008_8_gram50_run0 :=
  box22008_8_gram50_run0_eq

def box22008_8_gram50 : Tree 12 := .close 6 0x31b5b375b17573b871b8b351
private theorem box22008_8_gram50_checked : box22008_8_gram50.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box22008_8_gram50_run (by decide +kernel)

def box22008_8_gram0 : Tree 12 := .split 13 0x8051502121307120321070942130321073852153946021303210 1 11 (114965182942012) box22008_8_gram1 box22008_8_gram50
private theorem box22008_8_gram0_checked : box22008_8_gram0.checkToFrom row22008Orientation.signs (fun _ => false) box22008_8_start = true :=
  Tree.checkToFrom_split_eq box22008_8_gram0_run box22008_8_gram0_left_eq box22008_8_gram0_right_eq box22008_8_gram1_checked box22008_8_gram50_checked

def box22008_8 : CoherenceTree 12 := .box box22008_8_gram0

theorem box22008_8_checked : box22008_8.withAngles row22008Pattern row22008Orientation.signs row22008Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22008Pattern) (s := row22008Orientation.signs) (cuts := row22008Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box22008_8_gram0)
    box22008_8_start_eq box22008_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
