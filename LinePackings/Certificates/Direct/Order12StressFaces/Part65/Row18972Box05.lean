module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18972Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18972Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18972 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18972_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18972Pattern row18972Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box18972_5_start : Option (Grid 12) := box18972_5_startRows.map Grid.ofRows
private theorem box18972_5_start_eq : (some (angleStart row18972Pattern row18972Cuts (208590549928640, 208959985835573))) = box18972_5_start := by decide +kernel

private def box18972_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_5_start.bind (run row18972Orientation.signs 22 0x4231213032102153213032102153213032102153435142512130321072a5a1759563215365a2547121303210))).map Grid.toRows)
private def box18972_5_gram0_run0 : Option (Grid 12) := box18972_5_gram0_run0Rows.map Grid.ofRows
private theorem box18972_5_gram0_run0_eq : (box18972_5_start.bind (run row18972Orientation.signs 22 0x4231213032102153213032102153213032102153435142512130321072a5a1759563215365a2547121303210)) = box18972_5_gram0_run0 := by decide +kernel

private theorem box18972_5_gram0_run : box18972_5_start.bind (run row18972Orientation.signs 22 0x4231213032102153213032102153213032102153435142512130321072a5a1759563215365a2547121303210) = box18972_5_gram0_run0 :=
  box18972_5_gram0_run0_eq

private def box18972_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_5_gram0_run0 0 0 1 10 (126730534193159) false).map Grid.toRows)
private def box18972_5_gram0_left : Option (Grid 12) := box18972_5_gram0_leftRows.map Grid.ofRows
private theorem box18972_5_gram0_left_eq : splitChild? row18972Orientation.signs box18972_5_gram0_run0 0 0 1 10 (126730534193159) false = box18972_5_gram0_left := by decide +kernel

private def box18972_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_5_gram0_run0 0 0 1 10 (126730534193159) true).map Grid.toRows)
private def box18972_5_gram0_right : Option (Grid 12) := box18972_5_gram0_rightRows.map Grid.ofRows
private theorem box18972_5_gram0_right_eq : splitChild? row18972Orientation.signs box18972_5_gram0_run0 0 0 1 10 (126730534193159) true = box18972_5_gram0_right := by decide +kernel

private def box18972_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_5_gram0_left.bind (run row18972Orientation.signs 26 0x93a7725342b1b2a1a32121303210a397a15265322130321093a7a397b1a5a3212130321093a7a397a1524231a3212130321021a5))).map Grid.toRows)
private def box18972_5_gram1_run0 : Option (Grid 12) := box18972_5_gram1_run0Rows.map Grid.ofRows
private theorem box18972_5_gram1_run0_eq : (box18972_5_gram0_left.bind (run row18972Orientation.signs 26 0x93a7725342b1b2a1a32121303210a397a15265322130321093a7a397b1a5a3212130321093a7a397a1524231a3212130321021a5)) = box18972_5_gram1_run0 := by decide +kernel

private theorem box18972_5_gram1_run : box18972_5_gram0_left.bind (run row18972Orientation.signs 26 0x93a7725342b1b2a1a32121303210a397a15265322130321093a7a397b1a5a3212130321093a7a397a1524231a3212130321021a5) = box18972_5_gram1_run0 :=
  box18972_5_gram1_run0_eq

private def box18972_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_5_gram1_run0 0 0 3 10 (-85849967583155) false).map Grid.toRows)
private def box18972_5_gram1_left : Option (Grid 12) := box18972_5_gram1_leftRows.map Grid.ofRows
private theorem box18972_5_gram1_left_eq : splitChild? row18972Orientation.signs box18972_5_gram1_run0 0 0 3 10 (-85849967583155) false = box18972_5_gram1_left := by decide +kernel

private def box18972_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_5_gram1_run0 0 0 3 10 (-85849967583155) true).map Grid.toRows)
private def box18972_5_gram1_right : Option (Grid 12) := box18972_5_gram1_rightRows.map Grid.ofRows
private theorem box18972_5_gram1_right_eq : splitChild? row18972Orientation.signs box18972_5_gram1_run0 0 0 3 10 (-85849967583155) true = box18972_5_gram1_right := by decide +kernel

private def box18972_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_5_gram1_left.bind (run row18972Orientation.signs 13 0x93424271432172a993a7a3974296647592a37693926393a7a397))).map Grid.toRows)
private def box18972_5_gram2_run0 : Option (Grid 12) := box18972_5_gram2_run0Rows.map Grid.ofRows
private theorem box18972_5_gram2_run0_eq : (box18972_5_gram1_left.bind (run row18972Orientation.signs 13 0x93424271432172a993a7a3974296647592a37693926393a7a397)) = box18972_5_gram2_run0 := by decide +kernel

private theorem box18972_5_gram2_run : box18972_5_gram1_left.bind (run row18972Orientation.signs 13 0x93424271432172a993a7a3974296647592a37693926393a7a397) = box18972_5_gram2_run0 :=
  box18972_5_gram2_run0_eq

def box18972_5_gram2 : Tree 12 := .close 13 0x93424271432172a993a7a3974296647592a37693926393a7a397
private theorem box18972_5_gram2_checked : box18972_5_gram2.checkToFrom row18972Orientation.signs (fun _ => false) box18972_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box18972_5_gram2_run (by decide +kernel)

private def box18972_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_5_gram1_right.bind (run row18972Orientation.signs 12 0xb432b341b42143214296b2a5b1a5647592a37693a2639263))).map Grid.toRows)
private def box18972_5_gram3_run0 : Option (Grid 12) := box18972_5_gram3_run0Rows.map Grid.ofRows
private theorem box18972_5_gram3_run0_eq : (box18972_5_gram1_right.bind (run row18972Orientation.signs 12 0xb432b341b42143214296b2a5b1a5647592a37693a2639263)) = box18972_5_gram3_run0 := by decide +kernel

private theorem box18972_5_gram3_run : box18972_5_gram1_right.bind (run row18972Orientation.signs 12 0xb432b341b42143214296b2a5b1a5647592a37693a2639263) = box18972_5_gram3_run0 :=
  box18972_5_gram3_run0_eq

def box18972_5_gram3 : Tree 12 := .close 12 0xb432b341b42143214296b2a5b1a5647592a37693a2639263
private theorem box18972_5_gram3_checked : box18972_5_gram3.checkToFrom row18972Orientation.signs (fun _ => false) box18972_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box18972_5_gram3_run (by decide +kernel)

def box18972_5_gram1 : Tree 12 := .split 26 0x93a7725342b1b2a1a32121303210a397a15265322130321093a7a397b1a5a3212130321093a7a397a1524231a3212130321021a5 3 10 (-85849967583155) box18972_5_gram2 box18972_5_gram3
private theorem box18972_5_gram1_checked : box18972_5_gram1.checkToFrom row18972Orientation.signs (fun _ => false) box18972_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box18972_5_gram1_run box18972_5_gram1_left_eq box18972_5_gram1_right_eq box18972_5_gram2_checked box18972_5_gram3_checked

private def box18972_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_5_gram0_right.bind (run row18972Orientation.signs 17 0x4271502121303210653260322130321091b472532153213032102153a32121303210))).map Grid.toRows)
private def box18972_5_gram4_run0 : Option (Grid 12) := box18972_5_gram4_run0Rows.map Grid.ofRows
private theorem box18972_5_gram4_run0_eq : (box18972_5_gram0_right.bind (run row18972Orientation.signs 17 0x4271502121303210653260322130321091b472532153213032102153a32121303210)) = box18972_5_gram4_run0 := by decide +kernel

private theorem box18972_5_gram4_run : box18972_5_gram0_right.bind (run row18972Orientation.signs 17 0x4271502121303210653260322130321091b472532153213032102153a32121303210) = box18972_5_gram4_run0 :=
  box18972_5_gram4_run0_eq

private def box18972_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_5_gram4_run0 0 0 3 10 (-74399504580531) false).map Grid.toRows)
private def box18972_5_gram4_left : Option (Grid 12) := box18972_5_gram4_leftRows.map Grid.ofRows
private theorem box18972_5_gram4_left_eq : splitChild? row18972Orientation.signs box18972_5_gram4_run0 0 0 3 10 (-74399504580531) false = box18972_5_gram4_left := by decide +kernel

private def box18972_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_5_gram4_run0 0 0 3 10 (-74399504580531) true).map Grid.toRows)
private def box18972_5_gram4_right : Option (Grid 12) := box18972_5_gram4_rightRows.map Grid.ofRows
private theorem box18972_5_gram4_right_eq : splitChild? row18972Orientation.signs box18972_5_gram4_run0 0 0 3 10 (-74399504580531) true = box18972_5_gram4_right := by decide +kernel

private def box18972_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_5_gram4_left.bind (run row18972Orientation.signs 26 0x602121602130321021a6619491a3a693a16360a26471a361a031603193a7a39791b4619491a3769364a093a7b1a561a3a132a031))).map Grid.toRows)
private def box18972_5_gram5_run0 : Option (Grid 12) := box18972_5_gram5_run0Rows.map Grid.ofRows
private theorem box18972_5_gram5_run0_eq : (box18972_5_gram4_left.bind (run row18972Orientation.signs 26 0x602121602130321021a6619491a3a693a16360a26471a361a031603193a7a39791b4619491a3769364a093a7b1a561a3a132a031)) = box18972_5_gram5_run0 := by decide +kernel

private theorem box18972_5_gram5_run : box18972_5_gram4_left.bind (run row18972Orientation.signs 26 0x602121602130321021a6619491a3a693a16360a26471a361a031603193a7a39791b4619491a3769364a093a7b1a561a3a132a031) = box18972_5_gram5_run0 :=
  box18972_5_gram5_run0_eq

def box18972_5_gram5 : Tree 12 := .close 26 0x602121602130321021a6619491a3a693a16360a26471a361a031603193a7a39791b4619491a3769364a093a7b1a561a3a132a031
private theorem box18972_5_gram5_checked : box18972_5_gram5.checkToFrom row18972Orientation.signs (fun _ => false) box18972_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box18972_5_gram5_run (by decide +kernel)

private def box18972_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_5_gram4_right.bind (run row18972Orientation.signs 1 0x93a7))).map Grid.toRows)
private def box18972_5_gram6_run0 : Option (Grid 12) := box18972_5_gram6_run0Rows.map Grid.ofRows
private theorem box18972_5_gram6_run0_eq : (box18972_5_gram4_right.bind (run row18972Orientation.signs 1 0x93a7)) = box18972_5_gram6_run0 := by decide +kernel

private theorem box18972_5_gram6_run : box18972_5_gram4_right.bind (run row18972Orientation.signs 1 0x93a7) = box18972_5_gram6_run0 :=
  box18972_5_gram6_run0_eq

private def box18972_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_5_gram6_run0 0 0 1 10 (164734304702765) false).map Grid.toRows)
private def box18972_5_gram6_left : Option (Grid 12) := box18972_5_gram6_leftRows.map Grid.ofRows
private theorem box18972_5_gram6_left_eq : splitChild? row18972Orientation.signs box18972_5_gram6_run0 0 0 1 10 (164734304702765) false = box18972_5_gram6_left := by decide +kernel

private def box18972_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_5_gram6_run0 0 0 1 10 (164734304702765) true).map Grid.toRows)
private def box18972_5_gram6_right : Option (Grid 12) := box18972_5_gram6_rightRows.map Grid.ofRows
private theorem box18972_5_gram6_right_eq : splitChild? row18972Orientation.signs box18972_5_gram6_run0 0 0 1 10 (164734304702765) true = box18972_5_gram6_right := by decide +kernel

private def box18972_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_5_gram6_left.bind (run row18972Orientation.signs 4 0x42b1b251b1a5a051))).map Grid.toRows)
private def box18972_5_gram7_run0 : Option (Grid 12) := box18972_5_gram7_run0Rows.map Grid.ofRows
private theorem box18972_5_gram7_run0_eq : (box18972_5_gram6_left.bind (run row18972Orientation.signs 4 0x42b1b251b1a5a051)) = box18972_5_gram7_run0 := by decide +kernel

private theorem box18972_5_gram7_run : box18972_5_gram6_left.bind (run row18972Orientation.signs 4 0x42b1b251b1a5a051) = box18972_5_gram7_run0 :=
  box18972_5_gram7_run0_eq

private def box18972_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_5_gram7_run0 0 0 3 10 (-51040898341430) false).map Grid.toRows)
private def box18972_5_gram7_left : Option (Grid 12) := box18972_5_gram7_leftRows.map Grid.ofRows
private theorem box18972_5_gram7_left_eq : splitChild? row18972Orientation.signs box18972_5_gram7_run0 0 0 3 10 (-51040898341430) false = box18972_5_gram7_left := by decide +kernel

private def box18972_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_5_gram7_run0 0 0 3 10 (-51040898341430) true).map Grid.toRows)
private def box18972_5_gram7_right : Option (Grid 12) := box18972_5_gram7_rightRows.map Grid.ofRows
private theorem box18972_5_gram7_right_eq : splitChild? row18972Orientation.signs box18972_5_gram7_run0 0 0 3 10 (-51040898341430) true = box18972_5_gram7_right := by decide +kernel

private def box18972_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_5_gram7_left.bind (run row18972Orientation.signs 16 0xa142a432a4b1b42143212130321021b442b1b241429692a39263649893a798a3))).map Grid.toRows)
private def box18972_5_gram8_run0 : Option (Grid 12) := box18972_5_gram8_run0Rows.map Grid.ofRows
private theorem box18972_5_gram8_run0_eq : (box18972_5_gram7_left.bind (run row18972Orientation.signs 16 0xa142a432a4b1b42143212130321021b442b1b241429692a39263649893a798a3)) = box18972_5_gram8_run0 := by decide +kernel

private theorem box18972_5_gram8_run : box18972_5_gram7_left.bind (run row18972Orientation.signs 16 0xa142a432a4b1b42143212130321021b442b1b241429692a39263649893a798a3) = box18972_5_gram8_run0 :=
  box18972_5_gram8_run0_eq

def box18972_5_gram8 : Tree 12 := .close 16 0xa142a432a4b1b42143212130321021b442b1b241429692a39263649893a798a3
private theorem box18972_5_gram8_checked : box18972_5_gram8.checkToFrom row18972Orientation.signs (fun _ => false) box18972_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box18972_5_gram8_run (by decide +kernel)

private def box18972_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_5_gram7_right.bind (run row18972Orientation.signs 32 0x506260a3a051506260a3a05150625496937595a360a3a893a0519375506260a3a05195a3506285b160a3a051a483506243b193a76487b3a59375817487a376a395a365a360a3))).map Grid.toRows)
private def box18972_5_gram9_run0 : Option (Grid 12) := box18972_5_gram9_run0Rows.map Grid.ofRows
private theorem box18972_5_gram9_run0_eq : (box18972_5_gram7_right.bind (run row18972Orientation.signs 32 0x506260a3a051506260a3a05150625496937595a360a3a893a0519375506260a3a05195a3506285b160a3a051a483506243b193a76487b3a59375817487a376a395a365a360a3)) = box18972_5_gram9_run0 := by decide +kernel

private def box18972_5_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_5_gram9_run0.bind (run row18972Orientation.signs 3 0x506260a3a051))).map Grid.toRows)
private def box18972_5_gram9_run32 : Option (Grid 12) := box18972_5_gram9_run32Rows.map Grid.ofRows
private theorem box18972_5_gram9_run32_eq : (box18972_5_gram9_run0.bind (run row18972Orientation.signs 3 0x506260a3a051)) = box18972_5_gram9_run32 := by decide +kernel

private theorem box18972_5_gram9_run : box18972_5_gram7_right.bind (run row18972Orientation.signs 35 0x506260a3a051506260a3a05150625496937595a360a3a893a0519375506260a3a05195a3506285b160a3a051a483506243b193a76487b3a59375817487a376a395a365a360a3) = box18972_5_gram9_run32 :=
  run_from_eq row18972Orientation.signs 32 3 0x506260a3a051506260a3a05150625496937595a360a3a893a0519375506260a3a05195a3506285b160a3a051a483506243b193a76487b3a59375817487a376a395a365a360a3 box18972_5_gram9_run0_eq (box18972_5_gram9_run32_eq)

private def box18972_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_5_gram9_run32 0 0 1 10 (145732419447962) false).map Grid.toRows)
private def box18972_5_gram9_left : Option (Grid 12) := box18972_5_gram9_leftRows.map Grid.ofRows
private theorem box18972_5_gram9_left_eq : splitChild? row18972Orientation.signs box18972_5_gram9_run32 0 0 1 10 (145732419447962) false = box18972_5_gram9_left := by decide +kernel

private def box18972_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_5_gram9_run32 0 0 1 10 (145732419447962) true).map Grid.toRows)
private def box18972_5_gram9_right : Option (Grid 12) := box18972_5_gram9_rightRows.map Grid.ofRows
private theorem box18972_5_gram9_right_eq : splitChild? row18972Orientation.signs box18972_5_gram9_run32 0 0 1 10 (145732419447962) true = box18972_5_gram9_right := by decide +kernel

private def box18972_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_5_gram9_left.bind (run row18972Orientation.signs 32 0x608464a380a340a3a063a653a84363a243a260526532a432a05143215021215021305310321043a932a6429621a5649592a39263a2535062a6326532a4b154a1502121303210b1a521a560a3a051))).map Grid.toRows)
private def box18972_5_gram10_run0 : Option (Grid 12) := box18972_5_gram10_run0Rows.map Grid.ofRows
private theorem box18972_5_gram10_run0_eq : (box18972_5_gram9_left.bind (run row18972Orientation.signs 32 0x608464a380a340a3a063a653a84363a243a260526532a432a05143215021215021305310321043a932a6429621a5649592a39263a2535062a6326532a4b154a1502121303210b1a521a560a3a051)) = box18972_5_gram10_run0 := by decide +kernel

private def box18972_5_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_5_gram10_run0.bind (run row18972Orientation.signs 7 0x608464a380a340a3a063a653a843))).map Grid.toRows)
private def box18972_5_gram10_run32 : Option (Grid 12) := box18972_5_gram10_run32Rows.map Grid.ofRows
private theorem box18972_5_gram10_run32_eq : (box18972_5_gram10_run0.bind (run row18972Orientation.signs 7 0x608464a380a340a3a063a653a843)) = box18972_5_gram10_run32 := by decide +kernel

private theorem box18972_5_gram10_run : box18972_5_gram9_left.bind (run row18972Orientation.signs 39 0x608464a380a340a3a063a653a84363a243a260526532a432a05143215021215021305310321043a932a6429621a5649592a39263a2535062a6326532a4b154a1502121303210b1a521a560a3a051) = box18972_5_gram10_run32 :=
  run_from_eq row18972Orientation.signs 32 7 0x608464a380a340a3a063a653a84363a243a260526532a432a05143215021215021305310321043a932a6429621a5649592a39263a2535062a6326532a4b154a1502121303210b1a521a560a3a051 box18972_5_gram10_run0_eq (box18972_5_gram10_run32_eq)

def box18972_5_gram10 : Tree 12 := .close 39 0x608464a380a340a3a063a653a84363a243a260526532a432a05143215021215021305310321043a932a6429621a5649592a39263a2535062a6326532a4b154a1502121303210b1a521a560a3a051
private theorem box18972_5_gram10_checked : box18972_5_gram10.checkToFrom row18972Orientation.signs (fun _ => false) box18972_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box18972_5_gram10_run (by decide +kernel)

private def box18972_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_5_gram9_right.bind (run row18972Orientation.signs 32 0x648363a2437242a1a2417241a421432121a0321074a943a972a632a621a6429661a521a5769564956184817492a372a3a2639263a25363a2a6326532a4b154a132a074a9b1a581a564956475a4b154a1a451a051))).map Grid.toRows)
private def box18972_5_gram11_run0 : Option (Grid 12) := box18972_5_gram11_run0Rows.map Grid.ofRows
private theorem box18972_5_gram11_run0_eq : (box18972_5_gram9_right.bind (run row18972Orientation.signs 32 0x648363a2437242a1a2417241a421432121a0321074a943a972a632a621a6429661a521a5769564956184817492a372a3a2639263a25363a2a6326532a4b154a132a074a9b1a581a564956475a4b154a1a451a051)) = box18972_5_gram11_run0 := by decide +kernel

private def box18972_5_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_5_gram11_run0.bind (run row18972Orientation.signs 10 0x648363a2437242a1a2417241a421432121a03210))).map Grid.toRows)
private def box18972_5_gram11_run32 : Option (Grid 12) := box18972_5_gram11_run32Rows.map Grid.ofRows
private theorem box18972_5_gram11_run32_eq : (box18972_5_gram11_run0.bind (run row18972Orientation.signs 10 0x648363a2437242a1a2417241a421432121a03210)) = box18972_5_gram11_run32 := by decide +kernel

private theorem box18972_5_gram11_run : box18972_5_gram9_right.bind (run row18972Orientation.signs 42 0x648363a2437242a1a2417241a421432121a0321074a943a972a632a621a6429661a521a5769564956184817492a372a3a2639263a25363a2a6326532a4b154a132a074a9b1a581a564956475a4b154a1a451a051) = box18972_5_gram11_run32 :=
  run_from_eq row18972Orientation.signs 32 10 0x648363a2437242a1a2417241a421432121a0321074a943a972a632a621a6429661a521a5769564956184817492a372a3a2639263a25363a2a6326532a4b154a132a074a9b1a581a564956475a4b154a1a451a051 box18972_5_gram11_run0_eq (box18972_5_gram11_run32_eq)

def box18972_5_gram11 : Tree 12 := .close 42 0x648363a2437242a1a2417241a421432121a0321074a943a972a632a621a6429661a521a5769564956184817492a372a3a2639263a25363a2a6326532a4b154a132a074a9b1a581a564956475a4b154a1a451a051
private theorem box18972_5_gram11_checked : box18972_5_gram11.checkToFrom row18972Orientation.signs (fun _ => false) box18972_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box18972_5_gram11_run (by decide +kernel)

def box18972_5_gram9 : Tree 12 := .split 35 0x506260a3a051506260a3a05150625496937595a360a3a893a0519375506260a3a05195a3506285b160a3a051a483506243b193a76487b3a59375817487a376a395a365a360a3 1 10 (145732419447962) box18972_5_gram10 box18972_5_gram11
private theorem box18972_5_gram9_checked : box18972_5_gram9.checkToFrom row18972Orientation.signs (fun _ => false) box18972_5_gram7_right = true :=
  Tree.checkToFrom_split_eq box18972_5_gram9_run box18972_5_gram9_left_eq box18972_5_gram9_right_eq box18972_5_gram10_checked box18972_5_gram11_checked

def box18972_5_gram7 : Tree 12 := .split 4 0x42b1b251b1a5a051 3 10 (-51040898341430) box18972_5_gram8 box18972_5_gram9
private theorem box18972_5_gram7_checked : box18972_5_gram7.checkToFrom row18972Orientation.signs (fun _ => false) box18972_5_gram6_left = true :=
  Tree.checkToFrom_split_eq box18972_5_gram7_run box18972_5_gram7_left_eq box18972_5_gram7_right_eq box18972_5_gram8_checked box18972_5_gram9_checked

private def box18972_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_5_gram6_right.bind (run row18972Orientation.signs 19 0x31606130631061a5a1656194608460a2a031649891a791a561a598a395a371a361a3a351a051))).map Grid.toRows)
private def box18972_5_gram12_run0 : Option (Grid 12) := box18972_5_gram12_run0Rows.map Grid.ofRows
private theorem box18972_5_gram12_run0_eq : (box18972_5_gram6_right.bind (run row18972Orientation.signs 19 0x31606130631061a5a1656194608460a2a031649891a791a561a598a395a371a361a3a351a051)) = box18972_5_gram12_run0 := by decide +kernel

private theorem box18972_5_gram12_run : box18972_5_gram6_right.bind (run row18972Orientation.signs 19 0x31606130631061a5a1656194608460a2a031649891a791a561a598a395a371a361a3a351a051) = box18972_5_gram12_run0 :=
  box18972_5_gram12_run0_eq

def box18972_5_gram12 : Tree 12 := .close 19 0x31606130631061a5a1656194608460a2a031649891a791a561a598a395a371a361a3a351a051
private theorem box18972_5_gram12_checked : box18972_5_gram12.checkToFrom row18972Orientation.signs (fun _ => false) box18972_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box18972_5_gram12_run (by decide +kernel)

def box18972_5_gram6 : Tree 12 := .split 1 0x93a7 1 10 (164734304702765) box18972_5_gram7 box18972_5_gram12
private theorem box18972_5_gram6_checked : box18972_5_gram6.checkToFrom row18972Orientation.signs (fun _ => false) box18972_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box18972_5_gram6_run box18972_5_gram6_left_eq box18972_5_gram6_right_eq box18972_5_gram7_checked box18972_5_gram12_checked

def box18972_5_gram4 : Tree 12 := .split 17 0x4271502121303210653260322130321091b472532153213032102153a32121303210 3 10 (-74399504580531) box18972_5_gram5 box18972_5_gram6
private theorem box18972_5_gram4_checked : box18972_5_gram4.checkToFrom row18972Orientation.signs (fun _ => false) box18972_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box18972_5_gram4_run box18972_5_gram4_left_eq box18972_5_gram4_right_eq box18972_5_gram5_checked box18972_5_gram6_checked

def box18972_5_gram0 : Tree 12 := .split 22 0x4231213032102153213032102153213032102153435142512130321072a5a1759563215365a2547121303210 1 10 (126730534193159) box18972_5_gram1 box18972_5_gram4
private theorem box18972_5_gram0_checked : box18972_5_gram0.checkToFrom row18972Orientation.signs (fun _ => false) box18972_5_start = true :=
  Tree.checkToFrom_split_eq box18972_5_gram0_run box18972_5_gram0_left_eq box18972_5_gram0_right_eq box18972_5_gram1_checked box18972_5_gram4_checked

def box18972_5 : CoherenceTree 12 := .box box18972_5_gram0

theorem box18972_5_checked : box18972_5.withAngles row18972Pattern row18972Orientation.signs row18972Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18972Pattern) (s := row18972Orientation.signs) (cuts := row18972Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box18972_5_gram0)
    box18972_5_start_eq box18972_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
