module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12806Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12806Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12806 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12806_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12806Pattern row12806Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box12806_0_start : Option (Grid 12) := box12806_0_startRows.map Grid.ofRows
private theorem box12806_0_start_eq : (some (angleStart row12806Pattern row12806Cuts (203787883138514, 204157319045446))) = box12806_0_start := by decide +kernel

private def box12806_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_0_start.bind (run row12806Orientation.signs 5 0x3210213032102130b1a4))).map Grid.toRows)
private def box12806_0_gram0_run0 : Option (Grid 12) := box12806_0_gram0_run0Rows.map Grid.ofRows
private theorem box12806_0_gram0_run0_eq : (box12806_0_start.bind (run row12806Orientation.signs 5 0x3210213032102130b1a4)) = box12806_0_gram0_run0 := by decide +kernel

private theorem box12806_0_gram0_run : box12806_0_start.bind (run row12806Orientation.signs 5 0x3210213032102130b1a4) = box12806_0_gram0_run0 :=
  box12806_0_gram0_run0_eq

private def box12806_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_0_gram0_run0 0 0 3 4 (108883598559678) false).map Grid.toRows)
private def box12806_0_gram0_left : Option (Grid 12) := box12806_0_gram0_leftRows.map Grid.ofRows
private theorem box12806_0_gram0_left_eq : splitChild? row12806Orientation.signs box12806_0_gram0_run0 0 0 3 4 (108883598559678) false = box12806_0_gram0_left := by decide +kernel

private def box12806_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_0_gram0_run0 0 0 3 4 (108883598559678) true).map Grid.toRows)
private def box12806_0_gram0_right : Option (Grid 12) := box12806_0_gram0_rightRows.map Grid.ofRows
private theorem box12806_0_gram0_right_eq : splitChild? row12806Orientation.signs box12806_0_gram0_run0 0 0 3 4 (108883598559678) true = box12806_0_gram0_right := by decide +kernel

private theorem box12806_0_gram1_run : box12806_0_gram0_left.bind (run row12806Orientation.signs 0 0x0) = box12806_0_gram0_left :=
  run_from_zero row12806Orientation.signs 0 box12806_0_gram0_left

private def box12806_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_0_gram0_left 0 0 3 11 (-108883598559678) false).map Grid.toRows)
private def box12806_0_gram1_left : Option (Grid 12) := box12806_0_gram1_leftRows.map Grid.ofRows
private theorem box12806_0_gram1_left_eq : splitChild? row12806Orientation.signs box12806_0_gram0_left 0 0 3 11 (-108883598559678) false = box12806_0_gram1_left := by decide +kernel

private def box12806_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_0_gram0_left 0 0 3 11 (-108883598559678) true).map Grid.toRows)
private def box12806_0_gram1_right : Option (Grid 12) := box12806_0_gram1_rightRows.map Grid.ofRows
private theorem box12806_0_gram1_right_eq : splitChild? row12806Orientation.signs box12806_0_gram0_left 0 0 3 11 (-108883598559678) true = box12806_0_gram1_right := by decide +kernel

private theorem box12806_0_gram2_run : box12806_0_gram1_left.bind (run row12806Orientation.signs 0 0x0) = box12806_0_gram1_left :=
  run_from_zero row12806Orientation.signs 0 box12806_0_gram1_left

private def box12806_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_0_gram1_left 0 0 3 4 (61246738316794) false).map Grid.toRows)
private def box12806_0_gram2_left : Option (Grid 12) := box12806_0_gram2_leftRows.map Grid.ofRows
private theorem box12806_0_gram2_left_eq : splitChild? row12806Orientation.signs box12806_0_gram1_left 0 0 3 4 (61246738316794) false = box12806_0_gram2_left := by decide +kernel

private def box12806_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_0_gram1_left 0 0 3 4 (61246738316794) true).map Grid.toRows)
private def box12806_0_gram2_right : Option (Grid 12) := box12806_0_gram2_rightRows.map Grid.ofRows
private theorem box12806_0_gram2_right_eq : splitChild? row12806Orientation.signs box12806_0_gram1_left 0 0 3 4 (61246738316794) true = box12806_0_gram2_right := by decide +kernel

private def box12806_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_0_gram2_left.bind (run row12806Orientation.signs 2 0x81434031))).map Grid.toRows)
private def box12806_0_gram3_run0 : Option (Grid 12) := box12806_0_gram3_run0Rows.map Grid.ofRows
private theorem box12806_0_gram3_run0_eq : (box12806_0_gram2_left.bind (run row12806Orientation.signs 2 0x81434031)) = box12806_0_gram3_run0 := by decide +kernel

private theorem box12806_0_gram3_run : box12806_0_gram2_left.bind (run row12806Orientation.signs 2 0x81434031) = box12806_0_gram3_run0 :=
  box12806_0_gram3_run0_eq

private def box12806_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_0_gram3_run0 0 0 3 11 (-156520458802562) false).map Grid.toRows)
private def box12806_0_gram3_left : Option (Grid 12) := box12806_0_gram3_leftRows.map Grid.ofRows
private theorem box12806_0_gram3_left_eq : splitChild? row12806Orientation.signs box12806_0_gram3_run0 0 0 3 11 (-156520458802562) false = box12806_0_gram3_left := by decide +kernel

private def box12806_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_0_gram3_run0 0 0 3 11 (-156520458802562) true).map Grid.toRows)
private def box12806_0_gram3_right : Option (Grid 12) := box12806_0_gram3_rightRows.map Grid.ofRows
private theorem box12806_0_gram3_right_eq : splitChild? row12806Orientation.signs box12806_0_gram3_run0 0 0 3 11 (-156520458802562) true = box12806_0_gram3_right := by decide +kernel

private def box12806_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_0_gram3_left.bind (run row12806Orientation.signs 32 0x409884b78094409390838753905274b1b7a1b1875087927684a59785938553b4b7a4a154875374b172a1537175ba85b784b771b451b470b4b17487b3b17374b1b7a1b183b04375ba74ba81b787b3b073b7a151bab1837083814353b487b384b3b783))).map Grid.toRows)
private def box12806_0_gram4_run0 : Option (Grid 12) := box12806_0_gram4_run0Rows.map Grid.ofRows
private theorem box12806_0_gram4_run0_eq : (box12806_0_gram3_left.bind (run row12806Orientation.signs 32 0x409884b78094409390838753905274b1b7a1b1875087927684a59785938553b4b7a4a154875374b172a1537175ba85b784b771b451b470b4b17487b3b17374b1b7a1b183b04375ba74ba81b787b3b073b7a151bab1837083814353b487b384b3b783)) = box12806_0_gram4_run0 := by decide +kernel

private def box12806_0_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_0_gram4_run0.bind (run row12806Orientation.signs 17 0x409884b78094409390838753905274b1b7a1b1875087927684a59785938553b4b7a4))).map Grid.toRows)
private def box12806_0_gram4_run32 : Option (Grid 12) := box12806_0_gram4_run32Rows.map Grid.ofRows
private theorem box12806_0_gram4_run32_eq : (box12806_0_gram4_run0.bind (run row12806Orientation.signs 17 0x409884b78094409390838753905274b1b7a1b1875087927684a59785938553b4b7a4)) = box12806_0_gram4_run32 := by decide +kernel

private theorem box12806_0_gram4_run : box12806_0_gram3_left.bind (run row12806Orientation.signs 49 0x409884b78094409390838753905274b1b7a1b1875087927684a59785938553b4b7a4a154875374b172a1537175ba85b784b771b451b470b4b17487b3b17374b1b7a1b183b04375ba74ba81b787b3b073b7a151bab1837083814353b487b384b3b783) = box12806_0_gram4_run32 :=
  run_from_eq row12806Orientation.signs 32 17 0x409884b78094409390838753905274b1b7a1b1875087927684a59785938553b4b7a4a154875374b172a1537175ba85b784b771b451b470b4b17487b3b17374b1b7a1b183b04375ba74ba81b787b3b073b7a151bab1837083814353b487b384b3b783 box12806_0_gram4_run0_eq (box12806_0_gram4_run32_eq)

def box12806_0_gram4 : Tree 12 := .close 49 0x409884b78094409390838753905274b1b7a1b1875087927684a59785938553b4b7a4a154875374b172a1537175ba85b784b771b451b470b4b17487b3b17374b1b7a1b183b04375ba74ba81b787b3b073b7a151bab1837083814353b487b384b3b783
private theorem box12806_0_gram4_checked : box12806_0_gram4.checkToFrom row12806Orientation.signs (fun _ => false) box12806_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box12806_0_gram4_run (by decide +kernel)

private def box12806_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_0_gram3_right.bind (run row12806Orientation.signs 32 0x21a77296a2b5978521b4a15487b3b183925372534253b342b24143212130321085b742b5938532b421b487b3b1834253b243b7a132402130321085b781b742b5215487b3b183b7a1b2a142ba81b753b451b487b3b1838143b7a1b2a153ba51ba85b4a3b484b3b183))).map Grid.toRows)
private def box12806_0_gram5_run0 : Option (Grid 12) := box12806_0_gram5_run0Rows.map Grid.ofRows
private theorem box12806_0_gram5_run0_eq : (box12806_0_gram3_right.bind (run row12806Orientation.signs 32 0x21a77296a2b5978521b4a15487b3b183925372534253b342b24143212130321085b742b5938532b421b487b3b1834253b243b7a132402130321085b781b742b5215487b3b183b7a1b2a142ba81b753b451b487b3b1838143b7a1b2a153ba51ba85b4a3b484b3b183)) = box12806_0_gram5_run0 := by decide +kernel

private def box12806_0_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_0_gram5_run0.bind (run row12806Orientation.signs 20 0x21a77296a2b5978521b4a15487b3b183925372534253b342b24143212130321085b742b5938532b4))).map Grid.toRows)
private def box12806_0_gram5_run32 : Option (Grid 12) := box12806_0_gram5_run32Rows.map Grid.ofRows
private theorem box12806_0_gram5_run32_eq : (box12806_0_gram5_run0.bind (run row12806Orientation.signs 20 0x21a77296a2b5978521b4a15487b3b183925372534253b342b24143212130321085b742b5938532b4)) = box12806_0_gram5_run32 := by decide +kernel

private theorem box12806_0_gram5_run : box12806_0_gram3_right.bind (run row12806Orientation.signs 52 0x21a77296a2b5978521b4a15487b3b183925372534253b342b24143212130321085b742b5938532b421b487b3b1834253b243b7a132402130321085b781b742b5215487b3b183b7a1b2a142ba81b753b451b487b3b1838143b7a1b2a153ba51ba85b4a3b484b3b183) = box12806_0_gram5_run32 :=
  run_from_eq row12806Orientation.signs 32 20 0x21a77296a2b5978521b4a15487b3b183925372534253b342b24143212130321085b742b5938532b421b487b3b1834253b243b7a132402130321085b781b742b5215487b3b183b7a1b2a142ba81b753b451b487b3b1838143b7a1b2a153ba51ba85b4a3b484b3b183 box12806_0_gram5_run0_eq (box12806_0_gram5_run32_eq)

def box12806_0_gram5 : Tree 12 := .close 52 0x21a77296a2b5978521b4a15487b3b183925372534253b342b24143212130321085b742b5938532b421b487b3b1834253b243b7a132402130321085b781b742b5215487b3b183b7a1b2a142ba81b753b451b487b3b1838143b7a1b2a153ba51ba85b4a3b484b3b183
private theorem box12806_0_gram5_checked : box12806_0_gram5.checkToFrom row12806Orientation.signs (fun _ => false) box12806_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box12806_0_gram5_run (by decide +kernel)

def box12806_0_gram3 : Tree 12 := .split 2 0x81434031 3 11 (-156520458802562) box12806_0_gram4 box12806_0_gram5
private theorem box12806_0_gram3_checked : box12806_0_gram3.checkToFrom row12806Orientation.signs (fun _ => false) box12806_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box12806_0_gram3_run box12806_0_gram3_left_eq box12806_0_gram3_right_eq box12806_0_gram4_checked box12806_0_gram5_checked

private def box12806_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_0_gram2_right.bind (run row12806Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12806_0_gram6_run0 : Option (Grid 12) := box12806_0_gram6_run0Rows.map Grid.ofRows
private theorem box12806_0_gram6_run0_eq : (box12806_0_gram2_right.bind (run row12806Orientation.signs 2 0x43204031)) = box12806_0_gram6_run0 := by decide +kernel

private theorem box12806_0_gram6_run : box12806_0_gram2_right.bind (run row12806Orientation.signs 2 0x43204031) = box12806_0_gram6_run0 :=
  box12806_0_gram6_run0_eq

def box12806_0_gram6 : Tree 12 := .close 2 0x43204031
private theorem box12806_0_gram6_checked : box12806_0_gram6.checkToFrom row12806Orientation.signs (fun _ => false) box12806_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box12806_0_gram6_run (by decide +kernel)

def box12806_0_gram2 : Tree 12 := .split 0 0x0 3 4 (61246738316794) box12806_0_gram3 box12806_0_gram6
private theorem box12806_0_gram2_checked : box12806_0_gram2.checkToFrom row12806Orientation.signs (fun _ => false) box12806_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box12806_0_gram2_run box12806_0_gram2_left_eq box12806_0_gram2_right_eq box12806_0_gram3_checked box12806_0_gram6_checked

private def box12806_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_0_gram1_right.bind (run row12806Orientation.signs 1 0xb083))).map Grid.toRows)
private def box12806_0_gram7_run0 : Option (Grid 12) := box12806_0_gram7_run0Rows.map Grid.ofRows
private theorem box12806_0_gram7_run0_eq : (box12806_0_gram1_right.bind (run row12806Orientation.signs 1 0xb083)) = box12806_0_gram7_run0 := by decide +kernel

private theorem box12806_0_gram7_run : box12806_0_gram1_right.bind (run row12806Orientation.signs 1 0xb083) = box12806_0_gram7_run0 :=
  box12806_0_gram7_run0_eq

private def box12806_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_0_gram7_run0 0 0 3 4 (61246738316794) false).map Grid.toRows)
private def box12806_0_gram7_left : Option (Grid 12) := box12806_0_gram7_leftRows.map Grid.ofRows
private theorem box12806_0_gram7_left_eq : splitChild? row12806Orientation.signs box12806_0_gram7_run0 0 0 3 4 (61246738316794) false = box12806_0_gram7_left := by decide +kernel

private def box12806_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_0_gram7_run0 0 0 3 4 (61246738316794) true).map Grid.toRows)
private def box12806_0_gram7_right : Option (Grid 12) := box12806_0_gram7_rightRows.map Grid.ofRows
private theorem box12806_0_gram7_right_eq : splitChild? row12806Orientation.signs box12806_0_gram7_run0 0 0 3 4 (61246738316794) true = box12806_0_gram7_right := by decide +kernel

private def box12806_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_0_gram7_left.bind (run row12806Orientation.signs 27 0x312032b421b4b18342535362b342324042b5b24342bab2436592321042ba53b4b24321a053ba42baa3b4a0b4b2438143b043a0414031))).map Grid.toRows)
private def box12806_0_gram8_run0 : Option (Grid 12) := box12806_0_gram8_run0Rows.map Grid.ofRows
private theorem box12806_0_gram8_run0_eq : (box12806_0_gram7_left.bind (run row12806Orientation.signs 27 0x312032b421b4b18342535362b342324042b5b24342bab2436592321042ba53b4b24321a053ba42baa3b4a0b4b2438143b043a0414031)) = box12806_0_gram8_run0 := by decide +kernel

private theorem box12806_0_gram8_run : box12806_0_gram7_left.bind (run row12806Orientation.signs 27 0x312032b421b4b18342535362b342324042b5b24342bab2436592321042ba53b4b24321a053ba42baa3b4a0b4b2438143b043a0414031) = box12806_0_gram8_run0 :=
  box12806_0_gram8_run0_eq

def box12806_0_gram8 : Tree 12 := .close 27 0x312032b421b4b18342535362b342324042b5b24342bab2436592321042ba53b4b24321a053ba42baa3b4a0b4b2438143b043a0414031
private theorem box12806_0_gram8_checked : box12806_0_gram8.checkToFrom row12806Orientation.signs (fun _ => false) box12806_0_gram7_left = true :=
  Tree.checkToFrom_close_eq box12806_0_gram8_run (by decide +kernel)

private def box12806_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_0_gram7_right.bind (run row12806Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12806_0_gram9_run0 : Option (Grid 12) := box12806_0_gram9_run0Rows.map Grid.ofRows
private theorem box12806_0_gram9_run0_eq : (box12806_0_gram7_right.bind (run row12806Orientation.signs 2 0x43204031)) = box12806_0_gram9_run0 := by decide +kernel

private theorem box12806_0_gram9_run : box12806_0_gram7_right.bind (run row12806Orientation.signs 2 0x43204031) = box12806_0_gram9_run0 :=
  box12806_0_gram9_run0_eq

def box12806_0_gram9 : Tree 12 := .close 2 0x43204031
private theorem box12806_0_gram9_checked : box12806_0_gram9.checkToFrom row12806Orientation.signs (fun _ => false) box12806_0_gram7_right = true :=
  Tree.checkToFrom_close_eq box12806_0_gram9_run (by decide +kernel)

def box12806_0_gram7 : Tree 12 := .split 1 0xb083 3 4 (61246738316794) box12806_0_gram8 box12806_0_gram9
private theorem box12806_0_gram7_checked : box12806_0_gram7.checkToFrom row12806Orientation.signs (fun _ => false) box12806_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box12806_0_gram7_run box12806_0_gram7_left_eq box12806_0_gram7_right_eq box12806_0_gram8_checked box12806_0_gram9_checked

def box12806_0_gram1 : Tree 12 := .split 0 0x0 3 11 (-108883598559678) box12806_0_gram2 box12806_0_gram7
private theorem box12806_0_gram1_checked : box12806_0_gram1.checkToFrom row12806Orientation.signs (fun _ => false) box12806_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box12806_0_gram1_run box12806_0_gram1_left_eq box12806_0_gram1_right_eq box12806_0_gram2_checked box12806_0_gram7_checked

private def box12806_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_0_gram0_right.bind (run row12806Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12806_0_gram10_run0 : Option (Grid 12) := box12806_0_gram10_run0Rows.map Grid.ofRows
private theorem box12806_0_gram10_run0_eq : (box12806_0_gram0_right.bind (run row12806Orientation.signs 1 0x3041)) = box12806_0_gram10_run0 := by decide +kernel

private theorem box12806_0_gram10_run : box12806_0_gram0_right.bind (run row12806Orientation.signs 1 0x3041) = box12806_0_gram10_run0 :=
  box12806_0_gram10_run0_eq

def box12806_0_gram10 : Tree 12 := .close 1 0x3041
private theorem box12806_0_gram10_checked : box12806_0_gram10.checkToFrom row12806Orientation.signs (fun _ => false) box12806_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box12806_0_gram10_run (by decide +kernel)

def box12806_0_gram0 : Tree 12 := .split 5 0x3210213032102130b1a4 3 4 (108883598559678) box12806_0_gram1 box12806_0_gram10
private theorem box12806_0_gram0_checked : box12806_0_gram0.checkToFrom row12806Orientation.signs (fun _ => false) box12806_0_start = true :=
  Tree.checkToFrom_split_eq box12806_0_gram0_run box12806_0_gram0_left_eq box12806_0_gram0_right_eq box12806_0_gram1_checked box12806_0_gram10_checked

def box12806_0 : CoherenceTree 12 := .box box12806_0_gram0

theorem box12806_0_checked : box12806_0.withAngles row12806Pattern row12806Orientation.signs row12806Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12806Pattern) (s := row12806Orientation.signs) (cuts := row12806Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box12806_0_gram0)
    box12806_0_start_eq box12806_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
