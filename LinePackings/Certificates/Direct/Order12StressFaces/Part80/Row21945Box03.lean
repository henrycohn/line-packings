module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21945Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21945Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21945 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21945_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21945Pattern row21945Cuts (206743370393976, 207482242207841)))).map Grid.toRows)
private def box21945_3_start : Option (Grid 12) := box21945_3_startRows.map Grid.ofRows
private theorem box21945_3_start_eq : (some (angleStart row21945Pattern row21945Cuts (206743370393976, 207482242207841))) = box21945_3_start := by decide +kernel

private def box21945_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_3_start.bind (run row21945Orientation.signs 7 0x2130321070642153325185312130))).map Grid.toRows)
private def box21945_3_gram0_run0 : Option (Grid 12) := box21945_3_gram0_run0Rows.map Grid.ofRows
private theorem box21945_3_gram0_run0_eq : (box21945_3_start.bind (run row21945Orientation.signs 7 0x2130321070642153325185312130)) = box21945_3_gram0_run0 := by decide +kernel

private theorem box21945_3_gram0_run : box21945_3_start.bind (run row21945Orientation.signs 7 0x2130321070642153325185312130) = box21945_3_gram0_run0 :=
  box21945_3_gram0_run0_eq

private def box21945_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_3_gram0_run0 0 0 1 2 (83610916960356) false).map Grid.toRows)
private def box21945_3_gram0_left : Option (Grid 12) := box21945_3_gram0_leftRows.map Grid.ofRows
private theorem box21945_3_gram0_left_eq : splitChild? row21945Orientation.signs box21945_3_gram0_run0 0 0 1 2 (83610916960356) false = box21945_3_gram0_left := by decide +kernel

private def box21945_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_3_gram0_run0 0 0 1 2 (83610916960356) true).map Grid.toRows)
private def box21945_3_gram0_right : Option (Grid 12) := box21945_3_gram0_rightRows.map Grid.ofRows
private theorem box21945_3_gram0_right_eq : splitChild? row21945Orientation.signs box21945_3_gram0_run0 0 0 1 2 (83610916960356) true = box21945_3_gram0_right := by decide +kernel

private def box21945_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_3_gram0_left.bind (run row21945Orientation.signs 31 0x94609043607261427042435140519460a5867164215390436072704254324351405165416142543285715321432150219460215361726072704232515321))).map Grid.toRows)
private def box21945_3_gram1_run0 : Option (Grid 12) := box21945_3_gram1_run0Rows.map Grid.ofRows
private theorem box21945_3_gram1_run0_eq : (box21945_3_gram0_left.bind (run row21945Orientation.signs 31 0x94609043607261427042435140519460a5867164215390436072704254324351405165416142543285715321432150219460215361726072704232515321)) = box21945_3_gram1_run0 := by decide +kernel

private theorem box21945_3_gram1_run : box21945_3_gram0_left.bind (run row21945Orientation.signs 31 0x94609043607261427042435140519460a5867164215390436072704254324351405165416142543285715321432150219460215361726072704232515321) = box21945_3_gram1_run0 :=
  box21945_3_gram1_run0_eq

private def box21945_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_3_gram1_run0 0 0 1 2 (66453294225084) false).map Grid.toRows)
private def box21945_3_gram1_left : Option (Grid 12) := box21945_3_gram1_leftRows.map Grid.ofRows
private theorem box21945_3_gram1_left_eq : splitChild? row21945Orientation.signs box21945_3_gram1_run0 0 0 1 2 (66453294225084) false = box21945_3_gram1_left := by decide +kernel

private def box21945_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_3_gram1_run0 0 0 1 2 (66453294225084) true).map Grid.toRows)
private def box21945_3_gram1_right : Option (Grid 12) := box21945_3_gram1_rightRows.map Grid.ofRows
private theorem box21945_3_gram1_right_eq : splitChild? row21945Orientation.signs box21945_3_gram1_run0 0 0 1 2 (66453294225084) true = box21945_3_gram1_right := by decide +kernel

private def box21945_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_3_gram1_left.bind (run row21945Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21945_3_gram2_run0 : Option (Grid 12) := box21945_3_gram2_run0Rows.map Grid.ofRows
private theorem box21945_3_gram2_run0_eq : (box21945_3_gram1_left.bind (run row21945Orientation.signs 2 0x31203251)) = box21945_3_gram2_run0 := by decide +kernel

private theorem box21945_3_gram2_run : box21945_3_gram1_left.bind (run row21945Orientation.signs 2 0x31203251) = box21945_3_gram2_run0 :=
  box21945_3_gram2_run0_eq

def box21945_3_gram2 : Tree 12 := .close 2 0x31203251
private theorem box21945_3_gram2_checked : box21945_3_gram2.checkToFrom row21945Orientation.signs (fun _ => false) box21945_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box21945_3_gram2_run (by decide +kernel)

private def box21945_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_3_gram1_right.bind (run row21945Orientation.signs 32 0x40a9a096a9b5a0659460a94095baa5b9a586a9b5a0659543904385719460a94095baa5b9a586a086a065954390438532753286718571827165419460a9409510a086a06571649143a04390436072734261427042803282714051654154215321432150213210))).map Grid.toRows)
private def box21945_3_gram3_run0 : Option (Grid 12) := box21945_3_gram3_run0Rows.map Grid.ofRows
private theorem box21945_3_gram3_run0_eq : (box21945_3_gram1_right.bind (run row21945Orientation.signs 32 0x40a9a096a9b5a0659460a94095baa5b9a586a9b5a0659543904385719460a94095baa5b9a586a086a065954390438532753286718571827165419460a9409510a086a06571649143a04390436072734261427042803282714051654154215321432150213210)) = box21945_3_gram3_run0 := by decide +kernel

private def box21945_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_3_gram3_run0.bind (run row21945Orientation.signs 19 0x40a9a096a9b5a0659460a94095baa5b9a586a9b5a0659543904385719460a94095baa5b9a586))).map Grid.toRows)
private def box21945_3_gram3_run32 : Option (Grid 12) := box21945_3_gram3_run32Rows.map Grid.ofRows
private theorem box21945_3_gram3_run32_eq : (box21945_3_gram3_run0.bind (run row21945Orientation.signs 19 0x40a9a096a9b5a0659460a94095baa5b9a586a9b5a0659543904385719460a94095baa5b9a586)) = box21945_3_gram3_run32 := by decide +kernel

private theorem box21945_3_gram3_run : box21945_3_gram1_right.bind (run row21945Orientation.signs 51 0x40a9a096a9b5a0659460a94095baa5b9a586a9b5a0659543904385719460a94095baa5b9a586a086a065954390438532753286718571827165419460a9409510a086a06571649143a04390436072734261427042803282714051654154215321432150213210) = box21945_3_gram3_run32 :=
  run_from_eq row21945Orientation.signs 32 19 0x40a9a096a9b5a0659460a94095baa5b9a586a9b5a0659543904385719460a94095baa5b9a586a086a065954390438532753286718571827165419460a9409510a086a06571649143a04390436072734261427042803282714051654154215321432150213210 box21945_3_gram3_run0_eq (box21945_3_gram3_run32_eq)

def box21945_3_gram3 : Tree 12 := .close 51 0x40a9a096a9b5a0659460a94095baa5b9a586a9b5a0659543904385719460a94095baa5b9a586a086a065954390438532753286718571827165419460a9409510a086a06571649143a04390436072734261427042803282714051654154215321432150213210
private theorem box21945_3_gram3_checked : box21945_3_gram3.checkToFrom row21945Orientation.signs (fun _ => false) box21945_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box21945_3_gram3_run (by decide +kernel)

def box21945_3_gram1 : Tree 12 := .split 31 0x94609043607261427042435140519460a5867164215390436072704254324351405165416142543285715321432150219460215361726072704232515321 1 2 (66453294225084) box21945_3_gram2 box21945_3_gram3
private theorem box21945_3_gram1_checked : box21945_3_gram1.checkToFrom row21945Orientation.signs (fun _ => false) box21945_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box21945_3_gram1_run box21945_3_gram1_left_eq box21945_3_gram1_right_eq box21945_3_gram2_checked box21945_3_gram3_checked

private def box21945_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_3_gram0_right.bind (run row21945Orientation.signs 14 0x946021303210a1866172607271426142704254324321402121303210))).map Grid.toRows)
private def box21945_3_gram4_run0 : Option (Grid 12) := box21945_3_gram4_run0Rows.map Grid.ofRows
private theorem box21945_3_gram4_run0_eq : (box21945_3_gram0_right.bind (run row21945Orientation.signs 14 0x946021303210a1866172607271426142704254324321402121303210)) = box21945_3_gram4_run0 := by decide +kernel

private theorem box21945_3_gram4_run : box21945_3_gram0_right.bind (run row21945Orientation.signs 14 0x946021303210a1866172607271426142704254324321402121303210) = box21945_3_gram4_run0 :=
  box21945_3_gram4_run0_eq

private def box21945_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_3_gram4_run0 0 0 1 2 (94401714045398) false).map Grid.toRows)
private def box21945_3_gram4_left : Option (Grid 12) := box21945_3_gram4_leftRows.map Grid.ofRows
private theorem box21945_3_gram4_left_eq : splitChild? row21945Orientation.signs box21945_3_gram4_run0 0 0 1 2 (94401714045398) false = box21945_3_gram4_left := by decide +kernel

private def box21945_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_3_gram4_run0 0 0 1 2 (94401714045398) true).map Grid.toRows)
private def box21945_3_gram4_right : Option (Grid 12) := box21945_3_gram4_rightRows.map Grid.ofRows
private theorem box21945_3_gram4_right_eq : splitChild? row21945Orientation.signs box21945_3_gram4_run0 0 0 1 2 (94401714045398) true = box21945_3_gram4_right := by decide +kernel

private def box21945_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_3_gram4_left.bind (run row21945Orientation.signs 32 0xa9b595439460a94095baa5b9a586a086a9b5a974a0549543904386718571a76197609460a5409510a086a065a15491738073904360726542734271426142704275324051a541542173215321432150213210))).map Grid.toRows)
private def box21945_3_gram5_run0 : Option (Grid 12) := box21945_3_gram5_run0Rows.map Grid.ofRows
private theorem box21945_3_gram5_run0_eq : (box21945_3_gram4_left.bind (run row21945Orientation.signs 32 0xa9b595439460a94095baa5b9a586a086a9b5a974a0549543904386718571a76197609460a5409510a086a065a15491738073904360726542734271426142704275324051a541542173215321432150213210)) = box21945_3_gram5_run0 := by decide +kernel

private def box21945_3_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_3_gram5_run0.bind (run row21945Orientation.signs 9 0xa9b595439460a94095baa5b9a586a086a9b5))).map Grid.toRows)
private def box21945_3_gram5_run32 : Option (Grid 12) := box21945_3_gram5_run32Rows.map Grid.ofRows
private theorem box21945_3_gram5_run32_eq : (box21945_3_gram5_run0.bind (run row21945Orientation.signs 9 0xa9b595439460a94095baa5b9a586a086a9b5)) = box21945_3_gram5_run32 := by decide +kernel

private theorem box21945_3_gram5_run : box21945_3_gram4_left.bind (run row21945Orientation.signs 41 0xa9b595439460a94095baa5b9a586a086a9b5a974a0549543904386718571a76197609460a5409510a086a065a15491738073904360726542734271426142704275324051a541542173215321432150213210) = box21945_3_gram5_run32 :=
  run_from_eq row21945Orientation.signs 32 9 0xa9b595439460a94095baa5b9a586a086a9b5a974a0549543904386718571a76197609460a5409510a086a065a15491738073904360726542734271426142704275324051a541542173215321432150213210 box21945_3_gram5_run0_eq (box21945_3_gram5_run32_eq)

def box21945_3_gram5 : Tree 12 := .close 41 0xa9b595439460a94095baa5b9a586a086a9b5a974a0549543904386718571a76197609460a5409510a086a065a15491738073904360726542734271426142704275324051a541542173215321432150213210
private theorem box21945_3_gram5_checked : box21945_3_gram5.checkToFrom row21945Orientation.signs (fun _ => false) box21945_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box21945_3_gram5_run (by decide +kernel)

private def box21945_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_3_gram4_right.bind (run row21945Orientation.signs 32 0xa5b9a586a9b5a974a764a75495736542867195718571657197619460a640a540a586a086a7849173807373427142614270426042853275328432813282714051654182315421732153214321502121303210))).map Grid.toRows)
private def box21945_3_gram6_run0 : Option (Grid 12) := box21945_3_gram6_run0Rows.map Grid.ofRows
private theorem box21945_3_gram6_run0_eq : (box21945_3_gram4_right.bind (run row21945Orientation.signs 32 0xa5b9a586a9b5a974a764a75495736542867195718571657197619460a640a540a586a086a7849173807373427142614270426042853275328432813282714051654182315421732153214321502121303210)) = box21945_3_gram6_run0 := by decide +kernel

private def box21945_3_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_3_gram6_run0.bind (run row21945Orientation.signs 9 0xa5b9a586a9b5a974a764a754957365428671))).map Grid.toRows)
private def box21945_3_gram6_run32 : Option (Grid 12) := box21945_3_gram6_run32Rows.map Grid.ofRows
private theorem box21945_3_gram6_run32_eq : (box21945_3_gram6_run0.bind (run row21945Orientation.signs 9 0xa5b9a586a9b5a974a764a754957365428671)) = box21945_3_gram6_run32 := by decide +kernel

private theorem box21945_3_gram6_run : box21945_3_gram4_right.bind (run row21945Orientation.signs 41 0xa5b9a586a9b5a974a764a75495736542867195718571657197619460a640a540a586a086a7849173807373427142614270426042853275328432813282714051654182315421732153214321502121303210) = box21945_3_gram6_run32 :=
  run_from_eq row21945Orientation.signs 32 9 0xa5b9a586a9b5a974a764a75495736542867195718571657197619460a640a540a586a086a7849173807373427142614270426042853275328432813282714051654182315421732153214321502121303210 box21945_3_gram6_run0_eq (box21945_3_gram6_run32_eq)

def box21945_3_gram6 : Tree 12 := .close 41 0xa5b9a586a9b5a974a764a75495736542867195718571657197619460a640a540a586a086a7849173807373427142614270426042853275328432813282714051654182315421732153214321502121303210
private theorem box21945_3_gram6_checked : box21945_3_gram6.checkToFrom row21945Orientation.signs (fun _ => false) box21945_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box21945_3_gram6_run (by decide +kernel)

def box21945_3_gram4 : Tree 12 := .split 14 0x946021303210a1866172607271426142704254324321402121303210 1 2 (94401714045398) box21945_3_gram5 box21945_3_gram6
private theorem box21945_3_gram4_checked : box21945_3_gram4.checkToFrom row21945Orientation.signs (fun _ => false) box21945_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box21945_3_gram4_run box21945_3_gram4_left_eq box21945_3_gram4_right_eq box21945_3_gram5_checked box21945_3_gram6_checked

def box21945_3_gram0 : Tree 12 := .split 7 0x2130321070642153325185312130 1 2 (83610916960356) box21945_3_gram1 box21945_3_gram4
private theorem box21945_3_gram0_checked : box21945_3_gram0.checkToFrom row21945Orientation.signs (fun _ => false) box21945_3_start = true :=
  Tree.checkToFrom_split_eq box21945_3_gram0_run box21945_3_gram0_left_eq box21945_3_gram0_right_eq box21945_3_gram1_checked box21945_3_gram4_checked

def box21945_3 : CoherenceTree 12 := .box box21945_3_gram0

theorem box21945_3_checked : box21945_3.withAngles row21945Pattern row21945Orientation.signs row21945Cuts
    (fun _ _ => false) (206743370393976, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21945Pattern) (s := row21945Orientation.signs) (cuts := row21945Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207482242207841)) (t := box21945_3_gram0)
    box21945_3_start_eq box21945_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
