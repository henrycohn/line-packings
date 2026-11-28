module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11157Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11157Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11157 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11157_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11157Pattern row11157Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box11157_7_start : Option (Grid 12) := box11157_7_startRows.map Grid.ofRows
private theorem box11157_7_start_eq : (some (angleStart row11157Pattern row11157Cuts (207112806300908, 207482242207841))) = box11157_7_start := by decide +kernel

private def box11157_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_7_start.bind (run row11157Orientation.signs 4 0x95a895ba84a9a385))).map Grid.toRows)
private def box11157_7_gram0_run0 : Option (Grid 12) := box11157_7_gram0_run0Rows.map Grid.ofRows
private theorem box11157_7_gram0_run0_eq : (box11157_7_start.bind (run row11157Orientation.signs 4 0x95a895ba84a9a385)) = box11157_7_gram0_run0 := by decide +kernel

private theorem box11157_7_gram0_run : box11157_7_start.bind (run row11157Orientation.signs 4 0x95a895ba84a9a385) = box11157_7_gram0_run0 :=
  box11157_7_gram0_run0_eq

private def box11157_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_7_gram0_run0 0 0 4 8 (97770937823863) false).map Grid.toRows)
private def box11157_7_gram0_left : Option (Grid 12) := box11157_7_gram0_leftRows.map Grid.ofRows
private theorem box11157_7_gram0_left_eq : splitChild? row11157Orientation.signs box11157_7_gram0_run0 0 0 4 8 (97770937823863) false = box11157_7_gram0_left := by decide +kernel

private def box11157_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_7_gram0_run0 0 0 4 8 (97770937823863) true).map Grid.toRows)
private def box11157_7_gram0_right : Option (Grid 12) := box11157_7_gram0_rightRows.map Grid.ofRows
private theorem box11157_7_gram0_right_eq : splitChild? row11157Orientation.signs box11157_7_gram0_run0 0 0 4 8 (97770937823863) true = box11157_7_gram0_right := by decide +kernel

private theorem box11157_7_gram1_run : box11157_7_gram0_left.bind (run row11157Orientation.signs 0 0x0) = box11157_7_gram0_left :=
  run_from_zero row11157Orientation.signs 0 box11157_7_gram0_left

private def box11157_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_7_gram0_left 0 0 4 8 (60544172342888) false).map Grid.toRows)
private def box11157_7_gram1_left : Option (Grid 12) := box11157_7_gram1_leftRows.map Grid.ofRows
private theorem box11157_7_gram1_left_eq : splitChild? row11157Orientation.signs box11157_7_gram0_left 0 0 4 8 (60544172342888) false = box11157_7_gram1_left := by decide +kernel

private def box11157_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_7_gram0_left 0 0 4 8 (60544172342888) true).map Grid.toRows)
private def box11157_7_gram1_right : Option (Grid 12) := box11157_7_gram1_rightRows.map Grid.ofRows
private theorem box11157_7_gram1_right_eq : splitChild? row11157Orientation.signs box11157_7_gram0_left 0 0 4 8 (60544172342888) true = box11157_7_gram1_right := by decide +kernel

private def box11157_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_7_gram1_left.bind (run row11157Orientation.signs 5 0xb4a8b4a5b48554a85498))).map Grid.toRows)
private def box11157_7_gram2_run0 : Option (Grid 12) := box11157_7_gram2_run0Rows.map Grid.ofRows
private theorem box11157_7_gram2_run0_eq : (box11157_7_gram1_left.bind (run row11157Orientation.signs 5 0xb4a8b4a5b48554a85498)) = box11157_7_gram2_run0 := by decide +kernel

private theorem box11157_7_gram2_run : box11157_7_gram1_left.bind (run row11157Orientation.signs 5 0xb4a8b4a5b48554a85498) = box11157_7_gram2_run0 :=
  box11157_7_gram2_run0_eq

def box11157_7_gram2 : Tree 12 := .close 5 0xb4a8b4a5b48554a85498
private theorem box11157_7_gram2_checked : box11157_7_gram2.checkToFrom row11157Orientation.signs (fun _ => false) box11157_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box11157_7_gram2_run (by decide +kernel)

private def box11157_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_7_gram1_right.bind (run row11157Orientation.signs 24 0xb964b671b9a8b6a8b4a884b5b4a5b1a4a984a684b14284ba54bab4a8b4a5b48554a85498a197a7b9b9a895a88694a984))).map Grid.toRows)
private def box11157_7_gram3_run0 : Option (Grid 12) := box11157_7_gram3_run0Rows.map Grid.ofRows
private theorem box11157_7_gram3_run0_eq : (box11157_7_gram1_right.bind (run row11157Orientation.signs 24 0xb964b671b9a8b6a8b4a884b5b4a5b1a4a984a684b14284ba54bab4a8b4a5b48554a85498a197a7b9b9a895a88694a984)) = box11157_7_gram3_run0 := by decide +kernel

private theorem box11157_7_gram3_run : box11157_7_gram1_right.bind (run row11157Orientation.signs 24 0xb964b671b9a8b6a8b4a884b5b4a5b1a4a984a684b14284ba54bab4a8b4a5b48554a85498a197a7b9b9a895a88694a984) = box11157_7_gram3_run0 :=
  box11157_7_gram3_run0_eq

def box11157_7_gram3 : Tree 12 := .close 24 0xb964b671b9a8b6a8b4a884b5b4a5b1a4a984a684b14284ba54bab4a8b4a5b48554a85498a197a7b9b9a895a88694a984
private theorem box11157_7_gram3_checked : box11157_7_gram3.checkToFrom row11157Orientation.signs (fun _ => false) box11157_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box11157_7_gram3_run (by decide +kernel)

def box11157_7_gram1 : Tree 12 := .split 0 0x0 4 8 (60544172342888) box11157_7_gram2 box11157_7_gram3
private theorem box11157_7_gram1_checked : box11157_7_gram1.checkToFrom row11157Orientation.signs (fun _ => false) box11157_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box11157_7_gram1_run box11157_7_gram1_left_eq box11157_7_gram1_right_eq box11157_7_gram2_checked box11157_7_gram3_checked

private def box11157_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_7_gram0_right.bind (run row11157Orientation.signs 32 0x6085607575b4869465848073507370537062654260425042876160314031431087b974b972b9b9a8b4a854a881a68496538643864286b485637574658694a984a684658492846184826482548163403181a68496548643864286a685637543658694a684658463a884968694849686948254))).map Grid.toRows)
private def box11157_7_gram4_run0 : Option (Grid 12) := box11157_7_gram4_run0Rows.map Grid.ofRows
private theorem box11157_7_gram4_run0_eq : (box11157_7_gram0_right.bind (run row11157Orientation.signs 32 0x6085607575b4869465848073507370537062654260425042876160314031431087b974b972b9b9a8b4a854a881a68496538643864286b485637574658694a984a684658492846184826482548163403181a68496548643864286a685637543658694a684658463a884968694849686948254)) = box11157_7_gram4_run0 := by decide +kernel

private def box11157_7_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_7_gram4_run0.bind (run row11157Orientation.signs 25 0x6085607575b4869465848073507370537062654260425042876160314031431087b974b972b9b9a8b4a854a881a684965386))).map Grid.toRows)
private def box11157_7_gram4_run32 : Option (Grid 12) := box11157_7_gram4_run32Rows.map Grid.ofRows
private theorem box11157_7_gram4_run32_eq : (box11157_7_gram4_run0.bind (run row11157Orientation.signs 25 0x6085607575b4869465848073507370537062654260425042876160314031431087b974b972b9b9a8b4a854a881a684965386)) = box11157_7_gram4_run32 := by decide +kernel

private theorem box11157_7_gram4_run : box11157_7_gram0_right.bind (run row11157Orientation.signs 57 0x6085607575b4869465848073507370537062654260425042876160314031431087b974b972b9b9a8b4a854a881a68496538643864286b485637574658694a984a684658492846184826482548163403181a68496548643864286a685637543658694a684658463a884968694849686948254) = box11157_7_gram4_run32 :=
  run_from_eq row11157Orientation.signs 32 25 0x6085607575b4869465848073507370537062654260425042876160314031431087b974b972b9b9a8b4a854a881a68496538643864286b485637574658694a984a684658492846184826482548163403181a68496548643864286a685637543658694a684658463a884968694849686948254 box11157_7_gram4_run0_eq (box11157_7_gram4_run32_eq)

def box11157_7_gram4 : Tree 12 := .close 57 0x6085607575b4869465848073507370537062654260425042876160314031431087b974b972b9b9a8b4a854a881a68496538643864286b485637574658694a984a684658492846184826482548163403181a68496548643864286a685637543658694a684658463a884968694849686948254
private theorem box11157_7_gram4_checked : box11157_7_gram4.checkToFrom row11157Orientation.signs (fun _ => false) box11157_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box11157_7_gram4_run (by decide +kernel)

def box11157_7_gram0 : Tree 12 := .split 4 0x95a895ba84a9a385 4 8 (97770937823863) box11157_7_gram1 box11157_7_gram4
private theorem box11157_7_gram0_checked : box11157_7_gram0.checkToFrom row11157Orientation.signs (fun _ => false) box11157_7_start = true :=
  Tree.checkToFrom_split_eq box11157_7_gram0_run box11157_7_gram0_left_eq box11157_7_gram0_right_eq box11157_7_gram1_checked box11157_7_gram4_checked

def box11157_7 : CoherenceTree 12 := .box box11157_7_gram0

theorem box11157_7_checked : box11157_7.withAngles row11157Pattern row11157Orientation.signs row11157Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11157Pattern) (s := row11157Orientation.signs) (cuts := row11157Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box11157_7_gram0)
    box11157_7_start_eq box11157_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
