module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30398Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30398Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30398 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30398_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30398Pattern row30398Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box30398_4_start : Option (Grid 12) := box30398_4_startRows.map Grid.ofRows
private theorem box30398_4_start_eq : (some (angleStart row30398Pattern row30398Cuts (206373934487043, 206743370393976))) = box30398_4_start := by decide +kernel

private def box30398_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_4_start.bind (run row30398Orientation.signs 22 0xa98772b3b6323210a8b72153ba815081408181b531b5b1a8a8b7b38781b5ba84b184b897b6976497a184b893))).map Grid.toRows)
private def box30398_4_gram0_run0 : Option (Grid 12) := box30398_4_gram0_run0Rows.map Grid.ofRows
private theorem box30398_4_gram0_run0_eq : (box30398_4_start.bind (run row30398Orientation.signs 22 0xa98772b3b6323210a8b72153ba815081408181b531b5b1a8a8b7b38781b5ba84b184b897b6976497a184b893)) = box30398_4_gram0_run0 := by decide +kernel

private theorem box30398_4_gram0_run : box30398_4_start.bind (run row30398Orientation.signs 22 0xa98772b3b6323210a8b72153ba815081408181b531b5b1a8a8b7b38781b5ba84b184b897b6976497a184b893) = box30398_4_gram0_run0 :=
  box30398_4_gram0_run0_eq

private def box30398_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_4_gram0_run0 0 0 4 7 (-94695251702709) false).map Grid.toRows)
private def box30398_4_gram0_left : Option (Grid 12) := box30398_4_gram0_leftRows.map Grid.ofRows
private theorem box30398_4_gram0_left_eq : splitChild? row30398Orientation.signs box30398_4_gram0_run0 0 0 4 7 (-94695251702709) false = box30398_4_gram0_left := by decide +kernel

private def box30398_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_4_gram0_run0 0 0 4 7 (-94695251702709) true).map Grid.toRows)
private def box30398_4_gram0_right : Option (Grid 12) := box30398_4_gram0_rightRows.map Grid.ofRows
private theorem box30398_4_gram0_right_eq : splitChild? row30398Orientation.signs box30398_4_gram0_run0 0 0 4 7 (-94695251702709) true = box30398_4_gram0_right := by decide +kernel

private def box30398_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_4_gram0_left.bind (run row30398Orientation.signs 12 0xb18771b4748171b465b3748171b4b6a47481649771b47184))).map Grid.toRows)
private def box30398_4_gram1_run0 : Option (Grid 12) := box30398_4_gram1_run0Rows.map Grid.ofRows
private theorem box30398_4_gram1_run0_eq : (box30398_4_gram0_left.bind (run row30398Orientation.signs 12 0xb18771b4748171b465b3748171b4b6a47481649771b47184)) = box30398_4_gram1_run0 := by decide +kernel

private theorem box30398_4_gram1_run : box30398_4_gram0_left.bind (run row30398Orientation.signs 12 0xb18771b4748171b465b3748171b4b6a47481649771b47184) = box30398_4_gram1_run0 :=
  box30398_4_gram1_run0_eq

private def box30398_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_4_gram1_run0 0 0 4 7 (-124058916688877) false).map Grid.toRows)
private def box30398_4_gram1_left : Option (Grid 12) := box30398_4_gram1_leftRows.map Grid.ofRows
private theorem box30398_4_gram1_left_eq : splitChild? row30398Orientation.signs box30398_4_gram1_run0 0 0 4 7 (-124058916688877) false = box30398_4_gram1_left := by decide +kernel

private def box30398_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_4_gram1_run0 0 0 4 7 (-124058916688877) true).map Grid.toRows)
private def box30398_4_gram1_right : Option (Grid 12) := box30398_4_gram1_rightRows.map Grid.ofRows
private theorem box30398_4_gram1_right_eq : splitChild? row30398Orientation.signs box30398_4_gram1_run0 0 0 4 7 (-124058916688877) true = box30398_4_gram1_right := by decide +kernel

private def box30398_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_4_gram1_left.bind (run row30398Orientation.signs 13 0x321021b9b1879187318792b632b671b4b6a47184ba74ba817481))).map Grid.toRows)
private def box30398_4_gram2_run0 : Option (Grid 12) := box30398_4_gram2_run0Rows.map Grid.ofRows
private theorem box30398_4_gram2_run0_eq : (box30398_4_gram1_left.bind (run row30398Orientation.signs 13 0x321021b9b1879187318792b632b671b4b6a47184ba74ba817481)) = box30398_4_gram2_run0 := by decide +kernel

private theorem box30398_4_gram2_run : box30398_4_gram1_left.bind (run row30398Orientation.signs 13 0x321021b9b1879187318792b632b671b4b6a47184ba74ba817481) = box30398_4_gram2_run0 :=
  box30398_4_gram2_run0_eq

def box30398_4_gram2 : Tree 12 := .close 13 0x321021b9b1879187318792b632b671b4b6a47184ba74ba817481
private theorem box30398_4_gram2_checked : box30398_4_gram2.checkToFrom row30398Orientation.signs (fun _ => false) box30398_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box30398_4_gram2_run (by decide +kernel)

private def box30398_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_4_gram1_right.bind (run row30398Orientation.signs 11 0xb06360526532b0515021213032b992b6b6a4ba74b974))).map Grid.toRows)
private def box30398_4_gram3_run0 : Option (Grid 12) := box30398_4_gram3_run0Rows.map Grid.ofRows
private theorem box30398_4_gram3_run0_eq : (box30398_4_gram1_right.bind (run row30398Orientation.signs 11 0xb06360526532b0515021213032b992b6b6a4ba74b974)) = box30398_4_gram3_run0 := by decide +kernel

private theorem box30398_4_gram3_run : box30398_4_gram1_right.bind (run row30398Orientation.signs 11 0xb06360526532b0515021213032b992b6b6a4ba74b974) = box30398_4_gram3_run0 :=
  box30398_4_gram3_run0_eq

def box30398_4_gram3 : Tree 12 := .close 11 0xb06360526532b0515021213032b992b6b6a4ba74b974
private theorem box30398_4_gram3_checked : box30398_4_gram3.checkToFrom row30398Orientation.signs (fun _ => false) box30398_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box30398_4_gram3_run (by decide +kernel)

def box30398_4_gram1 : Tree 12 := .split 12 0xb18771b4748171b465b3748171b4b6a47481649771b47184 4 7 (-124058916688877) box30398_4_gram2 box30398_4_gram3
private theorem box30398_4_gram1_checked : box30398_4_gram1.checkToFrom row30398Orientation.signs (fun _ => false) box30398_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box30398_4_gram1_run box30398_4_gram1_left_eq box30398_4_gram1_right_eq box30398_4_gram2_checked box30398_4_gram3_checked

private def box30398_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_4_gram0_right.bind (run row30398Orientation.signs 32 0xb29792a6b285b9a472937283a94282a1a2814281825142302130321032b921a8a9b7829792a642a6a296b9a4a2b392b372b932b9a9b7a3b7b38792a6b9a4a2b3a9b7b897a397b9a4a9b7ba74))).map Grid.toRows)
private def box30398_4_gram4_run0 : Option (Grid 12) := box30398_4_gram4_run0Rows.map Grid.ofRows
private theorem box30398_4_gram4_run0_eq : (box30398_4_gram0_right.bind (run row30398Orientation.signs 32 0xb29792a6b285b9a472937283a94282a1a2814281825142302130321032b921a8a9b7829792a642a6a296b9a4a2b392b372b932b9a9b7a3b7b38792a6b9a4a2b3a9b7b897a397b9a4a9b7ba74)) = box30398_4_gram4_run0 := by decide +kernel

private def box30398_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_4_gram4_run0.bind (run row30398Orientation.signs 6 0xb29792a6b285b9a472937283))).map Grid.toRows)
private def box30398_4_gram4_run32 : Option (Grid 12) := box30398_4_gram4_run32Rows.map Grid.ofRows
private theorem box30398_4_gram4_run32_eq : (box30398_4_gram4_run0.bind (run row30398Orientation.signs 6 0xb29792a6b285b9a472937283)) = box30398_4_gram4_run32 := by decide +kernel

private theorem box30398_4_gram4_run : box30398_4_gram0_right.bind (run row30398Orientation.signs 38 0xb29792a6b285b9a472937283a94282a1a2814281825142302130321032b921a8a9b7829792a642a6a296b9a4a2b392b372b932b9a9b7a3b7b38792a6b9a4a2b3a9b7b897a397b9a4a9b7ba74) = box30398_4_gram4_run32 :=
  run_from_eq row30398Orientation.signs 32 6 0xb29792a6b285b9a472937283a94282a1a2814281825142302130321032b921a8a9b7829792a642a6a296b9a4a2b392b372b932b9a9b7a3b7b38792a6b9a4a2b3a9b7b897a397b9a4a9b7ba74 box30398_4_gram4_run0_eq (box30398_4_gram4_run32_eq)

def box30398_4_gram4 : Tree 12 := .close 38 0xb29792a6b285b9a472937283a94282a1a2814281825142302130321032b921a8a9b7829792a642a6a296b9a4a2b392b372b932b9a9b7a3b7b38792a6b9a4a2b3a9b7b897a397b9a4a9b7ba74
private theorem box30398_4_gram4_checked : box30398_4_gram4.checkToFrom row30398Orientation.signs (fun _ => false) box30398_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box30398_4_gram4_run (by decide +kernel)

def box30398_4_gram0 : Tree 12 := .split 22 0xa98772b3b6323210a8b72153ba815081408181b531b5b1a8a8b7b38781b5ba84b184b897b6976497a184b893 4 7 (-94695251702709) box30398_4_gram1 box30398_4_gram4
private theorem box30398_4_gram0_checked : box30398_4_gram0.checkToFrom row30398Orientation.signs (fun _ => false) box30398_4_start = true :=
  Tree.checkToFrom_split_eq box30398_4_gram0_run box30398_4_gram0_left_eq box30398_4_gram0_right_eq box30398_4_gram1_checked box30398_4_gram4_checked

def box30398_4 : CoherenceTree 12 := .box box30398_4_gram0

theorem box30398_4_checked : box30398_4.withAngles row30398Pattern row30398Orientation.signs row30398Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30398Pattern) (s := row30398Orientation.signs) (cuts := row30398Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box30398_4_gram0)
    box30398_4_start_eq box30398_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
