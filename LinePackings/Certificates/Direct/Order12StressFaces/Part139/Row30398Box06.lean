module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30398Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30398Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30398 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30398_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30398Pattern row30398Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box30398_6_start : Option (Grid 12) := box30398_6_startRows.map Grid.ofRows
private theorem box30398_6_start_eq : (some (angleStart row30398Pattern row30398Cuts (207112806300908, 207482242207841))) = box30398_6_start := by decide +kernel

private def box30398_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_6_start.bind (run row30398Orientation.signs 18 0xa9872153508140813210a8b781b531b52153ba81b1a8a8b7b38781b5ba84b184b897b893))).map Grid.toRows)
private def box30398_6_gram0_run0 : Option (Grid 12) := box30398_6_gram0_run0Rows.map Grid.ofRows
private theorem box30398_6_gram0_run0_eq : (box30398_6_start.bind (run row30398Orientation.signs 18 0xa9872153508140813210a8b781b531b52153ba81b1a8a8b7b38781b5ba84b184b897b893)) = box30398_6_gram0_run0 := by decide +kernel

private theorem box30398_6_gram0_run : box30398_6_start.bind (run row30398Orientation.signs 18 0xa9872153508140813210a8b781b531b52153ba81b1a8a8b7b38781b5ba84b184b897b893) = box30398_6_gram0_run0 :=
  box30398_6_gram0_run0_eq

private def box30398_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_6_gram0_run0 0 0 4 7 (-94913121688467) false).map Grid.toRows)
private def box30398_6_gram0_left : Option (Grid 12) := box30398_6_gram0_leftRows.map Grid.ofRows
private theorem box30398_6_gram0_left_eq : splitChild? row30398Orientation.signs box30398_6_gram0_run0 0 0 4 7 (-94913121688467) false = box30398_6_gram0_left := by decide +kernel

private def box30398_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_6_gram0_run0 0 0 4 7 (-94913121688467) true).map Grid.toRows)
private def box30398_6_gram0_right : Option (Grid 12) := box30398_6_gram0_rightRows.map Grid.ofRows
private theorem box30398_6_gram0_right_eq : splitChild? row30398Orientation.signs box30398_6_gram0_run0 0 0 4 7 (-94913121688467) true = box30398_6_gram0_right := by decide +kernel

private def box30398_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_6_gram0_left.bind (run row30398Orientation.signs 29 0xb081b0515041b18771b454b37481439771b4748171b4748171b4748171b4748171b4748171b465b3748171b4b6a454b174816497b18771b47184))).map Grid.toRows)
private def box30398_6_gram1_run0 : Option (Grid 12) := box30398_6_gram1_run0Rows.map Grid.ofRows
private theorem box30398_6_gram1_run0_eq : (box30398_6_gram0_left.bind (run row30398Orientation.signs 29 0xb081b0515041b18771b454b37481439771b4748171b4748171b4748171b4748171b4748171b465b3748171b4b6a454b174816497b18771b47184)) = box30398_6_gram1_run0 := by decide +kernel

private theorem box30398_6_gram1_run : box30398_6_gram0_left.bind (run row30398Orientation.signs 29 0xb081b0515041b18771b454b37481439771b4748171b4748171b4748171b4748171b4748171b465b3748171b4b6a454b174816497b18771b47184) = box30398_6_gram1_run0 :=
  box30398_6_gram1_run0_eq

private def box30398_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_6_gram1_run0 0 0 4 7 (-121043062998372) false).map Grid.toRows)
private def box30398_6_gram1_left : Option (Grid 12) := box30398_6_gram1_leftRows.map Grid.ofRows
private theorem box30398_6_gram1_left_eq : splitChild? row30398Orientation.signs box30398_6_gram1_run0 0 0 4 7 (-121043062998372) false = box30398_6_gram1_left := by decide +kernel

private def box30398_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_6_gram1_run0 0 0 4 7 (-121043062998372) true).map Grid.toRows)
private def box30398_6_gram1_right : Option (Grid 12) := box30398_6_gram1_rightRows.map Grid.ofRows
private theorem box30398_6_gram1_right_eq : splitChild? row30398Orientation.signs box30398_6_gram1_run0 0 0 4 7 (-121043062998372) true = box30398_6_gram1_right := by decide +kernel

private def box30398_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_6_gram1_left.bind (run row30398Orientation.signs 14 0x321021b9b1879187318792b632b671b4b6a47184ba74b632ba8132b0))).map Grid.toRows)
private def box30398_6_gram2_run0 : Option (Grid 12) := box30398_6_gram2_run0Rows.map Grid.ofRows
private theorem box30398_6_gram2_run0_eq : (box30398_6_gram1_left.bind (run row30398Orientation.signs 14 0x321021b9b1879187318792b632b671b4b6a47184ba74b632ba8132b0)) = box30398_6_gram2_run0 := by decide +kernel

private theorem box30398_6_gram2_run : box30398_6_gram1_left.bind (run row30398Orientation.signs 14 0x321021b9b1879187318792b632b671b4b6a47184ba74b632ba8132b0) = box30398_6_gram2_run0 :=
  box30398_6_gram2_run0_eq

def box30398_6_gram2 : Tree 12 := .close 14 0x321021b9b1879187318792b632b671b4b6a47184ba74b632ba8132b0
private theorem box30398_6_gram2_checked : box30398_6_gram2.checkToFrom row30398Orientation.signs (fun _ => false) box30398_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box30398_6_gram2_run (by decide +kernel)

private def box30398_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_6_gram1_right.bind (run row30398Orientation.signs 17 0x60b36052b0515021213063b932b9b187318792b671b4b6a4ba74b97492b3b63232b0))).map Grid.toRows)
private def box30398_6_gram3_run0 : Option (Grid 12) := box30398_6_gram3_run0Rows.map Grid.ofRows
private theorem box30398_6_gram3_run0_eq : (box30398_6_gram1_right.bind (run row30398Orientation.signs 17 0x60b36052b0515021213063b932b9b187318792b671b4b6a4ba74b97492b3b63232b0)) = box30398_6_gram3_run0 := by decide +kernel

private theorem box30398_6_gram3_run : box30398_6_gram1_right.bind (run row30398Orientation.signs 17 0x60b36052b0515021213063b932b9b187318792b671b4b6a4ba74b97492b3b63232b0) = box30398_6_gram3_run0 :=
  box30398_6_gram3_run0_eq

def box30398_6_gram3 : Tree 12 := .close 17 0x60b36052b0515021213063b932b9b187318792b671b4b6a4ba74b97492b3b63232b0
private theorem box30398_6_gram3_checked : box30398_6_gram3.checkToFrom row30398Orientation.signs (fun _ => false) box30398_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box30398_6_gram3_run (by decide +kernel)

def box30398_6_gram1 : Tree 12 := .split 29 0xb081b0515041b18771b454b37481439771b4748171b4748171b4748171b4748171b4748171b465b3748171b4b6a454b174816497b18771b47184 4 7 (-121043062998372) box30398_6_gram2 box30398_6_gram3
private theorem box30398_6_gram1_checked : box30398_6_gram1.checkToFrom row30398Orientation.signs (fun _ => false) box30398_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box30398_6_gram1_run box30398_6_gram1_left_eq box30398_6_gram1_right_eq box30398_6_gram2_checked box30398_6_gram3_checked

private def box30398_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_6_gram0_right.bind (run row30398Orientation.signs 32 0x72b9a3b7b38792a6a2b372b3a9b7a3b7b897b387b9a4a9b7b897b9a4a9b7b9a4a9b7b9a4a3973210a9b7b9a42153a9b731b5b9a4a9b7a987b387a38781b5b9a4a9b7a8b7b897b9a4a9b7ba74))).map Grid.toRows)
private def box30398_6_gram4_run0 : Option (Grid 12) := box30398_6_gram4_run0Rows.map Grid.ofRows
private theorem box30398_6_gram4_run0_eq : (box30398_6_gram0_right.bind (run row30398Orientation.signs 32 0x72b9a3b7b38792a6a2b372b3a9b7a3b7b897b387b9a4a9b7b897b9a4a9b7b9a4a9b7b9a4a3973210a9b7b9a42153a9b731b5b9a4a9b7a987b387a38781b5b9a4a9b7a8b7b897b9a4a9b7ba74)) = box30398_6_gram4_run0 := by decide +kernel

private def box30398_6_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_6_gram4_run0.bind (run row30398Orientation.signs 6 0x72b9a3b7b38792a6a2b372b3))).map Grid.toRows)
private def box30398_6_gram4_run32 : Option (Grid 12) := box30398_6_gram4_run32Rows.map Grid.ofRows
private theorem box30398_6_gram4_run32_eq : (box30398_6_gram4_run0.bind (run row30398Orientation.signs 6 0x72b9a3b7b38792a6a2b372b3)) = box30398_6_gram4_run32 := by decide +kernel

private theorem box30398_6_gram4_run : box30398_6_gram0_right.bind (run row30398Orientation.signs 38 0x72b9a3b7b38792a6a2b372b3a9b7a3b7b897b387b9a4a9b7b897b9a4a9b7b9a4a9b7b9a4a3973210a9b7b9a42153a9b731b5b9a4a9b7a987b387a38781b5b9a4a9b7a8b7b897b9a4a9b7ba74) = box30398_6_gram4_run32 :=
  run_from_eq row30398Orientation.signs 32 6 0x72b9a3b7b38792a6a2b372b3a9b7a3b7b897b387b9a4a9b7b897b9a4a9b7b9a4a9b7b9a4a3973210a9b7b9a42153a9b731b5b9a4a9b7a987b387a38781b5b9a4a9b7a8b7b897b9a4a9b7ba74 box30398_6_gram4_run0_eq (box30398_6_gram4_run32_eq)

private def box30398_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_6_gram4_run32 0 0 4 7 (-59115264275191) false).map Grid.toRows)
private def box30398_6_gram4_left : Option (Grid 12) := box30398_6_gram4_leftRows.map Grid.ofRows
private theorem box30398_6_gram4_left_eq : splitChild? row30398Orientation.signs box30398_6_gram4_run32 0 0 4 7 (-59115264275191) false = box30398_6_gram4_left := by decide +kernel

private def box30398_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_6_gram4_run32 0 0 4 7 (-59115264275191) true).map Grid.toRows)
private def box30398_6_gram4_right : Option (Grid 12) := box30398_6_gram4_rightRows.map Grid.ofRows
private theorem box30398_6_gram4_right_eq : splitChild? row30398Orientation.signs box30398_6_gram4_run32 0 0 4 7 (-59115264275191) true = box30398_6_gram4_right := by decide +kernel

private def box30398_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_6_gram4_left.bind (run row30398Orientation.signs 32 0x9743439232a1423021303120321032b921a8a3b78297b38792a642a6a296b9a4a18492b372b382a1a2814081213072b932b9a9b7b8978497649743978297438792a6a296b9a4ba74a974a2b392b3))).map Grid.toRows)
private def box30398_6_gram5_run0 : Option (Grid 12) := box30398_6_gram5_run0Rows.map Grid.ofRows
private theorem box30398_6_gram5_run0_eq : (box30398_6_gram4_left.bind (run row30398Orientation.signs 32 0x9743439232a1423021303120321032b921a8a3b78297b38792a642a6a296b9a4a18492b372b382a1a2814081213072b932b9a9b7b8978497649743978297438792a6a296b9a4ba74a974a2b392b3)) = box30398_6_gram5_run0 := by decide +kernel

private def box30398_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_6_gram5_run0.bind (run row30398Orientation.signs 7 0x9743439232a14230213031203210))).map Grid.toRows)
private def box30398_6_gram5_run32 : Option (Grid 12) := box30398_6_gram5_run32Rows.map Grid.ofRows
private theorem box30398_6_gram5_run32_eq : (box30398_6_gram5_run0.bind (run row30398Orientation.signs 7 0x9743439232a14230213031203210)) = box30398_6_gram5_run32 := by decide +kernel

private theorem box30398_6_gram5_run : box30398_6_gram4_left.bind (run row30398Orientation.signs 39 0x9743439232a1423021303120321032b921a8a3b78297b38792a642a6a296b9a4a18492b372b382a1a2814081213072b932b9a9b7b8978497649743978297438792a6a296b9a4ba74a974a2b392b3) = box30398_6_gram5_run32 :=
  run_from_eq row30398Orientation.signs 32 7 0x9743439232a1423021303120321032b921a8a3b78297b38792a642a6a296b9a4a18492b372b382a1a2814081213072b932b9a9b7b8978497649743978297438792a6a296b9a4ba74a974a2b392b3 box30398_6_gram5_run0_eq (box30398_6_gram5_run32_eq)

def box30398_6_gram5 : Tree 12 := .close 39 0x9743439232a1423021303120321032b921a8a3b78297b38792a642a6a296b9a4a18492b372b382a1a2814081213072b932b9a9b7b8978497649743978297438792a6a296b9a4ba74a974a2b392b3
private theorem box30398_6_gram5_checked : box30398_6_gram5.checkToFrom row30398Orientation.signs (fun _ => false) box30398_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box30398_6_gram5_run (by decide +kernel)

private def box30398_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_6_gram4_right.bind (run row30398Orientation.signs 1 0xba74))).map Grid.toRows)
private def box30398_6_gram6_run0 : Option (Grid 12) := box30398_6_gram6_run0Rows.map Grid.ofRows
private theorem box30398_6_gram6_run0_eq : (box30398_6_gram4_right.bind (run row30398Orientation.signs 1 0xba74)) = box30398_6_gram6_run0 := by decide +kernel

private theorem box30398_6_gram6_run : box30398_6_gram4_right.bind (run row30398Orientation.signs 1 0xba74) = box30398_6_gram6_run0 :=
  box30398_6_gram6_run0_eq

def box30398_6_gram6 : Tree 12 := .close 1 0xba74
private theorem box30398_6_gram6_checked : box30398_6_gram6.checkToFrom row30398Orientation.signs (fun _ => false) box30398_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box30398_6_gram6_run (by decide +kernel)

def box30398_6_gram4 : Tree 12 := .split 38 0x72b9a3b7b38792a6a2b372b3a9b7a3b7b897b387b9a4a9b7b897b9a4a9b7b9a4a9b7b9a4a3973210a9b7b9a42153a9b731b5b9a4a9b7a987b387a38781b5b9a4a9b7a8b7b897b9a4a9b7ba74 4 7 (-59115264275191) box30398_6_gram5 box30398_6_gram6
private theorem box30398_6_gram4_checked : box30398_6_gram4.checkToFrom row30398Orientation.signs (fun _ => false) box30398_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box30398_6_gram4_run box30398_6_gram4_left_eq box30398_6_gram4_right_eq box30398_6_gram5_checked box30398_6_gram6_checked

def box30398_6_gram0 : Tree 12 := .split 18 0xa9872153508140813210a8b781b531b52153ba81b1a8a8b7b38781b5ba84b184b897b893 4 7 (-94913121688467) box30398_6_gram1 box30398_6_gram4
private theorem box30398_6_gram0_checked : box30398_6_gram0.checkToFrom row30398Orientation.signs (fun _ => false) box30398_6_start = true :=
  Tree.checkToFrom_split_eq box30398_6_gram0_run box30398_6_gram0_left_eq box30398_6_gram0_right_eq box30398_6_gram1_checked box30398_6_gram4_checked

def box30398_6 : CoherenceTree 12 := .box box30398_6_gram0

theorem box30398_6_checked : box30398_6.withAngles row30398Pattern row30398Orientation.signs row30398Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30398Pattern) (s := row30398Orientation.signs) (cuts := row30398Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box30398_6_gram0)
    box30398_6_start_eq box30398_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
