module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30398Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30398Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30398 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30398_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30398Pattern row30398Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box30398_5_start : Option (Grid 12) := box30398_5_startRows.map Grid.ofRows
private theorem box30398_5_start_eq : (some (angleStart row30398Pattern row30398Cuts (206743370393976, 207112806300908))) = box30398_5_start := by decide +kernel

private def box30398_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_5_start.bind (run row30398Orientation.signs 20 0xb6323210a9872153a8b781b531b5ba815081b1a8a8b7b38781b5ba84b184b897b6976497a184b893))).map Grid.toRows)
private def box30398_5_gram0_run0 : Option (Grid 12) := box30398_5_gram0_run0Rows.map Grid.ofRows
private theorem box30398_5_gram0_run0_eq : (box30398_5_start.bind (run row30398Orientation.signs 20 0xb6323210a9872153a8b781b531b5ba815081b1a8a8b7b38781b5ba84b184b897b6976497a184b893)) = box30398_5_gram0_run0 := by decide +kernel

private theorem box30398_5_gram0_run : box30398_5_start.bind (run row30398Orientation.signs 20 0xb6323210a9872153a8b781b531b5ba815081b1a8a8b7b38781b5ba84b184b897b6976497a184b893) = box30398_5_gram0_run0 :=
  box30398_5_gram0_run0_eq

private def box30398_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_5_gram0_run0 0 0 4 7 (-94712287729098) false).map Grid.toRows)
private def box30398_5_gram0_left : Option (Grid 12) := box30398_5_gram0_leftRows.map Grid.ofRows
private theorem box30398_5_gram0_left_eq : splitChild? row30398Orientation.signs box30398_5_gram0_run0 0 0 4 7 (-94712287729098) false = box30398_5_gram0_left := by decide +kernel

private def box30398_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_5_gram0_run0 0 0 4 7 (-94712287729098) true).map Grid.toRows)
private def box30398_5_gram0_right : Option (Grid 12) := box30398_5_gram0_rightRows.map Grid.ofRows
private theorem box30398_5_gram0_right_eq : splitChild? row30398Orientation.signs box30398_5_gram0_run0 0 0 4 7 (-94712287729098) true = box30398_5_gram0_right := by decide +kernel

private def box30398_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_5_gram0_left.bind (run row30398Orientation.signs 14 0xb18771b4748171b4748171b4748165b371b4b6a47481649771b47184))).map Grid.toRows)
private def box30398_5_gram1_run0 : Option (Grid 12) := box30398_5_gram1_run0Rows.map Grid.ofRows
private theorem box30398_5_gram1_run0_eq : (box30398_5_gram0_left.bind (run row30398Orientation.signs 14 0xb18771b4748171b4748171b4748165b371b4b6a47481649771b47184)) = box30398_5_gram1_run0 := by decide +kernel

private theorem box30398_5_gram1_run : box30398_5_gram0_left.bind (run row30398Orientation.signs 14 0xb18771b4748171b4748171b4748165b371b4b6a47481649771b47184) = box30398_5_gram1_run0 :=
  box30398_5_gram1_run0_eq

private def box30398_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_5_gram1_run0 0 0 4 7 (-122563414548447) false).map Grid.toRows)
private def box30398_5_gram1_left : Option (Grid 12) := box30398_5_gram1_leftRows.map Grid.ofRows
private theorem box30398_5_gram1_left_eq : splitChild? row30398Orientation.signs box30398_5_gram1_run0 0 0 4 7 (-122563414548447) false = box30398_5_gram1_left := by decide +kernel

private def box30398_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_5_gram1_run0 0 0 4 7 (-122563414548447) true).map Grid.toRows)
private def box30398_5_gram1_right : Option (Grid 12) := box30398_5_gram1_rightRows.map Grid.ofRows
private theorem box30398_5_gram1_right_eq : splitChild? row30398Orientation.signs box30398_5_gram1_run0 0 0 4 7 (-122563414548447) true = box30398_5_gram1_right := by decide +kernel

private def box30398_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_5_gram1_left.bind (run row30398Orientation.signs 13 0x321021b9b1879187318792b632b671b4b6a47184ba74ba817481))).map Grid.toRows)
private def box30398_5_gram2_run0 : Option (Grid 12) := box30398_5_gram2_run0Rows.map Grid.ofRows
private theorem box30398_5_gram2_run0_eq : (box30398_5_gram1_left.bind (run row30398Orientation.signs 13 0x321021b9b1879187318792b632b671b4b6a47184ba74ba817481)) = box30398_5_gram2_run0 := by decide +kernel

private theorem box30398_5_gram2_run : box30398_5_gram1_left.bind (run row30398Orientation.signs 13 0x321021b9b1879187318792b632b671b4b6a47184ba74ba817481) = box30398_5_gram2_run0 :=
  box30398_5_gram2_run0_eq

def box30398_5_gram2 : Tree 12 := .close 13 0x321021b9b1879187318792b632b671b4b6a47184ba74ba817481
private theorem box30398_5_gram2_checked : box30398_5_gram2.checkToFrom row30398Orientation.signs (fun _ => false) box30398_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box30398_5_gram2_run (by decide +kernel)

private def box30398_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_5_gram1_right.bind (run row30398Orientation.signs 15 0xb06360526532b0515021213063b932b9b187318792b671b4b6a4ba74b974))).map Grid.toRows)
private def box30398_5_gram3_run0 : Option (Grid 12) := box30398_5_gram3_run0Rows.map Grid.ofRows
private theorem box30398_5_gram3_run0_eq : (box30398_5_gram1_right.bind (run row30398Orientation.signs 15 0xb06360526532b0515021213063b932b9b187318792b671b4b6a4ba74b974)) = box30398_5_gram3_run0 := by decide +kernel

private theorem box30398_5_gram3_run : box30398_5_gram1_right.bind (run row30398Orientation.signs 15 0xb06360526532b0515021213063b932b9b187318792b671b4b6a4ba74b974) = box30398_5_gram3_run0 :=
  box30398_5_gram3_run0_eq

def box30398_5_gram3 : Tree 12 := .close 15 0xb06360526532b0515021213063b932b9b187318792b671b4b6a4ba74b974
private theorem box30398_5_gram3_checked : box30398_5_gram3.checkToFrom row30398Orientation.signs (fun _ => false) box30398_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box30398_5_gram3_run (by decide +kernel)

def box30398_5_gram1 : Tree 12 := .split 14 0xb18771b4748171b4748171b4748165b371b4b6a47481649771b47184 4 7 (-122563414548447) box30398_5_gram2 box30398_5_gram3
private theorem box30398_5_gram1_checked : box30398_5_gram1.checkToFrom row30398Orientation.signs (fun _ => false) box30398_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box30398_5_gram1_run box30398_5_gram1_left_eq box30398_5_gram1_right_eq box30398_5_gram2_checked box30398_5_gram3_checked

private def box30398_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_5_gram0_right.bind (run row30398Orientation.signs 32 0xa296927442b3749372934392a2814281423121303120321032b921a8829792a642a6a296b28592b372b382a1a2812130321072b932b921a8b8978297429792a6a296b9a4a2b392b372b382512130321072b932b9a9b7a3b7b38792a6b9a4a2b372b3215332b9a9b7a3b7b897b38792a6b9a4a2b3a9b7a3b7b897a397b387b9a4a9b7b897b9a4a9b7b9a4a9b743974387ba74))).map Grid.toRows)
private def box30398_5_gram4_run0 : Option (Grid 12) := box30398_5_gram4_run0Rows.map Grid.ofRows
private theorem box30398_5_gram4_run0_eq : (box30398_5_gram0_right.bind (run row30398Orientation.signs 32 0xa296927442b3749372934392a2814281423121303120321032b921a8829792a642a6a296b28592b372b382a1a2812130321072b932b921a8b8978297429792a6a296b9a4a2b392b372b382512130321072b932b9a9b7a3b7b38792a6b9a4a2b372b3215332b9a9b7a3b7b897b38792a6b9a4a2b3a9b7a3b7b897a397b387b9a4a9b7b897b9a4a9b7b9a4a9b743974387ba74)) = box30398_5_gram4_run0 := by decide +kernel

private def box30398_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_5_gram4_run0.bind (run row30398Orientation.signs 32 0xa296927442b3749372934392a2814281423121303120321032b921a8829792a642a6a296b28592b372b382a1a2812130321072b932b921a8b8978297429792a6a296b9a4a2b392b372b382512130321072b9))).map Grid.toRows)
private def box30398_5_gram4_run32 : Option (Grid 12) := box30398_5_gram4_run32Rows.map Grid.ofRows
private theorem box30398_5_gram4_run32_eq : (box30398_5_gram4_run0.bind (run row30398Orientation.signs 32 0xa296927442b3749372934392a2814281423121303120321032b921a8829792a642a6a296b28592b372b382a1a2812130321072b932b921a8b8978297429792a6a296b9a4a2b392b372b382512130321072b9)) = box30398_5_gram4_run32 := by decide +kernel

private def box30398_5_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_5_gram4_run32.bind (run row30398Orientation.signs 9 0xa296927442b3749372934392a28142814231))).map Grid.toRows)
private def box30398_5_gram4_run64 : Option (Grid 12) := box30398_5_gram4_run64Rows.map Grid.ofRows
private theorem box30398_5_gram4_run64_eq : (box30398_5_gram4_run32.bind (run row30398Orientation.signs 9 0xa296927442b3749372934392a28142814231)) = box30398_5_gram4_run64 := by decide +kernel

private theorem box30398_5_gram4_run : box30398_5_gram0_right.bind (run row30398Orientation.signs 73 0xa296927442b3749372934392a2814281423121303120321032b921a8829792a642a6a296b28592b372b382a1a2812130321072b932b921a8b8978297429792a6a296b9a4a2b392b372b382512130321072b932b9a9b7a3b7b38792a6b9a4a2b372b3215332b9a9b7a3b7b897b38792a6b9a4a2b3a9b7a3b7b897a397b387b9a4a9b7b897b9a4a9b7b9a4a9b743974387ba74) = box30398_5_gram4_run64 :=
  run_from_eq row30398Orientation.signs 32 41 0xa296927442b3749372934392a2814281423121303120321032b921a8829792a642a6a296b28592b372b382a1a2812130321072b932b921a8b8978297429792a6a296b9a4a2b392b372b382512130321072b932b9a9b7a3b7b38792a6b9a4a2b372b3215332b9a9b7a3b7b897b38792a6b9a4a2b3a9b7a3b7b897a397b387b9a4a9b7b897b9a4a9b7b9a4a9b743974387ba74 box30398_5_gram4_run0_eq (run_from_eq row30398Orientation.signs 32 9 0xa296927442b3749372934392a2814281423121303120321032b921a8829792a642a6a296b28592b372b382a1a2812130321072b932b921a8b8978297429792a6a296b9a4a2b392b372b382512130321072b9 box30398_5_gram4_run32_eq (box30398_5_gram4_run64_eq))

def box30398_5_gram4 : Tree 12 := .close 73 0xa296927442b3749372934392a2814281423121303120321032b921a8829792a642a6a296b28592b372b382a1a2812130321072b932b921a8b8978297429792a6a296b9a4a2b392b372b382512130321072b932b9a9b7a3b7b38792a6b9a4a2b372b3215332b9a9b7a3b7b897b38792a6b9a4a2b3a9b7a3b7b897a397b387b9a4a9b7b897b9a4a9b7b9a4a9b743974387ba74
private theorem box30398_5_gram4_checked : box30398_5_gram4.checkToFrom row30398Orientation.signs (fun _ => false) box30398_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box30398_5_gram4_run (by decide +kernel)

def box30398_5_gram0 : Tree 12 := .split 20 0xb6323210a9872153a8b781b531b5ba815081b1a8a8b7b38781b5ba84b184b897b6976497a184b893 4 7 (-94712287729098) box30398_5_gram1 box30398_5_gram4
private theorem box30398_5_gram0_checked : box30398_5_gram0.checkToFrom row30398Orientation.signs (fun _ => false) box30398_5_start = true :=
  Tree.checkToFrom_split_eq box30398_5_gram0_run box30398_5_gram0_left_eq box30398_5_gram0_right_eq box30398_5_gram1_checked box30398_5_gram4_checked

def box30398_5 : CoherenceTree 12 := .box box30398_5_gram0

theorem box30398_5_checked : box30398_5.withAngles row30398Pattern row30398Orientation.signs row30398Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30398Pattern) (s := row30398Orientation.signs) (cuts := row30398Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box30398_5_gram0)
    box30398_5_start_eq box30398_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
