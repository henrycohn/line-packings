module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30398Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30398Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30398 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30398_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30398Pattern row30398Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box30398_9_start : Option (Grid 12) := box30398_9_startRows.map Grid.ofRows
private theorem box30398_9_start_eq : (some (angleStart row30398Pattern row30398Cuts (208221114021707, 208590549928640))) = box30398_9_start := by decide +kernel

private def box30398_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_9_start.bind (run row30398Orientation.signs 5 0xb1a8b38792b3b897b893))).map Grid.toRows)
private def box30398_9_gram0_run0 : Option (Grid 12) := box30398_9_gram0_run0Rows.map Grid.ofRows
private theorem box30398_9_gram0_run0_eq : (box30398_9_start.bind (run row30398Orientation.signs 5 0xb1a8b38792b3b897b893)) = box30398_9_gram0_run0 := by decide +kernel

private theorem box30398_9_gram0_run : box30398_9_start.bind (run row30398Orientation.signs 5 0xb1a8b38792b3b897b893) = box30398_9_gram0_run0 :=
  box30398_9_gram0_run0_eq

private def box30398_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_9_gram0_run0 0 0 4 7 (-96570788203988) false).map Grid.toRows)
private def box30398_9_gram0_left : Option (Grid 12) := box30398_9_gram0_leftRows.map Grid.ofRows
private theorem box30398_9_gram0_left_eq : splitChild? row30398Orientation.signs box30398_9_gram0_run0 0 0 4 7 (-96570788203988) false = box30398_9_gram0_left := by decide +kernel

private def box30398_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_9_gram0_run0 0 0 4 7 (-96570788203988) true).map Grid.toRows)
private def box30398_9_gram0_right : Option (Grid 12) := box30398_9_gram0_rightRows.map Grid.ofRows
private theorem box30398_9_gram0_right_eq : splitChild? row30398Orientation.signs box30398_9_gram0_run0 0 0 4 7 (-96570788203988) true = box30398_9_gram0_right := by decide +kernel

private def box30398_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_9_gram0_left.bind (run row30398Orientation.signs 32 0xa8b7b1873187a1b471b4b6a4a1847184ba74215374818471318771b4748171b4748171b4748171b4748171b4748171b4748171b4748171b47481508181b571b474816497b18771b47184))).map Grid.toRows)
private def box30398_9_gram1_run0 : Option (Grid 12) := box30398_9_gram1_run0Rows.map Grid.ofRows
private theorem box30398_9_gram1_run0_eq : (box30398_9_gram0_left.bind (run row30398Orientation.signs 32 0xa8b7b1873187a1b471b4b6a4a1847184ba74215374818471318771b4748171b4748171b4748171b4748171b4748171b4748171b4748171b47481508181b571b474816497b18771b47184)) = box30398_9_gram1_run0 := by decide +kernel

private def box30398_9_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_9_gram1_run0.bind (run row30398Orientation.signs 5 0xa8b7b1873187a1b471b4))).map Grid.toRows)
private def box30398_9_gram1_run32 : Option (Grid 12) := box30398_9_gram1_run32Rows.map Grid.ofRows
private theorem box30398_9_gram1_run32_eq : (box30398_9_gram1_run0.bind (run row30398Orientation.signs 5 0xa8b7b1873187a1b471b4)) = box30398_9_gram1_run32 := by decide +kernel

private theorem box30398_9_gram1_run : box30398_9_gram0_left.bind (run row30398Orientation.signs 37 0xa8b7b1873187a1b471b4b6a4a1847184ba74215374818471318771b4748171b4748171b4748171b4748171b4748171b4748171b4748171b47481508181b571b474816497b18771b47184) = box30398_9_gram1_run32 :=
  run_from_eq row30398Orientation.signs 32 5 0xa8b7b1873187a1b471b4b6a4a1847184ba74215374818471318771b4748171b4748171b4748171b4748171b4748171b4748171b4748171b47481508181b571b474816497b18771b47184 box30398_9_gram1_run0_eq (box30398_9_gram1_run32_eq)

private def box30398_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_9_gram1_run32 0 0 4 7 (-116193800981752) false).map Grid.toRows)
private def box30398_9_gram1_left : Option (Grid 12) := box30398_9_gram1_leftRows.map Grid.ofRows
private theorem box30398_9_gram1_left_eq : splitChild? row30398Orientation.signs box30398_9_gram1_run32 0 0 4 7 (-116193800981752) false = box30398_9_gram1_left := by decide +kernel

private def box30398_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_9_gram1_run32 0 0 4 7 (-116193800981752) true).map Grid.toRows)
private def box30398_9_gram1_right : Option (Grid 12) := box30398_9_gram1_rightRows.map Grid.ofRows
private theorem box30398_9_gram1_right_eq : splitChild? row30398Orientation.signs box30398_9_gram1_run32 0 0 4 7 (-116193800981752) true = box30398_9_gram1_right := by decide +kernel

private def box30398_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_9_gram1_left.bind (run row30398Orientation.signs 20 0x53212130312021b9b1a79187318792b632b6a1b471b4b6a4a1847184ba74b632ba81748184713210))).map Grid.toRows)
private def box30398_9_gram2_run0 : Option (Grid 12) := box30398_9_gram2_run0Rows.map Grid.ofRows
private theorem box30398_9_gram2_run0_eq : (box30398_9_gram1_left.bind (run row30398Orientation.signs 20 0x53212130312021b9b1a79187318792b632b6a1b471b4b6a4a1847184ba74b632ba81748184713210)) = box30398_9_gram2_run0 := by decide +kernel

private theorem box30398_9_gram2_run : box30398_9_gram1_left.bind (run row30398Orientation.signs 20 0x53212130312021b9b1a79187318792b632b6a1b471b4b6a4a1847184ba74b632ba81748184713210) = box30398_9_gram2_run0 :=
  box30398_9_gram2_run0_eq

def box30398_9_gram2 : Tree 12 := .close 20 0x53212130312021b9b1a79187318792b632b6a1b471b4b6a4a1847184ba74b632ba81748184713210
private theorem box30398_9_gram2_checked : box30398_9_gram2.checkToFrom row30398Orientation.signs (fun _ => false) box30398_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box30398_9_gram2_run (by decide +kernel)

private def box30398_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_9_gram1_right.bind (run row30398Orientation.signs 16 0xb09690b36052b0515021213032b9318792b671b4b6a4ba74b97465b3b6323210))).map Grid.toRows)
private def box30398_9_gram3_run0 : Option (Grid 12) := box30398_9_gram3_run0Rows.map Grid.ofRows
private theorem box30398_9_gram3_run0_eq : (box30398_9_gram1_right.bind (run row30398Orientation.signs 16 0xb09690b36052b0515021213032b9318792b671b4b6a4ba74b97465b3b6323210)) = box30398_9_gram3_run0 := by decide +kernel

private theorem box30398_9_gram3_run : box30398_9_gram1_right.bind (run row30398Orientation.signs 16 0xb09690b36052b0515021213032b9318792b671b4b6a4ba74b97465b3b6323210) = box30398_9_gram3_run0 :=
  box30398_9_gram3_run0_eq

def box30398_9_gram3 : Tree 12 := .close 16 0xb09690b36052b0515021213032b9318792b671b4b6a4ba74b97465b3b6323210
private theorem box30398_9_gram3_checked : box30398_9_gram3.checkToFrom row30398Orientation.signs (fun _ => false) box30398_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box30398_9_gram3_run (by decide +kernel)

def box30398_9_gram1 : Tree 12 := .split 37 0xa8b7b1873187a1b471b4b6a4a1847184ba74215374818471318771b4748171b4748171b4748171b4748171b4748171b4748171b4748171b47481508181b571b474816497b18771b47184 4 7 (-116193800981752) box30398_9_gram2 box30398_9_gram3
private theorem box30398_9_gram1_checked : box30398_9_gram1.checkToFrom row30398Orientation.signs (fun _ => false) box30398_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box30398_9_gram1_run box30398_9_gram1_left_eq box30398_9_gram1_right_eq box30398_9_gram2_checked box30398_9_gram3_checked

private def box30398_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_9_gram0_right.bind (run row30398Orientation.signs 2 0xb1a8ba74))).map Grid.toRows)
private def box30398_9_gram4_run0 : Option (Grid 12) := box30398_9_gram4_run0Rows.map Grid.ofRows
private theorem box30398_9_gram4_run0_eq : (box30398_9_gram0_right.bind (run row30398Orientation.signs 2 0xb1a8ba74)) = box30398_9_gram4_run0 := by decide +kernel

private theorem box30398_9_gram4_run : box30398_9_gram0_right.bind (run row30398Orientation.signs 2 0xb1a8ba74) = box30398_9_gram4_run0 :=
  box30398_9_gram4_run0_eq

private def box30398_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_9_gram4_run0 0 0 4 7 (-61579474844223) false).map Grid.toRows)
private def box30398_9_gram4_left : Option (Grid 12) := box30398_9_gram4_leftRows.map Grid.ofRows
private theorem box30398_9_gram4_left_eq : splitChild? row30398Orientation.signs box30398_9_gram4_run0 0 0 4 7 (-61579474844223) false = box30398_9_gram4_left := by decide +kernel

private def box30398_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_9_gram4_run0 0 0 4 7 (-61579474844223) true).map Grid.toRows)
private def box30398_9_gram4_right : Option (Grid 12) := box30398_9_gram4_rightRows.map Grid.ofRows
private theorem box30398_9_gram4_right_eq : splitChild? row30398Orientation.signs box30398_9_gram4_run0 0 0 4 7 (-61579474844223) true = box30398_9_gram4_right := by decide +kernel

private def box30398_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_9_gram4_left.bind (run row30398Orientation.signs 31 0x72b9a2b392b372b33210b387a38721534081b89781b531b5b9a4a384a8b7b8974397a987b3874387b9a47184a974a9b7a8b7b8978497649771b4ba74b974))).map Grid.toRows)
private def box30398_9_gram5_run0 : Option (Grid 12) := box30398_9_gram5_run0Rows.map Grid.ofRows
private theorem box30398_9_gram5_run0_eq : (box30398_9_gram4_left.bind (run row30398Orientation.signs 31 0x72b9a2b392b372b33210b387a38721534081b89781b531b5b9a4a384a8b7b8974397a987b3874387b9a47184a974a9b7a8b7b8978497649771b4ba74b974)) = box30398_9_gram5_run0 := by decide +kernel

private theorem box30398_9_gram5_run : box30398_9_gram4_left.bind (run row30398Orientation.signs 31 0x72b9a2b392b372b33210b387a38721534081b89781b531b5b9a4a384a8b7b8974397a987b3874387b9a47184a974a9b7a8b7b8978497649771b4ba74b974) = box30398_9_gram5_run0 :=
  box30398_9_gram5_run0_eq

private def box30398_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_9_gram5_run0 0 0 4 7 (-79075131524106) false).map Grid.toRows)
private def box30398_9_gram5_left : Option (Grid 12) := box30398_9_gram5_leftRows.map Grid.ofRows
private theorem box30398_9_gram5_left_eq : splitChild? row30398Orientation.signs box30398_9_gram5_run0 0 0 4 7 (-79075131524106) false = box30398_9_gram5_left := by decide +kernel

private def box30398_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_9_gram5_run0 0 0 4 7 (-79075131524106) true).map Grid.toRows)
private def box30398_9_gram5_right : Option (Grid 12) := box30398_9_gram5_rightRows.map Grid.ofRows
private theorem box30398_9_gram5_right_eq : splitChild? row30398Orientation.signs box30398_9_gram5_run0 0 0 4 7 (-79075131524106) true = box30398_9_gram5_right := by decide +kernel

private def box30398_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_9_gram5_left.bind (run row30398Orientation.signs 14 0xa296a29492b34230321032b931a8a397439792a642a6a296b974a974))).map Grid.toRows)
private def box30398_9_gram6_run0 : Option (Grid 12) := box30398_9_gram6_run0Rows.map Grid.ofRows
private theorem box30398_9_gram6_run0_eq : (box30398_9_gram5_left.bind (run row30398Orientation.signs 14 0xa296a29492b34230321032b931a8a397439792a642a6a296b974a974)) = box30398_9_gram6_run0 := by decide +kernel

private theorem box30398_9_gram6_run : box30398_9_gram5_left.bind (run row30398Orientation.signs 14 0xa296a29492b34230321032b931a8a397439792a642a6a296b974a974) = box30398_9_gram6_run0 :=
  box30398_9_gram6_run0_eq

def box30398_9_gram6 : Tree 12 := .close 14 0xa296a29492b34230321032b931a8a397439792a642a6a296b974a974
private theorem box30398_9_gram6_checked : box30398_9_gram6.checkToFrom row30398Orientation.signs (fun _ => false) box30398_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box30398_9_gram6_run (by decide +kernel)

private def box30398_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_9_gram5_right.bind (run row30398Orientation.signs 20 0x432121303120321032b921b931a8a8b7a3b7b897b3974397429792a642a6a296b9a4ba74a9749174))).map Grid.toRows)
private def box30398_9_gram7_run0 : Option (Grid 12) := box30398_9_gram7_run0Rows.map Grid.ofRows
private theorem box30398_9_gram7_run0_eq : (box30398_9_gram5_right.bind (run row30398Orientation.signs 20 0x432121303120321032b921b931a8a8b7a3b7b897b3974397429792a642a6a296b9a4ba74a9749174)) = box30398_9_gram7_run0 := by decide +kernel

private theorem box30398_9_gram7_run : box30398_9_gram5_right.bind (run row30398Orientation.signs 20 0x432121303120321032b921b931a8a8b7a3b7b897b3974397429792a642a6a296b9a4ba74a9749174) = box30398_9_gram7_run0 :=
  box30398_9_gram7_run0_eq

def box30398_9_gram7 : Tree 12 := .close 20 0x432121303120321032b921b931a8a8b7a3b7b897b3974397429792a642a6a296b9a4ba74a9749174
private theorem box30398_9_gram7_checked : box30398_9_gram7.checkToFrom row30398Orientation.signs (fun _ => false) box30398_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box30398_9_gram7_run (by decide +kernel)

def box30398_9_gram5 : Tree 12 := .split 31 0x72b9a2b392b372b33210b387a38721534081b89781b531b5b9a4a384a8b7b8974397a987b3874387b9a47184a974a9b7a8b7b8978497649771b4ba74b974 4 7 (-79075131524106) box30398_9_gram6 box30398_9_gram7
private theorem box30398_9_gram5_checked : box30398_9_gram5.checkToFrom row30398Orientation.signs (fun _ => false) box30398_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box30398_9_gram5_run box30398_9_gram5_left_eq box30398_9_gram5_right_eq box30398_9_gram6_checked box30398_9_gram7_checked

private def box30398_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_9_gram4_right.bind (run row30398Orientation.signs 1 0xba74))).map Grid.toRows)
private def box30398_9_gram8_run0 : Option (Grid 12) := box30398_9_gram8_run0Rows.map Grid.ofRows
private theorem box30398_9_gram8_run0_eq : (box30398_9_gram4_right.bind (run row30398Orientation.signs 1 0xba74)) = box30398_9_gram8_run0 := by decide +kernel

private theorem box30398_9_gram8_run : box30398_9_gram4_right.bind (run row30398Orientation.signs 1 0xba74) = box30398_9_gram8_run0 :=
  box30398_9_gram8_run0_eq

def box30398_9_gram8 : Tree 12 := .close 1 0xba74
private theorem box30398_9_gram8_checked : box30398_9_gram8.checkToFrom row30398Orientation.signs (fun _ => false) box30398_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box30398_9_gram8_run (by decide +kernel)

def box30398_9_gram4 : Tree 12 := .split 2 0xb1a8ba74 4 7 (-61579474844223) box30398_9_gram5 box30398_9_gram8
private theorem box30398_9_gram4_checked : box30398_9_gram4.checkToFrom row30398Orientation.signs (fun _ => false) box30398_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box30398_9_gram4_run box30398_9_gram4_left_eq box30398_9_gram4_right_eq box30398_9_gram5_checked box30398_9_gram8_checked

def box30398_9_gram0 : Tree 12 := .split 5 0xb1a8b38792b3b897b893 4 7 (-96570788203988) box30398_9_gram1 box30398_9_gram4
private theorem box30398_9_gram0_checked : box30398_9_gram0.checkToFrom row30398Orientation.signs (fun _ => false) box30398_9_start = true :=
  Tree.checkToFrom_split_eq box30398_9_gram0_run box30398_9_gram0_left_eq box30398_9_gram0_right_eq box30398_9_gram1_checked box30398_9_gram4_checked

def box30398_9 : CoherenceTree 12 := .box box30398_9_gram0

theorem box30398_9_checked : box30398_9.withAngles row30398Pattern row30398Orientation.signs row30398Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30398Pattern) (s := row30398Orientation.signs) (cuts := row30398Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box30398_9_gram0)
    box30398_9_start_eq box30398_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
