module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30398Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30398Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30398 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30398_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30398Pattern row30398Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box30398_11_start : Option (Grid 12) := box30398_11_startRows.map Grid.ofRows
private theorem box30398_11_start_eq : (some (angleStart row30398Pattern row30398Cuts (208959985835573, 209329421742506))) = box30398_11_start := by decide +kernel

private def box30398_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_11_start.bind (run row30398Orientation.signs 5 0xb387b1a8ba97b897b893))).map Grid.toRows)
private def box30398_11_gram0_run0 : Option (Grid 12) := box30398_11_gram0_run0Rows.map Grid.ofRows
private theorem box30398_11_gram0_run0_eq : (box30398_11_start.bind (run row30398Orientation.signs 5 0xb387b1a8ba97b897b893)) = box30398_11_gram0_run0 := by decide +kernel

private theorem box30398_11_gram0_run : box30398_11_start.bind (run row30398Orientation.signs 5 0xb387b1a8ba97b897b893) = box30398_11_gram0_run0 :=
  box30398_11_gram0_run0_eq

private def box30398_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_11_gram0_run0 0 0 4 7 (-97873646075208) false).map Grid.toRows)
private def box30398_11_gram0_left : Option (Grid 12) := box30398_11_gram0_leftRows.map Grid.ofRows
private theorem box30398_11_gram0_left_eq : splitChild? row30398Orientation.signs box30398_11_gram0_run0 0 0 4 7 (-97873646075208) false = box30398_11_gram0_left := by decide +kernel

private def box30398_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_11_gram0_run0 0 0 4 7 (-97873646075208) true).map Grid.toRows)
private def box30398_11_gram0_right : Option (Grid 12) := box30398_11_gram0_rightRows.map Grid.ofRows
private theorem box30398_11_gram0_right_eq : splitChild? row30398Orientation.signs box30398_11_gram0_run0 0 0 4 7 (-97873646075208) true = box30398_11_gram0_right := by decide +kernel

private def box30398_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_11_gram0_left.bind (run row30398Orientation.signs 26 0x71b4b6a421537481b1879187318771b4a1847184ba747481847171b4748171b4748171b4748181b571b474816497b18771b47184))).map Grid.toRows)
private def box30398_11_gram1_run0 : Option (Grid 12) := box30398_11_gram1_run0Rows.map Grid.ofRows
private theorem box30398_11_gram1_run0_eq : (box30398_11_gram0_left.bind (run row30398Orientation.signs 26 0x71b4b6a421537481b1879187318771b4a1847184ba747481847171b4748171b4748171b4748181b571b474816497b18771b47184)) = box30398_11_gram1_run0 := by decide +kernel

private theorem box30398_11_gram1_run : box30398_11_gram0_left.bind (run row30398Orientation.signs 26 0x71b4b6a421537481b1879187318771b4a1847184ba747481847171b4748171b4748171b4748181b571b474816497b18771b47184) = box30398_11_gram1_run0 :=
  box30398_11_gram1_run0_eq

private def box30398_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_11_gram1_run0 0 0 4 7 (-112652712695326) false).map Grid.toRows)
private def box30398_11_gram1_left : Option (Grid 12) := box30398_11_gram1_leftRows.map Grid.ofRows
private theorem box30398_11_gram1_left_eq : splitChild? row30398Orientation.signs box30398_11_gram1_run0 0 0 4 7 (-112652712695326) false = box30398_11_gram1_left := by decide +kernel

private def box30398_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_11_gram1_run0 0 0 4 7 (-112652712695326) true).map Grid.toRows)
private def box30398_11_gram1_right : Option (Grid 12) := box30398_11_gram1_rightRows.map Grid.ofRows
private theorem box30398_11_gram1_right_eq : splitChild? row30398Orientation.signs box30398_11_gram1_run0 0 0 4 7 (-112652712695326) true = box30398_11_gram1_right := by decide +kernel

private def box30398_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_11_gram1_left.bind (run row30398Orientation.signs 9 0x41b7b1a7a1b471b47184ba7474818471ba41))).map Grid.toRows)
private def box30398_11_gram2_run0 : Option (Grid 12) := box30398_11_gram2_run0Rows.map Grid.ofRows
private theorem box30398_11_gram2_run0_eq : (box30398_11_gram1_left.bind (run row30398Orientation.signs 9 0x41b7b1a7a1b471b47184ba7474818471ba41)) = box30398_11_gram2_run0 := by decide +kernel

private theorem box30398_11_gram2_run : box30398_11_gram1_left.bind (run row30398Orientation.signs 9 0x41b7b1a7a1b471b47184ba7474818471ba41) = box30398_11_gram2_run0 :=
  box30398_11_gram2_run0_eq

def box30398_11_gram2 : Tree 12 := .close 9 0x41b7b1a7a1b471b47184ba7474818471ba41
private theorem box30398_11_gram2_checked : box30398_11_gram2.checkToFrom row30398Orientation.signs (fun _ => false) box30398_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box30398_11_gram2_run (by decide +kernel)

private def box30398_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_11_gram1_right.bind (run row30398Orientation.signs 27 0x31623152613221303120321063b932b921b961a9b1a79187318792b6a1b471b4b9a4b6a461947184ba74a9749174b632a97184713210))).map Grid.toRows)
private def box30398_11_gram3_run0 : Option (Grid 12) := box30398_11_gram3_run0Rows.map Grid.ofRows
private theorem box30398_11_gram3_run0_eq : (box30398_11_gram1_right.bind (run row30398Orientation.signs 27 0x31623152613221303120321063b932b921b961a9b1a79187318792b6a1b471b4b9a4b6a461947184ba74a9749174b632a97184713210)) = box30398_11_gram3_run0 := by decide +kernel

private theorem box30398_11_gram3_run : box30398_11_gram1_right.bind (run row30398Orientation.signs 27 0x31623152613221303120321063b932b921b961a9b1a79187318792b6a1b471b4b9a4b6a461947184ba74a9749174b632a97184713210) = box30398_11_gram3_run0 :=
  box30398_11_gram3_run0_eq

def box30398_11_gram3 : Tree 12 := .close 27 0x31623152613221303120321063b932b921b961a9b1a79187318792b6a1b471b4b9a4b6a461947184ba74a9749174b632a97184713210
private theorem box30398_11_gram3_checked : box30398_11_gram3.checkToFrom row30398Orientation.signs (fun _ => false) box30398_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box30398_11_gram3_run (by decide +kernel)

def box30398_11_gram1 : Tree 12 := .split 26 0x71b4b6a421537481b1879187318771b4a1847184ba747481847171b4748171b4748171b4748181b571b474816497b18771b47184 4 7 (-112652712695326) box30398_11_gram2 box30398_11_gram3
private theorem box30398_11_gram1_checked : box30398_11_gram1.checkToFrom row30398Orientation.signs (fun _ => false) box30398_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box30398_11_gram1_run box30398_11_gram1_left_eq box30398_11_gram1_right_eq box30398_11_gram2_checked box30398_11_gram3_checked

private theorem box30398_11_gram4_run : box30398_11_gram0_right.bind (run row30398Orientation.signs 0 0x0) = box30398_11_gram0_right :=
  run_from_zero row30398Orientation.signs 0 box30398_11_gram0_right

private def box30398_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_11_gram0_right 0 0 4 7 (-63326004166959) false).map Grid.toRows)
private def box30398_11_gram4_left : Option (Grid 12) := box30398_11_gram4_leftRows.map Grid.ofRows
private theorem box30398_11_gram4_left_eq : splitChild? row30398Orientation.signs box30398_11_gram0_right 0 0 4 7 (-63326004166959) false = box30398_11_gram4_left := by decide +kernel

private def box30398_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_11_gram0_right 0 0 4 7 (-63326004166959) true).map Grid.toRows)
private def box30398_11_gram4_right : Option (Grid 12) := box30398_11_gram4_rightRows.map Grid.ofRows
private theorem box30398_11_gram4_right_eq : splitChild? row30398Orientation.signs box30398_11_gram0_right 0 0 4 7 (-63326004166959) true = box30398_11_gram4_right := by decide +kernel

private def box30398_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_11_gram4_left.bind (run row30398Orientation.signs 25 0xa38781b5a2b321533210b89731b5b9a42153a987b38731b5a8b7b897a397b9a4b1a4a1847184a974a9b7849771b4ba74b974))).map Grid.toRows)
private def box30398_11_gram5_run0 : Option (Grid 12) := box30398_11_gram5_run0Rows.map Grid.ofRows
private theorem box30398_11_gram5_run0_eq : (box30398_11_gram4_left.bind (run row30398Orientation.signs 25 0xa38781b5a2b321533210b89731b5b9a42153a987b38731b5a8b7b897a397b9a4b1a4a1847184a974a9b7849771b4ba74b974)) = box30398_11_gram5_run0 := by decide +kernel

private theorem box30398_11_gram5_run : box30398_11_gram4_left.bind (run row30398Orientation.signs 25 0xa38781b5a2b321533210b89731b5b9a42153a987b38731b5a8b7b897a397b9a4b1a4a1847184a974a9b7849771b4ba74b974) = box30398_11_gram5_run0 :=
  box30398_11_gram5_run0_eq

private def box30398_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_11_gram5_run0 0 0 4 7 (-80599825121084) false).map Grid.toRows)
private def box30398_11_gram5_left : Option (Grid 12) := box30398_11_gram5_leftRows.map Grid.ofRows
private theorem box30398_11_gram5_left_eq : splitChild? row30398Orientation.signs box30398_11_gram5_run0 0 0 4 7 (-80599825121084) false = box30398_11_gram5_left := by decide +kernel

private def box30398_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_11_gram5_run0 0 0 4 7 (-80599825121084) true).map Grid.toRows)
private def box30398_11_gram5_right : Option (Grid 12) := box30398_11_gram5_rightRows.map Grid.ofRows
private theorem box30398_11_gram5_right_eq : splitChild? row30398Orientation.signs box30398_11_gram5_run0 0 0 4 7 (-80599825121084) true = box30398_11_gram5_right := by decide +kernel

private def box30398_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_11_gram5_left.bind (run row30398Orientation.signs 32 0xa296a294927472a142302130321072b932b921b9b387318792a642a6a29681b5a1847184b1749174a2b392b372b34081321064a9b8978497b397a39743974387318771b47184ba74b974a974))).map Grid.toRows)
private def box30398_11_gram6_run0 : Option (Grid 12) := box30398_11_gram6_run0Rows.map Grid.ofRows
private theorem box30398_11_gram6_run0_eq : (box30398_11_gram5_left.bind (run row30398Orientation.signs 32 0xa296a294927472a142302130321072b932b921b9b387318792a642a6a29681b5a1847184b1749174a2b392b372b34081321064a9b8978497b397a39743974387318771b47184ba74b974a974)) = box30398_11_gram6_run0 := by decide +kernel

private def box30398_11_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_11_gram6_run0.bind (run row30398Orientation.signs 6 0xa296a294927472a142302130))).map Grid.toRows)
private def box30398_11_gram6_run32 : Option (Grid 12) := box30398_11_gram6_run32Rows.map Grid.ofRows
private theorem box30398_11_gram6_run32_eq : (box30398_11_gram6_run0.bind (run row30398Orientation.signs 6 0xa296a294927472a142302130)) = box30398_11_gram6_run32 := by decide +kernel

private theorem box30398_11_gram6_run : box30398_11_gram5_left.bind (run row30398Orientation.signs 38 0xa296a294927472a142302130321072b932b921b9b387318792a642a6a29681b5a1847184b1749174a2b392b372b34081321064a9b8978497b397a39743974387318771b47184ba74b974a974) = box30398_11_gram6_run32 :=
  run_from_eq row30398Orientation.signs 32 6 0xa296a294927472a142302130321072b932b921b9b387318792a642a6a29681b5a1847184b1749174a2b392b372b34081321064a9b8978497b397a39743974387318771b47184ba74b974a974 box30398_11_gram6_run0_eq (box30398_11_gram6_run32_eq)

def box30398_11_gram6 : Tree 12 := .close 38 0xa296a294927472a142302130321072b932b921b9b387318792a642a6a29681b5a1847184b1749174a2b392b372b34081321064a9b8978497b397a39743974387318771b47184ba74b974a974
private theorem box30398_11_gram6_checked : box30398_11_gram6.checkToFrom row30398Orientation.signs (fun _ => false) box30398_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box30398_11_gram6_run (by decide +kernel)

private def box30398_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_11_gram5_right.bind (run row30398Orientation.signs 29 0x321032b931a821a8b38792a6a29681b5a384a2b392b382b32130321032b921b931a8a8b7b8978497b397a3974397438792a6b9a4ba74a9749174))).map Grid.toRows)
private def box30398_11_gram7_run0 : Option (Grid 12) := box30398_11_gram7_run0Rows.map Grid.ofRows
private theorem box30398_11_gram7_run0_eq : (box30398_11_gram5_right.bind (run row30398Orientation.signs 29 0x321032b931a821a8b38792a6a29681b5a384a2b392b382b32130321032b921b931a8a8b7b8978497b397a3974397438792a6b9a4ba74a9749174)) = box30398_11_gram7_run0 := by decide +kernel

private theorem box30398_11_gram7_run : box30398_11_gram5_right.bind (run row30398Orientation.signs 29 0x321032b931a821a8b38792a6a29681b5a384a2b392b382b32130321032b921b931a8a8b7b8978497b397a3974397438792a6b9a4ba74a9749174) = box30398_11_gram7_run0 :=
  box30398_11_gram7_run0_eq

def box30398_11_gram7 : Tree 12 := .close 29 0x321032b931a821a8b38792a6a29681b5a384a2b392b382b32130321032b921b931a8a8b7b8978497b397a3974397438792a6b9a4ba74a9749174
private theorem box30398_11_gram7_checked : box30398_11_gram7.checkToFrom row30398Orientation.signs (fun _ => false) box30398_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box30398_11_gram7_run (by decide +kernel)

def box30398_11_gram5 : Tree 12 := .split 25 0xa38781b5a2b321533210b89731b5b9a42153a987b38731b5a8b7b897a397b9a4b1a4a1847184a974a9b7849771b4ba74b974 4 7 (-80599825121084) box30398_11_gram6 box30398_11_gram7
private theorem box30398_11_gram5_checked : box30398_11_gram5.checkToFrom row30398Orientation.signs (fun _ => false) box30398_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box30398_11_gram5_run box30398_11_gram5_left_eq box30398_11_gram5_right_eq box30398_11_gram6_checked box30398_11_gram7_checked

private def box30398_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_11_gram4_right.bind (run row30398Orientation.signs 1 0xba74))).map Grid.toRows)
private def box30398_11_gram8_run0 : Option (Grid 12) := box30398_11_gram8_run0Rows.map Grid.ofRows
private theorem box30398_11_gram8_run0_eq : (box30398_11_gram4_right.bind (run row30398Orientation.signs 1 0xba74)) = box30398_11_gram8_run0 := by decide +kernel

private theorem box30398_11_gram8_run : box30398_11_gram4_right.bind (run row30398Orientation.signs 1 0xba74) = box30398_11_gram8_run0 :=
  box30398_11_gram8_run0_eq

def box30398_11_gram8 : Tree 12 := .close 1 0xba74
private theorem box30398_11_gram8_checked : box30398_11_gram8.checkToFrom row30398Orientation.signs (fun _ => false) box30398_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box30398_11_gram8_run (by decide +kernel)

def box30398_11_gram4 : Tree 12 := .split 0 0x0 4 7 (-63326004166959) box30398_11_gram5 box30398_11_gram8
private theorem box30398_11_gram4_checked : box30398_11_gram4.checkToFrom row30398Orientation.signs (fun _ => false) box30398_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box30398_11_gram4_run box30398_11_gram4_left_eq box30398_11_gram4_right_eq box30398_11_gram5_checked box30398_11_gram8_checked

def box30398_11_gram0 : Tree 12 := .split 5 0xb387b1a8ba97b897b893 4 7 (-97873646075208) box30398_11_gram1 box30398_11_gram4
private theorem box30398_11_gram0_checked : box30398_11_gram0.checkToFrom row30398Orientation.signs (fun _ => false) box30398_11_start = true :=
  Tree.checkToFrom_split_eq box30398_11_gram0_run box30398_11_gram0_left_eq box30398_11_gram0_right_eq box30398_11_gram1_checked box30398_11_gram4_checked

def box30398_11 : CoherenceTree 12 := .box box30398_11_gram0

theorem box30398_11_checked : box30398_11.withAngles row30398Pattern row30398Orientation.signs row30398Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30398Pattern) (s := row30398Orientation.signs) (cuts := row30398Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box30398_11_gram0)
    box30398_11_start_eq box30398_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
