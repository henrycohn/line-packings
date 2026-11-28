module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30398Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30398Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30398 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30398_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30398Pattern row30398Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box30398_7_start : Option (Grid 12) := box30398_7_startRows.map Grid.ofRows
private theorem box30398_7_start_eq : (some (angleStart row30398Pattern row30398Cuts (207482242207841, 207851678114774))) = box30398_7_start := by decide +kernel

private def box30398_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_7_start.bind (run row30398Orientation.signs 6 0x3260b387b1a87498b897b893))).map Grid.toRows)
private def box30398_7_gram0_run0 : Option (Grid 12) := box30398_7_gram0_run0Rows.map Grid.ofRows
private theorem box30398_7_gram0_run0_eq : (box30398_7_start.bind (run row30398Orientation.signs 6 0x3260b387b1a87498b897b893)) = box30398_7_gram0_run0 := by decide +kernel

private theorem box30398_7_gram0_run : box30398_7_start.bind (run row30398Orientation.signs 6 0x3260b387b1a87498b897b893) = box30398_7_gram0_run0 :=
  box30398_7_gram0_run0_eq

private def box30398_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_7_gram0_run0 0 0 4 7 (-95395621312866) false).map Grid.toRows)
private def box30398_7_gram0_left : Option (Grid 12) := box30398_7_gram0_leftRows.map Grid.ofRows
private theorem box30398_7_gram0_left_eq : splitChild? row30398Orientation.signs box30398_7_gram0_run0 0 0 4 7 (-95395621312866) false = box30398_7_gram0_left := by decide +kernel

private def box30398_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_7_gram0_run0 0 0 4 7 (-95395621312866) true).map Grid.toRows)
private def box30398_7_gram0_right : Option (Grid 12) := box30398_7_gram0_rightRows.map Grid.ofRows
private theorem box30398_7_gram0_right_eq : splitChild? row30398Orientation.signs box30398_7_gram0_run0 0 0 4 7 (-95395621312866) true = box30398_7_gram0_right := by decide +kernel

private def box30398_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_7_gram0_left.bind (run row30398Orientation.signs 32 0xa8b7b0515041b18771b4b6a4ba7454b37481b081b05150414397b18771b4748171b4748171b4748171b4ba817481b18771b4748171b4748171b454b374815081408181b571b454b1748164974397b18771b47184))).map Grid.toRows)
private def box30398_7_gram1_run0 : Option (Grid 12) := box30398_7_gram1_run0Rows.map Grid.ofRows
private theorem box30398_7_gram1_run0_eq : (box30398_7_gram0_left.bind (run row30398Orientation.signs 32 0xa8b7b0515041b18771b4b6a4ba7454b37481b081b05150414397b18771b4748171b4748171b4748171b4ba817481b18771b4748171b4748171b454b374815081408181b571b454b1748164974397b18771b47184)) = box30398_7_gram1_run0 := by decide +kernel

private def box30398_7_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_7_gram1_run0.bind (run row30398Orientation.signs 10 0xa8b7b0515041b18771b4b6a4ba7454b37481b081))).map Grid.toRows)
private def box30398_7_gram1_run32 : Option (Grid 12) := box30398_7_gram1_run32Rows.map Grid.ofRows
private theorem box30398_7_gram1_run32_eq : (box30398_7_gram1_run0.bind (run row30398Orientation.signs 10 0xa8b7b0515041b18771b4b6a4ba7454b37481b081)) = box30398_7_gram1_run32 := by decide +kernel

private theorem box30398_7_gram1_run : box30398_7_gram0_left.bind (run row30398Orientation.signs 42 0xa8b7b0515041b18771b4b6a4ba7454b37481b081b05150414397b18771b4748171b4748171b4748171b4ba817481b18771b4748171b4748171b454b374815081408181b571b454b1748164974397b18771b47184) = box30398_7_gram1_run32 :=
  run_from_eq row30398Orientation.signs 32 10 0xa8b7b0515041b18771b4b6a4ba7454b37481b081b05150414397b18771b4748171b4748171b4748171b4ba817481b18771b4748171b4748171b454b374815081408181b571b454b1748164974397b18771b47184 box30398_7_gram1_run0_eq (box30398_7_gram1_run32_eq)

private def box30398_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_7_gram1_run32 0 0 4 7 (-119489585275949) false).map Grid.toRows)
private def box30398_7_gram1_left : Option (Grid 12) := box30398_7_gram1_leftRows.map Grid.ofRows
private theorem box30398_7_gram1_left_eq : splitChild? row30398Orientation.signs box30398_7_gram1_run32 0 0 4 7 (-119489585275949) false = box30398_7_gram1_left := by decide +kernel

private def box30398_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_7_gram1_run32 0 0 4 7 (-119489585275949) true).map Grid.toRows)
private def box30398_7_gram1_right : Option (Grid 12) := box30398_7_gram1_rightRows.map Grid.ofRows
private theorem box30398_7_gram1_right_eq : splitChild? row30398Orientation.signs box30398_7_gram1_run32 0 0 4 7 (-119489585275949) true = box30398_7_gram1_right := by decide +kernel

private def box30398_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_7_gram1_left.bind (run row30398Orientation.signs 17 0x321021b9b1879187318792b632b671b4b6a47184ba7492b3b632ba817481847132b0))).map Grid.toRows)
private def box30398_7_gram2_run0 : Option (Grid 12) := box30398_7_gram2_run0Rows.map Grid.ofRows
private theorem box30398_7_gram2_run0_eq : (box30398_7_gram1_left.bind (run row30398Orientation.signs 17 0x321021b9b1879187318792b632b671b4b6a47184ba7492b3b632ba817481847132b0)) = box30398_7_gram2_run0 := by decide +kernel

private theorem box30398_7_gram2_run : box30398_7_gram1_left.bind (run row30398Orientation.signs 17 0x321021b9b1879187318792b632b671b4b6a47184ba7492b3b632ba817481847132b0) = box30398_7_gram2_run0 :=
  box30398_7_gram2_run0_eq

def box30398_7_gram2 : Tree 12 := .close 17 0x321021b9b1879187318792b632b671b4b6a47184ba7492b3b632ba817481847132b0
private theorem box30398_7_gram2_checked : box30398_7_gram2.checkToFrom row30398Orientation.signs (fun _ => false) box30398_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box30398_7_gram2_run (by decide +kernel)

private def box30398_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_7_gram1_right.bind (run row30398Orientation.signs 17 0xb09690b36052b0515021213032b9318792b671b4b6a4ba74b97465b392b3b63232b0))).map Grid.toRows)
private def box30398_7_gram3_run0 : Option (Grid 12) := box30398_7_gram3_run0Rows.map Grid.ofRows
private theorem box30398_7_gram3_run0_eq : (box30398_7_gram1_right.bind (run row30398Orientation.signs 17 0xb09690b36052b0515021213032b9318792b671b4b6a4ba74b97465b392b3b63232b0)) = box30398_7_gram3_run0 := by decide +kernel

private theorem box30398_7_gram3_run : box30398_7_gram1_right.bind (run row30398Orientation.signs 17 0xb09690b36052b0515021213032b9318792b671b4b6a4ba74b97465b392b3b63232b0) = box30398_7_gram3_run0 :=
  box30398_7_gram3_run0_eq

def box30398_7_gram3 : Tree 12 := .close 17 0xb09690b36052b0515021213032b9318792b671b4b6a4ba74b97465b392b3b63232b0
private theorem box30398_7_gram3_checked : box30398_7_gram3.checkToFrom row30398Orientation.signs (fun _ => false) box30398_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box30398_7_gram3_run (by decide +kernel)

def box30398_7_gram1 : Tree 12 := .split 42 0xa8b7b0515041b18771b4b6a4ba7454b37481b081b05150414397b18771b4748171b4748171b4748171b4ba817481b18771b4748171b4748171b454b374815081408181b571b454b1748164974397b18771b47184 4 7 (-119489585275949) box30398_7_gram2 box30398_7_gram3
private theorem box30398_7_gram1_checked : box30398_7_gram1.checkToFrom row30398Orientation.signs (fun _ => false) box30398_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box30398_7_gram1_run box30398_7_gram1_left_eq box30398_7_gram1_right_eq box30398_7_gram2_checked box30398_7_gram3_checked

private def box30398_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_7_gram0_right.bind (run row30398Orientation.signs 32 0xa8b7b897a987b38731b5b9a4a9b7a8b7b897a987b387b9a4a9b7a8b7b897a987b9a4b1a8a9b7a8b7b897a987b9a4a9b7a8b7b897a987b9a4a9b7a8b7b897a987b9a4a9b7a8b7b897b9a4a9b7b9a4a9b7a987a8b7ba74))).map Grid.toRows)
private def box30398_7_gram4_run0 : Option (Grid 12) := box30398_7_gram4_run0Rows.map Grid.ofRows
private theorem box30398_7_gram4_run0_eq : (box30398_7_gram0_right.bind (run row30398Orientation.signs 32 0xa8b7b897a987b38731b5b9a4a9b7a8b7b897a987b387b9a4a9b7a8b7b897a987b9a4b1a8a9b7a8b7b897a987b9a4a9b7a8b7b897a987b9a4a9b7a8b7b897a987b9a4a9b7a8b7b897b9a4a9b7b9a4a9b7a987a8b7ba74)) = box30398_7_gram4_run0 := by decide +kernel

private def box30398_7_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_7_gram4_run0.bind (run row30398Orientation.signs 11 0xa8b7b897a987b38731b5b9a4a9b7a8b7b897a987b387))).map Grid.toRows)
private def box30398_7_gram4_run32 : Option (Grid 12) := box30398_7_gram4_run32Rows.map Grid.ofRows
private theorem box30398_7_gram4_run32_eq : (box30398_7_gram4_run0.bind (run row30398Orientation.signs 11 0xa8b7b897a987b38731b5b9a4a9b7a8b7b897a987b387)) = box30398_7_gram4_run32 := by decide +kernel

private theorem box30398_7_gram4_run : box30398_7_gram0_right.bind (run row30398Orientation.signs 43 0xa8b7b897a987b38731b5b9a4a9b7a8b7b897a987b387b9a4a9b7a8b7b897a987b9a4b1a8a9b7a8b7b897a987b9a4a9b7a8b7b897a987b9a4a9b7a8b7b897a987b9a4a9b7a8b7b897b9a4a9b7b9a4a9b7a987a8b7ba74) = box30398_7_gram4_run32 :=
  run_from_eq row30398Orientation.signs 32 11 0xa8b7b897a987b38731b5b9a4a9b7a8b7b897a987b387b9a4a9b7a8b7b897a987b9a4b1a8a9b7a8b7b897a987b9a4a9b7a8b7b897a987b9a4a9b7a8b7b897a987b9a4a9b7a8b7b897b9a4a9b7b9a4a9b7a987a8b7ba74 box30398_7_gram4_run0_eq (box30398_7_gram4_run32_eq)

private def box30398_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_7_gram4_run32 0 0 4 7 (-59900670088558) false).map Grid.toRows)
private def box30398_7_gram4_left : Option (Grid 12) := box30398_7_gram4_leftRows.map Grid.ofRows
private theorem box30398_7_gram4_left_eq : splitChild? row30398Orientation.signs box30398_7_gram4_run32 0 0 4 7 (-59900670088558) false = box30398_7_gram4_left := by decide +kernel

private def box30398_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_7_gram4_run32 0 0 4 7 (-59900670088558) true).map Grid.toRows)
private def box30398_7_gram4_right : Option (Grid 12) := box30398_7_gram4_rightRows.map Grid.ofRows
private theorem box30398_7_gram4_right_eq : splitChild? row30398Orientation.signs box30398_7_gram4_run32 0 0 4 7 (-59900670088558) true = box30398_7_gram4_right := by decide +kernel

private def box30398_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_7_gram4_left.bind (run row30398Orientation.signs 32 0x4031432140214230213043203120321032b921a8829792a642a6a29631b592b372b382a1a28142302130321072b932b953988297958792a6a29631b5b9a495b375b3a2b392b372b32153321072b932b975b8a3b7b897a987b387a38792a631b5b9a4a184a2b372b3215340813210a8b7b89784976497a3974397a987b387a387438781b531b5b9a4ba74a9742153))).map Grid.toRows)
private def box30398_7_gram5_run0 : Option (Grid 12) := box30398_7_gram5_run0Rows.map Grid.ofRows
private theorem box30398_7_gram5_run0_eq : (box30398_7_gram4_left.bind (run row30398Orientation.signs 32 0x4031432140214230213043203120321032b921a8829792a642a6a29631b592b372b382a1a28142302130321072b932b953988297958792a6a29631b5b9a495b375b3a2b392b372b32153321072b932b975b8a3b7b897a987b387a38792a631b5b9a4a184a2b372b3215340813210a8b7b89784976497a3974397a987b387a387438781b531b5b9a4ba74a9742153)) = box30398_7_gram5_run0 := by decide +kernel

private def box30398_7_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_7_gram5_run0.bind (run row30398Orientation.signs 32 0x4031432140214230213043203120321032b921a8829792a642a6a29631b592b372b382a1a28142302130321072b932b953988297958792a6a29631b5b9a495b375b3a2b392b372b32153321072b9))).map Grid.toRows)
private def box30398_7_gram5_run32 : Option (Grid 12) := box30398_7_gram5_run32Rows.map Grid.ofRows
private theorem box30398_7_gram5_run32_eq : (box30398_7_gram5_run0.bind (run row30398Orientation.signs 32 0x4031432140214230213043203120321032b921a8829792a642a6a29631b592b372b382a1a28142302130321072b932b953988297958792a6a29631b5b9a495b375b3a2b392b372b32153321072b9)) = box30398_7_gram5_run32 := by decide +kernel

private def box30398_7_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_7_gram5_run32.bind (run row30398Orientation.signs 7 0x4031432140214230213043203120))).map Grid.toRows)
private def box30398_7_gram5_run64 : Option (Grid 12) := box30398_7_gram5_run64Rows.map Grid.ofRows
private theorem box30398_7_gram5_run64_eq : (box30398_7_gram5_run32.bind (run row30398Orientation.signs 7 0x4031432140214230213043203120)) = box30398_7_gram5_run64 := by decide +kernel

private theorem box30398_7_gram5_run : box30398_7_gram4_left.bind (run row30398Orientation.signs 71 0x4031432140214230213043203120321032b921a8829792a642a6a29631b592b372b382a1a28142302130321072b932b953988297958792a6a29631b5b9a495b375b3a2b392b372b32153321072b932b975b8a3b7b897a987b387a38792a631b5b9a4a184a2b372b3215340813210a8b7b89784976497a3974397a987b387a387438781b531b5b9a4ba74a9742153) = box30398_7_gram5_run64 :=
  run_from_eq row30398Orientation.signs 32 39 0x4031432140214230213043203120321032b921a8829792a642a6a29631b592b372b382a1a28142302130321072b932b953988297958792a6a29631b5b9a495b375b3a2b392b372b32153321072b932b975b8a3b7b897a987b387a38792a631b5b9a4a184a2b372b3215340813210a8b7b89784976497a3974397a987b387a387438781b531b5b9a4ba74a9742153 box30398_7_gram5_run0_eq (run_from_eq row30398Orientation.signs 32 7 0x4031432140214230213043203120321032b921a8829792a642a6a29631b592b372b382a1a28142302130321072b932b953988297958792a6a29631b5b9a495b375b3a2b392b372b32153321072b9 box30398_7_gram5_run32_eq (box30398_7_gram5_run64_eq))

def box30398_7_gram5 : Tree 12 := .close 71 0x4031432140214230213043203120321032b921a8829792a642a6a29631b592b372b382a1a28142302130321072b932b953988297958792a6a29631b5b9a495b375b3a2b392b372b32153321072b932b975b8a3b7b897a987b387a38792a631b5b9a4a184a2b372b3215340813210a8b7b89784976497a3974397a987b387a387438781b531b5b9a4ba74a9742153
private theorem box30398_7_gram5_checked : box30398_7_gram5.checkToFrom row30398Orientation.signs (fun _ => false) box30398_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box30398_7_gram5_run (by decide +kernel)

private def box30398_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_7_gram4_right.bind (run row30398Orientation.signs 1 0xba74))).map Grid.toRows)
private def box30398_7_gram6_run0 : Option (Grid 12) := box30398_7_gram6_run0Rows.map Grid.ofRows
private theorem box30398_7_gram6_run0_eq : (box30398_7_gram4_right.bind (run row30398Orientation.signs 1 0xba74)) = box30398_7_gram6_run0 := by decide +kernel

private theorem box30398_7_gram6_run : box30398_7_gram4_right.bind (run row30398Orientation.signs 1 0xba74) = box30398_7_gram6_run0 :=
  box30398_7_gram6_run0_eq

def box30398_7_gram6 : Tree 12 := .close 1 0xba74
private theorem box30398_7_gram6_checked : box30398_7_gram6.checkToFrom row30398Orientation.signs (fun _ => false) box30398_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box30398_7_gram6_run (by decide +kernel)

def box30398_7_gram4 : Tree 12 := .split 43 0xa8b7b897a987b38731b5b9a4a9b7a8b7b897a987b387b9a4a9b7a8b7b897a987b9a4b1a8a9b7a8b7b897a987b9a4a9b7a8b7b897a987b9a4a9b7a8b7b897a987b9a4a9b7a8b7b897b9a4a9b7b9a4a9b7a987a8b7ba74 4 7 (-59900670088558) box30398_7_gram5 box30398_7_gram6
private theorem box30398_7_gram4_checked : box30398_7_gram4.checkToFrom row30398Orientation.signs (fun _ => false) box30398_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box30398_7_gram4_run box30398_7_gram4_left_eq box30398_7_gram4_right_eq box30398_7_gram5_checked box30398_7_gram6_checked

def box30398_7_gram0 : Tree 12 := .split 6 0x3260b387b1a87498b897b893 4 7 (-95395621312866) box30398_7_gram1 box30398_7_gram4
private theorem box30398_7_gram0_checked : box30398_7_gram0.checkToFrom row30398Orientation.signs (fun _ => false) box30398_7_start = true :=
  Tree.checkToFrom_split_eq box30398_7_gram0_run box30398_7_gram0_left_eq box30398_7_gram0_right_eq box30398_7_gram1_checked box30398_7_gram4_checked

def box30398_7 : CoherenceTree 12 := .box box30398_7_gram0

theorem box30398_7_checked : box30398_7.withAngles row30398Pattern row30398Orientation.signs row30398Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30398Pattern) (s := row30398Orientation.signs) (cuts := row30398Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box30398_7_gram0)
    box30398_7_start_eq box30398_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
