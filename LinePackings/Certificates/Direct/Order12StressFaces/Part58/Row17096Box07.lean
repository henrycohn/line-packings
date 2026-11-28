module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17096Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17096Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17096 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17096_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17096Pattern row17096Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box17096_7_start : Option (Grid 12) := box17096_7_startRows.map Grid.ofRows
private theorem box17096_7_start_eq : (some (angleStart row17096Pattern row17096Cuts (207112806300908, 207482242207841))) = box17096_7_start := by decide +kernel

private def box17096_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_7_start.bind (run row17096Orientation.signs 9 0xb263613063b951a865977382438251429460))).map Grid.toRows)
private def box17096_7_gram0_run0 : Option (Grid 12) := box17096_7_gram0_run0Rows.map Grid.ofRows
private theorem box17096_7_gram0_run0_eq : (box17096_7_start.bind (run row17096Orientation.signs 9 0xb263613063b951a865977382438251429460)) = box17096_7_gram0_run0 := by decide +kernel

private theorem box17096_7_gram0_run : box17096_7_start.bind (run row17096Orientation.signs 9 0xb263613063b951a865977382438251429460) = box17096_7_gram0_run0 :=
  box17096_7_gram0_run0_eq

private def box17096_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_7_gram0_run0 0 0 2 9 (-130003205782059) false).map Grid.toRows)
private def box17096_7_gram0_left : Option (Grid 12) := box17096_7_gram0_leftRows.map Grid.ofRows
private theorem box17096_7_gram0_left_eq : splitChild? row17096Orientation.signs box17096_7_gram0_run0 0 0 2 9 (-130003205782059) false = box17096_7_gram0_left := by decide +kernel

private def box17096_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_7_gram0_run0 0 0 2 9 (-130003205782059) true).map Grid.toRows)
private def box17096_7_gram0_right : Option (Grid 12) := box17096_7_gram0_rightRows.map Grid.ofRows
private theorem box17096_7_gram0_right_eq : splitChild? row17096Orientation.signs box17096_7_gram0_run0 0 0 2 9 (-130003205782059) true = box17096_7_gram0_right := by decide +kernel

private def box17096_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_7_gram0_left.bind (run row17096Orientation.signs 8 0xa28787a2a28787a232b9a28787959832))).map Grid.toRows)
private def box17096_7_gram1_run0 : Option (Grid 12) := box17096_7_gram1_run0Rows.map Grid.ofRows
private theorem box17096_7_gram1_run0_eq : (box17096_7_gram0_left.bind (run row17096Orientation.signs 8 0xa28787a2a28787a232b9a28787959832)) = box17096_7_gram1_run0 := by decide +kernel

private theorem box17096_7_gram1_run : box17096_7_gram0_left.bind (run row17096Orientation.signs 8 0xa28787a2a28787a232b9a28787959832) = box17096_7_gram1_run0 :=
  box17096_7_gram1_run0_eq

private def box17096_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_7_gram1_run0 0 0 2 3 (62509186938967) false).map Grid.toRows)
private def box17096_7_gram1_left : Option (Grid 12) := box17096_7_gram1_leftRows.map Grid.ofRows
private theorem box17096_7_gram1_left_eq : splitChild? row17096Orientation.signs box17096_7_gram1_run0 0 0 2 3 (62509186938967) false = box17096_7_gram1_left := by decide +kernel

private def box17096_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_7_gram1_run0 0 0 2 3 (62509186938967) true).map Grid.toRows)
private def box17096_7_gram1_right : Option (Grid 12) := box17096_7_gram1_rightRows.map Grid.ofRows
private theorem box17096_7_gram1_right_eq : splitChild? row17096Orientation.signs box17096_7_gram1_run0 0 0 2 3 (62509186938967) true = box17096_7_gram1_right := by decide +kernel

private def box17096_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_7_gram1_left.bind (run row17096Orientation.signs 25 0x65a7a3b6ba8484a2a276a672a276a672a276a672a276a672a276a672a276a672a276a672a276a672a67171a5713273628432))).map Grid.toRows)
private def box17096_7_gram2_run0 : Option (Grid 12) := box17096_7_gram2_run0Rows.map Grid.ofRows
private theorem box17096_7_gram2_run0_eq : (box17096_7_gram1_left.bind (run row17096Orientation.signs 25 0x65a7a3b6ba8484a2a276a672a276a672a276a672a276a672a276a672a276a672a276a672a276a672a67171a5713273628432)) = box17096_7_gram2_run0 := by decide +kernel

private theorem box17096_7_gram2_run : box17096_7_gram1_left.bind (run row17096Orientation.signs 25 0x65a7a3b6ba8484a2a276a672a276a672a276a672a276a672a276a672a276a672a276a672a276a672a67171a5713273628432) = box17096_7_gram2_run0 :=
  box17096_7_gram2_run0_eq

private def box17096_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_7_gram2_run0 0 0 2 9 (-168742723994950) false).map Grid.toRows)
private def box17096_7_gram2_left : Option (Grid 12) := box17096_7_gram2_leftRows.map Grid.ofRows
private theorem box17096_7_gram2_left_eq : splitChild? row17096Orientation.signs box17096_7_gram2_run0 0 0 2 9 (-168742723994950) false = box17096_7_gram2_left := by decide +kernel

private def box17096_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_7_gram2_run0 0 0 2 9 (-168742723994950) true).map Grid.toRows)
private def box17096_7_gram2_right : Option (Grid 12) := box17096_7_gram2_rightRows.map Grid.ofRows
private theorem box17096_7_gram2_right_eq : splitChild? row17096Orientation.signs box17096_7_gram2_run0 0 0 2 9 (-168742723994950) true = box17096_7_gram2_right := by decide +kernel

private def box17096_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_7_gram2_left.bind (run row17096Orientation.signs 9 0xa276a295a6759265a9836592a382a962a932))).map Grid.toRows)
private def box17096_7_gram3_run0 : Option (Grid 12) := box17096_7_gram3_run0Rows.map Grid.ofRows
private theorem box17096_7_gram3_run0_eq : (box17096_7_gram2_left.bind (run row17096Orientation.signs 9 0xa276a295a6759265a9836592a382a962a932)) = box17096_7_gram3_run0 := by decide +kernel

private theorem box17096_7_gram3_run : box17096_7_gram2_left.bind (run row17096Orientation.signs 9 0xa276a295a6759265a9836592a382a962a932) = box17096_7_gram3_run0 :=
  box17096_7_gram3_run0_eq

def box17096_7_gram3 : Tree 12 := .close 9 0xa276a295a6759265a9836592a382a962a932
private theorem box17096_7_gram3_checked : box17096_7_gram3.checkToFrom row17096Orientation.signs (fun _ => false) box17096_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box17096_7_gram3_run (by decide +kernel)

private def box17096_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_7_gram2_right.bind (run row17096Orientation.signs 10 0xa276a295a675a983a382a9627562a652a9646592))).map Grid.toRows)
private def box17096_7_gram4_run0 : Option (Grid 12) := box17096_7_gram4_run0Rows.map Grid.ofRows
private theorem box17096_7_gram4_run0_eq : (box17096_7_gram2_right.bind (run row17096Orientation.signs 10 0xa276a295a675a983a382a9627562a652a9646592)) = box17096_7_gram4_run0 := by decide +kernel

private theorem box17096_7_gram4_run : box17096_7_gram2_right.bind (run row17096Orientation.signs 10 0xa276a295a675a983a382a9627562a652a9646592) = box17096_7_gram4_run0 :=
  box17096_7_gram4_run0_eq

def box17096_7_gram4 : Tree 12 := .close 10 0xa276a295a675a983a382a9627562a652a9646592
private theorem box17096_7_gram4_checked : box17096_7_gram4.checkToFrom row17096Orientation.signs (fun _ => false) box17096_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box17096_7_gram4_run (by decide +kernel)

def box17096_7_gram2 : Tree 12 := .split 25 0x65a7a3b6ba8484a2a276a672a276a672a276a672a276a672a276a672a276a672a276a672a276a672a67171a5713273628432 2 9 (-168742723994950) box17096_7_gram3 box17096_7_gram4
private theorem box17096_7_gram2_checked : box17096_7_gram2.checkToFrom row17096Orientation.signs (fun _ => false) box17096_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box17096_7_gram2_run box17096_7_gram2_left_eq box17096_7_gram2_right_eq box17096_7_gram3_checked box17096_7_gram4_checked

private def box17096_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_7_gram1_right.bind (run row17096Orientation.signs 18 0x42a774a642a5a295a964a26494b354b3a983a672a64253425432a2819231a32143212130))).map Grid.toRows)
private def box17096_7_gram5_run0 : Option (Grid 12) := box17096_7_gram5_run0Rows.map Grid.ofRows
private theorem box17096_7_gram5_run0_eq : (box17096_7_gram1_right.bind (run row17096Orientation.signs 18 0x42a774a642a5a295a964a26494b354b3a983a672a64253425432a2819231a32143212130)) = box17096_7_gram5_run0 := by decide +kernel

private theorem box17096_7_gram5_run : box17096_7_gram1_right.bind (run row17096Orientation.signs 18 0x42a774a642a5a295a964a26494b354b3a983a672a64253425432a2819231a32143212130) = box17096_7_gram5_run0 :=
  box17096_7_gram5_run0_eq

def box17096_7_gram5 : Tree 12 := .close 18 0x42a774a642a5a295a964a26494b354b3a983a672a64253425432a2819231a32143212130
private theorem box17096_7_gram5_checked : box17096_7_gram5.checkToFrom row17096Orientation.signs (fun _ => false) box17096_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box17096_7_gram5_run (by decide +kernel)

def box17096_7_gram1 : Tree 12 := .split 8 0xa28787a2a28787a232b9a28787959832 2 3 (62509186938967) box17096_7_gram2 box17096_7_gram5
private theorem box17096_7_gram1_checked : box17096_7_gram1.checkToFrom row17096Orientation.signs (fun _ => false) box17096_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box17096_7_gram1_run box17096_7_gram1_left_eq box17096_7_gram1_right_eq box17096_7_gram2_checked box17096_7_gram5_checked

private def box17096_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_7_gram0_right.bind (run row17096Orientation.signs 4 0x3280a287b2959452))).map Grid.toRows)
private def box17096_7_gram6_run0 : Option (Grid 12) := box17096_7_gram6_run0Rows.map Grid.ofRows
private theorem box17096_7_gram6_run0_eq : (box17096_7_gram0_right.bind (run row17096Orientation.signs 4 0x3280a287b2959452)) = box17096_7_gram6_run0 := by decide +kernel

private theorem box17096_7_gram6_run : box17096_7_gram0_right.bind (run row17096Orientation.signs 4 0x3280a287b2959452) = box17096_7_gram6_run0 :=
  box17096_7_gram6_run0_eq

private def box17096_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_7_gram6_run0 0 0 2 3 (81836358536370) false).map Grid.toRows)
private def box17096_7_gram6_left : Option (Grid 12) := box17096_7_gram6_leftRows.map Grid.ofRows
private theorem box17096_7_gram6_left_eq : splitChild? row17096Orientation.signs box17096_7_gram6_run0 0 0 2 3 (81836358536370) false = box17096_7_gram6_left := by decide +kernel

private def box17096_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_7_gram6_run0 0 0 2 3 (81836358536370) true).map Grid.toRows)
private def box17096_7_gram6_right : Option (Grid 12) := box17096_7_gram6_rightRows.map Grid.ofRows
private theorem box17096_7_gram6_right_eq : splitChild? row17096Orientation.signs box17096_7_gram6_run0 0 0 2 3 (81836358536370) true = box17096_7_gram6_right := by decide +kernel

private theorem box17096_7_gram7_run : box17096_7_gram6_left.bind (run row17096Orientation.signs 0 0x0) = box17096_7_gram6_left :=
  run_from_zero row17096Orientation.signs 0 box17096_7_gram6_left

private def box17096_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_7_gram6_left 0 0 2 9 (-91263687569168) false).map Grid.toRows)
private def box17096_7_gram7_left : Option (Grid 12) := box17096_7_gram7_leftRows.map Grid.ofRows
private theorem box17096_7_gram7_left_eq : splitChild? row17096Orientation.signs box17096_7_gram6_left 0 0 2 9 (-91263687569168) false = box17096_7_gram7_left := by decide +kernel

private def box17096_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_7_gram6_left 0 0 2 9 (-91263687569168) true).map Grid.toRows)
private def box17096_7_gram7_right : Option (Grid 12) := box17096_7_gram7_rightRows.map Grid.ofRows
private theorem box17096_7_gram7_right_eq : splitChild? row17096Orientation.signs box17096_7_gram6_left 0 0 2 9 (-91263687569168) true = box17096_7_gram7_right := by decide +kernel

private def box17096_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_7_gram7_left.bind (run row17096Orientation.signs 5 0x42b554a7756265927492))).map Grid.toRows)
private def box17096_7_gram8_run0 : Option (Grid 12) := box17096_7_gram8_run0Rows.map Grid.ofRows
private theorem box17096_7_gram8_run0_eq : (box17096_7_gram7_left.bind (run row17096Orientation.signs 5 0x42b554a7756265927492)) = box17096_7_gram8_run0 := by decide +kernel

private theorem box17096_7_gram8_run : box17096_7_gram7_left.bind (run row17096Orientation.signs 5 0x42b554a7756265927492) = box17096_7_gram8_run0 :=
  box17096_7_gram8_run0_eq

def box17096_7_gram8 : Tree 12 := .close 5 0x42b554a7756265927492
private theorem box17096_7_gram8_checked : box17096_7_gram8.checkToFrom row17096Orientation.signs (fun _ => false) box17096_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box17096_7_gram8_run (by decide +kernel)

private def box17096_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_7_gram7_right.bind (run row17096Orientation.signs 7 0x427642b574a5b295749254929462))).map Grid.toRows)
private def box17096_7_gram9_run0 : Option (Grid 12) := box17096_7_gram9_run0Rows.map Grid.ofRows
private theorem box17096_7_gram9_run0_eq : (box17096_7_gram7_right.bind (run row17096Orientation.signs 7 0x427642b574a5b295749254929462)) = box17096_7_gram9_run0 := by decide +kernel

private theorem box17096_7_gram9_run : box17096_7_gram7_right.bind (run row17096Orientation.signs 7 0x427642b574a5b295749254929462) = box17096_7_gram9_run0 :=
  box17096_7_gram9_run0_eq

def box17096_7_gram9 : Tree 12 := .close 7 0x427642b574a5b295749254929462
private theorem box17096_7_gram9_checked : box17096_7_gram9.checkToFrom row17096Orientation.signs (fun _ => false) box17096_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box17096_7_gram9_run (by decide +kernel)

def box17096_7_gram7 : Tree 12 := .split 0 0x0 2 9 (-91263687569168) box17096_7_gram8 box17096_7_gram9
private theorem box17096_7_gram7_checked : box17096_7_gram7.checkToFrom row17096Orientation.signs (fun _ => false) box17096_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box17096_7_gram7_run box17096_7_gram7_left_eq box17096_7_gram7_right_eq box17096_7_gram8_checked box17096_7_gram9_checked

private def box17096_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_7_gram6_right.bind (run row17096Orientation.signs 15 0x42a774a6a27642a5a26454b3a672a64253425432a2813281432182302130))).map Grid.toRows)
private def box17096_7_gram10_run0 : Option (Grid 12) := box17096_7_gram10_run0Rows.map Grid.ofRows
private theorem box17096_7_gram10_run0_eq : (box17096_7_gram6_right.bind (run row17096Orientation.signs 15 0x42a774a6a27642a5a26454b3a672a64253425432a2813281432182302130)) = box17096_7_gram10_run0 := by decide +kernel

private theorem box17096_7_gram10_run : box17096_7_gram6_right.bind (run row17096Orientation.signs 15 0x42a774a6a27642a5a26454b3a672a64253425432a2813281432182302130) = box17096_7_gram10_run0 :=
  box17096_7_gram10_run0_eq

def box17096_7_gram10 : Tree 12 := .close 15 0x42a774a6a27642a5a26454b3a672a64253425432a2813281432182302130
private theorem box17096_7_gram10_checked : box17096_7_gram10.checkToFrom row17096Orientation.signs (fun _ => false) box17096_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box17096_7_gram10_run (by decide +kernel)

def box17096_7_gram6 : Tree 12 := .split 4 0x3280a287b2959452 2 3 (81836358536370) box17096_7_gram7 box17096_7_gram10
private theorem box17096_7_gram6_checked : box17096_7_gram6.checkToFrom row17096Orientation.signs (fun _ => false) box17096_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box17096_7_gram6_run box17096_7_gram6_left_eq box17096_7_gram6_right_eq box17096_7_gram7_checked box17096_7_gram10_checked

def box17096_7_gram0 : Tree 12 := .split 9 0xb263613063b951a865977382438251429460 2 9 (-130003205782059) box17096_7_gram1 box17096_7_gram6
private theorem box17096_7_gram0_checked : box17096_7_gram0.checkToFrom row17096Orientation.signs (fun _ => false) box17096_7_start = true :=
  Tree.checkToFrom_split_eq box17096_7_gram0_run box17096_7_gram0_left_eq box17096_7_gram0_right_eq box17096_7_gram1_checked box17096_7_gram6_checked

def box17096_7 : CoherenceTree 12 := .box box17096_7_gram0

theorem box17096_7_checked : box17096_7.withAngles row17096Pattern row17096Orientation.signs row17096Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17096Pattern) (s := row17096Orientation.signs) (cuts := row17096Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box17096_7_gram0)
    box17096_7_start_eq box17096_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
