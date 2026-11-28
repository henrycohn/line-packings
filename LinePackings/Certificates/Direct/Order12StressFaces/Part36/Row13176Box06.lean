module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13176Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13176Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13176 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13176_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13176Pattern row13176Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box13176_6_start : Option (Grid 12) := box13176_6_startRows.map Grid.ofRows
private theorem box13176_6_start_eq : (some (angleStart row13176Pattern row13176Cuts (207112806300908, 207482242207841))) = box13176_6_start := by decide +kernel

private def box13176_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_6_start.bind (run row13176Orientation.signs 32 0x90b860b892a642a69286a276b2a582a5b074a2514251405121305074a8b3a372a251405132702130612061ba60b85074a15495b4b1745174b05470548193908340313270213051ba86b964b963b943b993b853b854b754a7b1a7a9b6a8b597b491b4b174b0836372))).map Grid.toRows)
private def box13176_6_gram0_run0 : Option (Grid 12) := box13176_6_gram0_run0Rows.map Grid.ofRows
private theorem box13176_6_gram0_run0_eq : (box13176_6_start.bind (run row13176Orientation.signs 32 0x90b860b892a642a69286a276b2a582a5b074a2514251405121305074a8b3a372a251405132702130612061ba60b85074a15495b4b1745174b05470548193908340313270213051ba86b964b963b943b993b853b854b754a7b1a7a9b6a8b597b491b4b174b0836372)) = box13176_6_gram0_run0 := by decide +kernel

private def box13176_6_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_6_gram0_run0.bind (run row13176Orientation.signs 20 0x90b860b892a642a69286a276b2a582a5b074a2514251405121305074a8b3a372a251405132702130))).map Grid.toRows)
private def box13176_6_gram0_run32 : Option (Grid 12) := box13176_6_gram0_run32Rows.map Grid.ofRows
private theorem box13176_6_gram0_run32_eq : (box13176_6_gram0_run0.bind (run row13176Orientation.signs 20 0x90b860b892a642a69286a276b2a582a5b074a2514251405121305074a8b3a372a251405132702130)) = box13176_6_gram0_run32 := by decide +kernel

private theorem box13176_6_gram0_run : box13176_6_start.bind (run row13176Orientation.signs 52 0x90b860b892a642a69286a276b2a582a5b074a2514251405121305074a8b3a372a251405132702130612061ba60b85074a15495b4b1745174b05470548193908340313270213051ba86b964b963b943b993b853b854b754a7b1a7a9b6a8b597b491b4b174b0836372) = box13176_6_gram0_run32 :=
  run_from_eq row13176Orientation.signs 32 20 0x90b860b892a642a69286a276b2a582a5b074a2514251405121305074a8b3a372a251405132702130612061ba60b85074a15495b4b1745174b05470548193908340313270213051ba86b964b963b943b993b853b854b754a7b1a7a9b6a8b597b491b4b174b0836372 box13176_6_gram0_run0_eq (box13176_6_gram0_run32_eq)

private def box13176_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_6_gram0_run32 0 0 1 6 (25047408427697) false).map Grid.toRows)
private def box13176_6_gram0_left : Option (Grid 12) := box13176_6_gram0_leftRows.map Grid.ofRows
private theorem box13176_6_gram0_left_eq : splitChild? row13176Orientation.signs box13176_6_gram0_run32 0 0 1 6 (25047408427697) false = box13176_6_gram0_left := by decide +kernel

private def box13176_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_6_gram0_run32 0 0 1 6 (25047408427697) true).map Grid.toRows)
private def box13176_6_gram0_right : Option (Grid 12) := box13176_6_gram0_rightRows.map Grid.ofRows
private theorem box13176_6_gram0_right_eq : splitChild? row13176Orientation.signs box13176_6_gram0_run32 0 0 1 6 (25047408427697) true = box13176_6_gram0_right := by decide +kernel

private def box13176_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_6_gram0_left.bind (run row13176Orientation.signs 26 0x70547093706390625062605265a150816351405160b861a8a8b797b687b681a681a5a86565a46174b07470546472506276a165a1))).map Grid.toRows)
private def box13176_6_gram1_run0 : Option (Grid 12) := box13176_6_gram1_run0Rows.map Grid.ofRows
private theorem box13176_6_gram1_run0_eq : (box13176_6_gram0_left.bind (run row13176Orientation.signs 26 0x70547093706390625062605265a150816351405160b861a8a8b797b687b681a681a5a86565a46174b07470546472506276a165a1)) = box13176_6_gram1_run0 := by decide +kernel

private theorem box13176_6_gram1_run : box13176_6_gram0_left.bind (run row13176Orientation.signs 26 0x70547093706390625062605265a150816351405160b861a8a8b797b687b681a681a5a86565a46174b07470546472506276a165a1) = box13176_6_gram1_run0 :=
  box13176_6_gram1_run0_eq

def box13176_6_gram1 : Tree 12 := .close 26 0x70547093706390625062605265a150816351405160b861a8a8b797b687b681a681a5a86565a46174b07470546472506276a165a1
private theorem box13176_6_gram1_checked : box13176_6_gram1.checkToFrom row13176Orientation.signs (fun _ => false) box13176_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box13176_6_gram1_run (by decide +kernel)

private def box13176_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_6_gram0_right.bind (run row13176Orientation.signs 3 0x97b676a164a1))).map Grid.toRows)
private def box13176_6_gram2_run0 : Option (Grid 12) := box13176_6_gram2_run0Rows.map Grid.ofRows
private theorem box13176_6_gram2_run0_eq : (box13176_6_gram0_right.bind (run row13176Orientation.signs 3 0x97b676a164a1)) = box13176_6_gram2_run0 := by decide +kernel

private theorem box13176_6_gram2_run : box13176_6_gram0_right.bind (run row13176Orientation.signs 3 0x97b676a164a1) = box13176_6_gram2_run0 :=
  box13176_6_gram2_run0_eq

private def box13176_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_6_gram2_run0 0 0 0 9 (-55512116223485) false).map Grid.toRows)
private def box13176_6_gram2_left : Option (Grid 12) := box13176_6_gram2_leftRows.map Grid.ofRows
private theorem box13176_6_gram2_left_eq : splitChild? row13176Orientation.signs box13176_6_gram2_run0 0 0 0 9 (-55512116223485) false = box13176_6_gram2_left := by decide +kernel

private def box13176_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_6_gram2_run0 0 0 0 9 (-55512116223485) true).map Grid.toRows)
private def box13176_6_gram2_right : Option (Grid 12) := box13176_6_gram2_rightRows.map Grid.ofRows
private theorem box13176_6_gram2_right_eq : splitChild? row13176Orientation.signs box13176_6_gram2_run0 0 0 0 9 (-55512116223485) true = box13176_6_gram2_right := by decide +kernel

private theorem box13176_6_gram3_run : box13176_6_gram2_left.bind (run row13176Orientation.signs 0 0x0) = box13176_6_gram2_left :=
  run_from_zero row13176Orientation.signs 0 box13176_6_gram2_left

private def box13176_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_6_gram2_left 0 0 8 10 (49145127817913) false).map Grid.toRows)
private def box13176_6_gram3_left : Option (Grid 12) := box13176_6_gram3_leftRows.map Grid.ofRows
private theorem box13176_6_gram3_left_eq : splitChild? row13176Orientation.signs box13176_6_gram2_left 0 0 8 10 (49145127817913) false = box13176_6_gram3_left := by decide +kernel

private def box13176_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_6_gram2_left 0 0 8 10 (49145127817913) true).map Grid.toRows)
private def box13176_6_gram3_right : Option (Grid 12) := box13176_6_gram3_rightRows.map Grid.ofRows
private theorem box13176_6_gram3_right_eq : splitChild? row13176Orientation.signs box13176_6_gram2_left 0 0 8 10 (49145127817913) true = box13176_6_gram3_right := by decide +kernel

private def box13176_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_6_gram3_left.bind (run row13176Orientation.signs 17 0x429792a6978595a4a974a2549742429792a642a6a296a985978595a487baa9b8a985))).map Grid.toRows)
private def box13176_6_gram4_run0 : Option (Grid 12) := box13176_6_gram4_run0Rows.map Grid.ofRows
private theorem box13176_6_gram4_run0_eq : (box13176_6_gram3_left.bind (run row13176Orientation.signs 17 0x429792a6978595a4a974a2549742429792a642a6a296a985978595a487baa9b8a985)) = box13176_6_gram4_run0 := by decide +kernel

private theorem box13176_6_gram4_run : box13176_6_gram3_left.bind (run row13176Orientation.signs 17 0x429792a6978595a4a974a2549742429792a642a6a296a985978595a487baa9b8a985) = box13176_6_gram4_run0 :=
  box13176_6_gram4_run0_eq

def box13176_6_gram4 : Tree 12 := .close 17 0x429792a6978595a4a974a2549742429792a642a6a296a985978595a487baa9b8a985
private theorem box13176_6_gram4_checked : box13176_6_gram4.checkToFrom row13176Orientation.signs (fun _ => false) box13176_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box13176_6_gram4_run (by decide +kernel)

private def box13176_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_6_gram3_right.bind (run row13176Orientation.signs 24 0x42a6a29664a5928595a465a4a974a9b3978364a1a25142512130a3b832b865a861a892a6b296a986928687a582a581a5))).map Grid.toRows)
private def box13176_6_gram5_run0 : Option (Grid 12) := box13176_6_gram5_run0Rows.map Grid.ofRows
private theorem box13176_6_gram5_run0_eq : (box13176_6_gram3_right.bind (run row13176Orientation.signs 24 0x42a6a29664a5928595a465a4a974a9b3978364a1a25142512130a3b832b865a861a892a6b296a986928687a582a581a5)) = box13176_6_gram5_run0 := by decide +kernel

private theorem box13176_6_gram5_run : box13176_6_gram3_right.bind (run row13176Orientation.signs 24 0x42a6a29664a5928595a465a4a974a9b3978364a1a25142512130a3b832b865a861a892a6b296a986928687a582a581a5) = box13176_6_gram5_run0 :=
  box13176_6_gram5_run0_eq

def box13176_6_gram5 : Tree 12 := .close 24 0x42a6a29664a5928595a465a4a974a9b3978364a1a25142512130a3b832b865a861a892a6b296a986928687a582a581a5
private theorem box13176_6_gram5_checked : box13176_6_gram5.checkToFrom row13176Orientation.signs (fun _ => false) box13176_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box13176_6_gram5_run (by decide +kernel)

def box13176_6_gram3 : Tree 12 := .split 0 0x0 8 10 (49145127817913) box13176_6_gram4 box13176_6_gram5
private theorem box13176_6_gram3_checked : box13176_6_gram3.checkToFrom row13176Orientation.signs (fun _ => false) box13176_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box13176_6_gram3_run box13176_6_gram3_left_eq box13176_6_gram3_right_eq box13176_6_gram4_checked box13176_6_gram5_checked

private def box13176_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_6_gram2_right.bind (run row13176Orientation.signs 26 0x205442935042407142517041504132404310409892a642a6a276847543754071a251879021708730531050747093a96197419130))).map Grid.toRows)
private def box13176_6_gram6_run0 : Option (Grid 12) := box13176_6_gram6_run0Rows.map Grid.ofRows
private theorem box13176_6_gram6_run0_eq : (box13176_6_gram2_right.bind (run row13176Orientation.signs 26 0x205442935042407142517041504132404310409892a642a6a276847543754071a251879021708730531050747093a96197419130)) = box13176_6_gram6_run0 := by decide +kernel

private theorem box13176_6_gram6_run : box13176_6_gram2_right.bind (run row13176Orientation.signs 26 0x205442935042407142517041504132404310409892a642a6a276847543754071a251879021708730531050747093a96197419130) = box13176_6_gram6_run0 :=
  box13176_6_gram6_run0_eq

def box13176_6_gram6 : Tree 12 := .close 26 0x205442935042407142517041504132404310409892a642a6a276847543754071a251879021708730531050747093a96197419130
private theorem box13176_6_gram6_checked : box13176_6_gram6.checkToFrom row13176Orientation.signs (fun _ => false) box13176_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box13176_6_gram6_run (by decide +kernel)

def box13176_6_gram2 : Tree 12 := .split 3 0x97b676a164a1 0 9 (-55512116223485) box13176_6_gram3 box13176_6_gram6
private theorem box13176_6_gram2_checked : box13176_6_gram2.checkToFrom row13176Orientation.signs (fun _ => false) box13176_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box13176_6_gram2_run box13176_6_gram2_left_eq box13176_6_gram2_right_eq box13176_6_gram3_checked box13176_6_gram6_checked

def box13176_6_gram0 : Tree 12 := .split 52 0x90b860b892a642a69286a276b2a582a5b074a2514251405121305074a8b3a372a251405132702130612061ba60b85074a15495b4b1745174b05470548193908340313270213051ba86b964b963b943b993b853b854b754a7b1a7a9b6a8b597b491b4b174b0836372 1 6 (25047408427697) box13176_6_gram1 box13176_6_gram2
private theorem box13176_6_gram0_checked : box13176_6_gram0.checkToFrom row13176Orientation.signs (fun _ => false) box13176_6_start = true :=
  Tree.checkToFrom_split_eq box13176_6_gram0_run box13176_6_gram0_left_eq box13176_6_gram0_right_eq box13176_6_gram1_checked box13176_6_gram2_checked

def box13176_6 : CoherenceTree 12 := .box box13176_6_gram0

theorem box13176_6_checked : box13176_6.withAngles row13176Pattern row13176Orientation.signs row13176Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13176Pattern) (s := row13176Orientation.signs) (cuts := row13176Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box13176_6_gram0)
    box13176_6_start_eq box13176_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
