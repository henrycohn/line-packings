module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13176Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13176Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13176 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13176_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13176Pattern row13176Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box13176_10_start : Option (Grid 12) := box13176_10_startRows.map Grid.ofRows
private theorem box13176_10_start_eq : (some (angleStart row13176Pattern row13176Cuts (208590549928640, 208959985835573))) = box13176_10_start := by decide +kernel

private def box13176_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_10_start.bind (run row13176Orientation.signs 25 0x42512130612061baa154b0547054405132702130b17451745074b15464b954b754a751a7a8b5847597b451a4a17487b36372))).map Grid.toRows)
private def box13176_10_gram0_run0 : Option (Grid 12) := box13176_10_gram0_run0Rows.map Grid.ofRows
private theorem box13176_10_gram0_run0_eq : (box13176_10_start.bind (run row13176Orientation.signs 25 0x42512130612061baa154b0547054405132702130b17451745074b15464b954b754a751a7a8b5847597b451a4a17487b36372)) = box13176_10_gram0_run0 := by decide +kernel

private theorem box13176_10_gram0_run : box13176_10_start.bind (run row13176Orientation.signs 25 0x42512130612061baa154b0547054405132702130b17451745074b15464b954b754a751a7a8b5847597b451a4a17487b36372) = box13176_10_gram0_run0 :=
  box13176_10_gram0_run0_eq

private def box13176_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_10_gram0_run0 0 0 3 9 (148693211673701) false).map Grid.toRows)
private def box13176_10_gram0_left : Option (Grid 12) := box13176_10_gram0_leftRows.map Grid.ofRows
private theorem box13176_10_gram0_left_eq : splitChild? row13176Orientation.signs box13176_10_gram0_run0 0 0 3 9 (148693211673701) false = box13176_10_gram0_left := by decide +kernel

private def box13176_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_10_gram0_run0 0 0 3 9 (148693211673701) true).map Grid.toRows)
private def box13176_10_gram0_right : Option (Grid 12) := box13176_10_gram0_rightRows.map Grid.ofRows
private theorem box13176_10_gram0_right_eq : splitChild? row13176Orientation.signs box13176_10_gram0_run0 0 0 3 9 (148693211673701) true = box13176_10_gram0_right := by decide +kernel

private def box13176_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_10_gram0_left.bind (run row13176Orientation.signs 5 0x86b986b3908363b993b8))).map Grid.toRows)
private def box13176_10_gram1_run0 : Option (Grid 12) := box13176_10_gram1_run0Rows.map Grid.ofRows
private theorem box13176_10_gram1_run0_eq : (box13176_10_gram0_left.bind (run row13176Orientation.signs 5 0x86b986b3908363b993b8)) = box13176_10_gram1_run0 := by decide +kernel

private theorem box13176_10_gram1_run : box13176_10_gram0_left.bind (run row13176Orientation.signs 5 0x86b986b3908363b993b8) = box13176_10_gram1_run0 :=
  box13176_10_gram1_run0_eq

private def box13176_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_10_gram1_run0 0 0 1 6 (22485331187639) false).map Grid.toRows)
private def box13176_10_gram1_left : Option (Grid 12) := box13176_10_gram1_leftRows.map Grid.ofRows
private theorem box13176_10_gram1_left_eq : splitChild? row13176Orientation.signs box13176_10_gram1_run0 0 0 1 6 (22485331187639) false = box13176_10_gram1_left := by decide +kernel

private def box13176_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_10_gram1_run0 0 0 1 6 (22485331187639) true).map Grid.toRows)
private def box13176_10_gram1_right : Option (Grid 12) := box13176_10_gram1_rightRows.map Grid.ofRows
private theorem box13176_10_gram1_right_eq : splitChild? row13176Orientation.signs box13176_10_gram1_run0 0 0 1 6 (22485331187639) true = box13176_10_gram1_right := by decide +kernel

private def box13176_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_10_gram1_left.bind (run row13176Orientation.signs 22 0x65212130321061a821a8a28681a582655174718386a165a1a86161a881a681a5a875617464a787b676a17651))).map Grid.toRows)
private def box13176_10_gram2_run0 : Option (Grid 12) := box13176_10_gram2_run0Rows.map Grid.ofRows
private theorem box13176_10_gram2_run0_eq : (box13176_10_gram1_left.bind (run row13176Orientation.signs 22 0x65212130321061a821a8a28681a582655174718386a165a1a86161a881a681a5a875617464a787b676a17651)) = box13176_10_gram2_run0 := by decide +kernel

private theorem box13176_10_gram2_run : box13176_10_gram1_left.bind (run row13176Orientation.signs 22 0x65212130321061a821a8a28681a582655174718386a165a1a86161a881a681a5a875617464a787b676a17651) = box13176_10_gram2_run0 :=
  box13176_10_gram2_run0_eq

def box13176_10_gram2 : Tree 12 := .close 22 0x65212130321061a821a8a28681a582655174718386a165a1a86161a881a681a5a875617464a787b676a17651
private theorem box13176_10_gram2_checked : box13176_10_gram2.checkToFrom row13176Orientation.signs (fun _ => false) box13176_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box13176_10_gram2_run (by decide +kernel)

private def box13176_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_10_gram1_right.bind (run row13176Orientation.signs 4 0x97b6a27676a164a1))).map Grid.toRows)
private def box13176_10_gram3_run0 : Option (Grid 12) := box13176_10_gram3_run0Rows.map Grid.ofRows
private theorem box13176_10_gram3_run0_eq : (box13176_10_gram1_right.bind (run row13176Orientation.signs 4 0x97b6a27676a164a1)) = box13176_10_gram3_run0 := by decide +kernel

private theorem box13176_10_gram3_run : box13176_10_gram1_right.bind (run row13176Orientation.signs 4 0x97b6a27676a164a1) = box13176_10_gram3_run0 :=
  box13176_10_gram3_run0_eq

private def box13176_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_10_gram3_run0 0 0 0 9 (-52569591409532) false).map Grid.toRows)
private def box13176_10_gram3_left : Option (Grid 12) := box13176_10_gram3_leftRows.map Grid.ofRows
private theorem box13176_10_gram3_left_eq : splitChild? row13176Orientation.signs box13176_10_gram3_run0 0 0 0 9 (-52569591409532) false = box13176_10_gram3_left := by decide +kernel

private def box13176_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_10_gram3_run0 0 0 0 9 (-52569591409532) true).map Grid.toRows)
private def box13176_10_gram3_right : Option (Grid 12) := box13176_10_gram3_rightRows.map Grid.ofRows
private theorem box13176_10_gram3_right_eq : splitChild? row13176Orientation.signs box13176_10_gram3_run0 0 0 0 9 (-52569591409532) true = box13176_10_gram3_right := by decide +kernel

private def box13176_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_10_gram3_left.bind (run row13176Orientation.signs 2 0x60b8b093))).map Grid.toRows)
private def box13176_10_gram4_run0 : Option (Grid 12) := box13176_10_gram4_run0Rows.map Grid.ofRows
private theorem box13176_10_gram4_run0_eq : (box13176_10_gram3_left.bind (run row13176Orientation.signs 2 0x60b8b093)) = box13176_10_gram4_run0 := by decide +kernel

private theorem box13176_10_gram4_run : box13176_10_gram3_left.bind (run row13176Orientation.signs 2 0x60b8b093) = box13176_10_gram4_run0 :=
  box13176_10_gram4_run0_eq

private def box13176_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_10_gram4_run0 0 0 2 4 (-39762263479191) false).map Grid.toRows)
private def box13176_10_gram4_left : Option (Grid 12) := box13176_10_gram4_leftRows.map Grid.ofRows
private theorem box13176_10_gram4_left_eq : splitChild? row13176Orientation.signs box13176_10_gram4_run0 0 0 2 4 (-39762263479191) false = box13176_10_gram4_left := by decide +kernel

private def box13176_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_10_gram4_run0 0 0 2 4 (-39762263479191) true).map Grid.toRows)
private def box13176_10_gram4_right : Option (Grid 12) := box13176_10_gram4_rightRows.map Grid.ofRows
private theorem box13176_10_gram4_right_eq : splitChild? row13176Orientation.signs box13176_10_gram4_run0 0 0 2 4 (-39762263479191) true = box13176_10_gram4_right := by decide +kernel

private def box13176_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_10_gram4_left.bind (run row13176Orientation.signs 8 0x72a6a25442a6a276a25476a2a2512140))).map Grid.toRows)
private def box13176_10_gram5_run0 : Option (Grid 12) := box13176_10_gram5_run0Rows.map Grid.ofRows
private theorem box13176_10_gram5_run0_eq : (box13176_10_gram4_left.bind (run row13176Orientation.signs 8 0x72a6a25442a6a276a25476a2a2512140)) = box13176_10_gram5_run0 := by decide +kernel

private theorem box13176_10_gram5_run : box13176_10_gram4_left.bind (run row13176Orientation.signs 8 0x72a6a25442a6a276a25476a2a2512140) = box13176_10_gram5_run0 :=
  box13176_10_gram5_run0_eq

def box13176_10_gram5 : Tree 12 := .close 8 0x72a6a25442a6a276a25476a2a2512140
private theorem box13176_10_gram5_checked : box13176_10_gram5.checkToFrom row13176Orientation.signs (fun _ => false) box13176_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box13176_10_gram5_run (by decide +kernel)

private def box13176_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_10_gram4_right.bind (run row13176Orientation.signs 6 0x615265a12130612032102154))).map Grid.toRows)
private def box13176_10_gram6_run0 : Option (Grid 12) := box13176_10_gram6_run0Rows.map Grid.ofRows
private theorem box13176_10_gram6_run0_eq : (box13176_10_gram4_right.bind (run row13176Orientation.signs 6 0x615265a12130612032102154)) = box13176_10_gram6_run0 := by decide +kernel

private theorem box13176_10_gram6_run : box13176_10_gram4_right.bind (run row13176Orientation.signs 6 0x615265a12130612032102154) = box13176_10_gram6_run0 :=
  box13176_10_gram6_run0_eq

def box13176_10_gram6 : Tree 12 := .close 6 0x615265a12130612032102154
private theorem box13176_10_gram6_checked : box13176_10_gram6.checkToFrom row13176Orientation.signs (fun _ => false) box13176_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box13176_10_gram6_run (by decide +kernel)

def box13176_10_gram4 : Tree 12 := .split 2 0x60b8b093 2 4 (-39762263479191) box13176_10_gram5 box13176_10_gram6
private theorem box13176_10_gram4_checked : box13176_10_gram4.checkToFrom row13176Orientation.signs (fun _ => false) box13176_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box13176_10_gram4_run box13176_10_gram4_left_eq box13176_10_gram4_right_eq box13176_10_gram5_checked box13176_10_gram6_checked

private def box13176_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_10_gram3_right.bind (run row13176Orientation.signs 32 0x5420429792a642a6a296a9859785928595a4a9744071a2519741504191302130a98595a490845174a8547183a9b893b8409882a581a5b875a8758475875484758740849090b8b074407132707093a9619130))).map Grid.toRows)
private def box13176_10_gram7_run0 : Option (Grid 12) := box13176_10_gram7_run0Rows.map Grid.ofRows
private theorem box13176_10_gram7_run0_eq : (box13176_10_gram3_right.bind (run row13176Orientation.signs 32 0x5420429792a642a6a296a9859785928595a4a9744071a2519741504191302130a98595a490845174a8547183a9b893b8409882a581a5b875a8758475875484758740849090b8b074407132707093a9619130)) = box13176_10_gram7_run0 := by decide +kernel

private def box13176_10_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_10_gram7_run0.bind (run row13176Orientation.signs 9 0x5420429792a642a6a296a9859785928595a4))).map Grid.toRows)
private def box13176_10_gram7_run32 : Option (Grid 12) := box13176_10_gram7_run32Rows.map Grid.ofRows
private theorem box13176_10_gram7_run32_eq : (box13176_10_gram7_run0.bind (run row13176Orientation.signs 9 0x5420429792a642a6a296a9859785928595a4)) = box13176_10_gram7_run32 := by decide +kernel

private theorem box13176_10_gram7_run : box13176_10_gram3_right.bind (run row13176Orientation.signs 41 0x5420429792a642a6a296a9859785928595a4a9744071a2519741504191302130a98595a490845174a8547183a9b893b8409882a581a5b875a8758475875484758740849090b8b074407132707093a9619130) = box13176_10_gram7_run32 :=
  run_from_eq row13176Orientation.signs 32 9 0x5420429792a642a6a296a9859785928595a4a9744071a2519741504191302130a98595a490845174a8547183a9b893b8409882a581a5b875a8758475875484758740849090b8b074407132707093a9619130 box13176_10_gram7_run0_eq (box13176_10_gram7_run32_eq)

def box13176_10_gram7 : Tree 12 := .close 41 0x5420429792a642a6a296a9859785928595a4a9744071a2519741504191302130a98595a490845174a8547183a9b893b8409882a581a5b875a8758475875484758740849090b8b074407132707093a9619130
private theorem box13176_10_gram7_checked : box13176_10_gram7.checkToFrom row13176Orientation.signs (fun _ => false) box13176_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box13176_10_gram7_run (by decide +kernel)

def box13176_10_gram3 : Tree 12 := .split 4 0x97b6a27676a164a1 0 9 (-52569591409532) box13176_10_gram4 box13176_10_gram7
private theorem box13176_10_gram3_checked : box13176_10_gram3.checkToFrom row13176Orientation.signs (fun _ => false) box13176_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box13176_10_gram3_run box13176_10_gram3_left_eq box13176_10_gram3_right_eq box13176_10_gram4_checked box13176_10_gram7_checked

def box13176_10_gram1 : Tree 12 := .split 5 0x86b986b3908363b993b8 1 6 (22485331187639) box13176_10_gram2 box13176_10_gram3
private theorem box13176_10_gram1_checked : box13176_10_gram1.checkToFrom row13176Orientation.signs (fun _ => false) box13176_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box13176_10_gram1_run box13176_10_gram1_left_eq box13176_10_gram1_right_eq box13176_10_gram2_checked box13176_10_gram3_checked

private def box13176_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_10_gram0_right.bind (run row13176Orientation.signs 1 0xb398))).map Grid.toRows)
private def box13176_10_gram8_run0 : Option (Grid 12) := box13176_10_gram8_run0Rows.map Grid.ofRows
private theorem box13176_10_gram8_run0_eq : (box13176_10_gram0_right.bind (run row13176Orientation.signs 1 0xb398)) = box13176_10_gram8_run0 := by decide +kernel

private theorem box13176_10_gram8_run : box13176_10_gram0_right.bind (run row13176Orientation.signs 1 0xb398) = box13176_10_gram8_run0 :=
  box13176_10_gram8_run0_eq

def box13176_10_gram8 : Tree 12 := .close 1 0xb398
private theorem box13176_10_gram8_checked : box13176_10_gram8.checkToFrom row13176Orientation.signs (fun _ => false) box13176_10_gram0_right = true :=
  Tree.checkToFrom_close_eq box13176_10_gram8_run (by decide +kernel)

def box13176_10_gram0 : Tree 12 := .split 25 0x42512130612061baa154b0547054405132702130b17451745074b15464b954b754a751a7a8b5847597b451a4a17487b36372 3 9 (148693211673701) box13176_10_gram1 box13176_10_gram8
private theorem box13176_10_gram0_checked : box13176_10_gram0.checkToFrom row13176Orientation.signs (fun _ => false) box13176_10_start = true :=
  Tree.checkToFrom_split_eq box13176_10_gram0_run box13176_10_gram0_left_eq box13176_10_gram0_right_eq box13176_10_gram1_checked box13176_10_gram8_checked

def box13176_10 : CoherenceTree 12 := .box box13176_10_gram0

theorem box13176_10_checked : box13176_10.withAngles row13176Pattern row13176Orientation.signs row13176Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13176Pattern) (s := row13176Orientation.signs) (cuts := row13176Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box13176_10_gram0)
    box13176_10_start_eq box13176_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
