module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17094Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17094Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17094 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17094_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17094Pattern row17094Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box17094_3_start : Option (Grid 12) := box17094_3_startRows.map Grid.ofRows
private theorem box17094_3_start_eq : (some (angleStart row17094Pattern row17094Cuts (206373934487043, 206743370393976))) = box17094_3_start := by decide +kernel

private def box17094_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_3_start.bind (run row17094Orientation.signs 14 0x408121303210803221303210b8a2b142402121303210a6b7b2762184))).map Grid.toRows)
private def box17094_3_gram0_run0 : Option (Grid 12) := box17094_3_gram0_run0Rows.map Grid.ofRows
private theorem box17094_3_gram0_run0_eq : (box17094_3_start.bind (run row17094Orientation.signs 14 0x408121303210803221303210b8a2b142402121303210a6b7b2762184)) = box17094_3_gram0_run0 := by decide +kernel

private theorem box17094_3_gram0_run : box17094_3_start.bind (run row17094Orientation.signs 14 0x408121303210803221303210b8a2b142402121303210a6b7b2762184) = box17094_3_gram0_run0 :=
  box17094_3_gram0_run0_eq

private def box17094_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17094Orientation.signs box17094_3_gram0_run0 0 0 4 7 (-128729686645062) false).map Grid.toRows)
private def box17094_3_gram0_left : Option (Grid 12) := box17094_3_gram0_leftRows.map Grid.ofRows
private theorem box17094_3_gram0_left_eq : splitChild? row17094Orientation.signs box17094_3_gram0_run0 0 0 4 7 (-128729686645062) false = box17094_3_gram0_left := by decide +kernel

private def box17094_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17094Orientation.signs box17094_3_gram0_run0 0 0 4 7 (-128729686645062) true).map Grid.toRows)
private def box17094_3_gram0_right : Option (Grid 12) := box17094_3_gram0_rightRows.map Grid.ofRows
private theorem box17094_3_gram0_right_eq : splitChild? row17094Orientation.signs box17094_3_gram0_run0 0 0 4 7 (-128729686645062) true = box17094_3_gram0_right := by decide +kernel

private def box17094_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_3_gram0_left.bind (run row17094Orientation.signs 4 0xb841b1a8b8419460))).map Grid.toRows)
private def box17094_3_gram1_run0 : Option (Grid 12) := box17094_3_gram1_run0Rows.map Grid.ofRows
private theorem box17094_3_gram1_run0_eq : (box17094_3_gram0_left.bind (run row17094Orientation.signs 4 0xb841b1a8b8419460)) = box17094_3_gram1_run0 := by decide +kernel

private theorem box17094_3_gram1_run : box17094_3_gram0_left.bind (run row17094Orientation.signs 4 0xb841b1a8b8419460) = box17094_3_gram1_run0 :=
  box17094_3_gram1_run0_eq

private def box17094_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17094Orientation.signs box17094_3_gram1_run0 0 0 4 7 (-167736528519519) false).map Grid.toRows)
private def box17094_3_gram1_left : Option (Grid 12) := box17094_3_gram1_leftRows.map Grid.ofRows
private theorem box17094_3_gram1_left_eq : splitChild? row17094Orientation.signs box17094_3_gram1_run0 0 0 4 7 (-167736528519519) false = box17094_3_gram1_left := by decide +kernel

private def box17094_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17094Orientation.signs box17094_3_gram1_run0 0 0 4 7 (-167736528519519) true).map Grid.toRows)
private def box17094_3_gram1_right : Option (Grid 12) := box17094_3_gram1_rightRows.map Grid.ofRows
private theorem box17094_3_gram1_right_eq : splitChild? row17094Orientation.signs box17094_3_gram1_run0 0 0 4 7 (-167736528519519) true = box17094_3_gram1_right := by decide +kernel

private def box17094_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_3_gram1_left.bind (run row17094Orientation.signs 10 0x71a8879598b787a1716487a2a27671a461a4a674))).map Grid.toRows)
private def box17094_3_gram2_run0 : Option (Grid 12) := box17094_3_gram2_run0Rows.map Grid.ofRows
private theorem box17094_3_gram2_run0_eq : (box17094_3_gram1_left.bind (run row17094Orientation.signs 10 0x71a8879598b787a1716487a2a27671a461a4a674)) = box17094_3_gram2_run0 := by decide +kernel

private theorem box17094_3_gram2_run : box17094_3_gram1_left.bind (run row17094Orientation.signs 10 0x71a8879598b787a1716487a2a27671a461a4a674) = box17094_3_gram2_run0 :=
  box17094_3_gram2_run0_eq

private def box17094_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17094Orientation.signs box17094_3_gram2_run0 0 0 4 7 (-187239949456748) false).map Grid.toRows)
private def box17094_3_gram2_left : Option (Grid 12) := box17094_3_gram2_leftRows.map Grid.ofRows
private theorem box17094_3_gram2_left_eq : splitChild? row17094Orientation.signs box17094_3_gram2_run0 0 0 4 7 (-187239949456748) false = box17094_3_gram2_left := by decide +kernel

private def box17094_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17094Orientation.signs box17094_3_gram2_run0 0 0 4 7 (-187239949456748) true).map Grid.toRows)
private def box17094_3_gram2_right : Option (Grid 12) := box17094_3_gram2_rightRows.map Grid.ofRows
private theorem box17094_3_gram2_right_eq : splitChild? row17094Orientation.signs box17094_3_gram2_run0 0 0 4 7 (-187239949456748) true = box17094_3_gram2_right := by decide +kernel

private def box17094_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_3_gram2_left.bind (run row17094Orientation.signs 12 0x80424081803184bab8a781a7b89797b6b7a4b6a471a4a674))).map Grid.toRows)
private def box17094_3_gram3_run0 : Option (Grid 12) := box17094_3_gram3_run0Rows.map Grid.ofRows
private theorem box17094_3_gram3_run0_eq : (box17094_3_gram2_left.bind (run row17094Orientation.signs 12 0x80424081803184bab8a781a7b89797b6b7a4b6a471a4a674)) = box17094_3_gram3_run0 := by decide +kernel

private theorem box17094_3_gram3_run : box17094_3_gram2_left.bind (run row17094Orientation.signs 12 0x80424081803184bab8a781a7b89797b6b7a4b6a471a4a674) = box17094_3_gram3_run0 :=
  box17094_3_gram3_run0_eq

def box17094_3_gram3 : Tree 12 := .close 12 0x80424081803184bab8a781a7b89797b6b7a4b6a471a4a674
private theorem box17094_3_gram3_checked : box17094_3_gram3.checkToFrom row17094Orientation.signs (fun _ => false) box17094_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box17094_3_gram3_run (by decide +kernel)

private def box17094_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_3_gram2_right.bind (run row17094Orientation.signs 20 0x843243212130321084ba21a882b542b5b875b2a4a2747562654265b7b89797b64276b7a4b6a4a674))).map Grid.toRows)
private def box17094_3_gram4_run0 : Option (Grid 12) := box17094_3_gram4_run0Rows.map Grid.ofRows
private theorem box17094_3_gram4_run0_eq : (box17094_3_gram2_right.bind (run row17094Orientation.signs 20 0x843243212130321084ba21a882b542b5b875b2a4a2747562654265b7b89797b64276b7a4b6a4a674)) = box17094_3_gram4_run0 := by decide +kernel

private theorem box17094_3_gram4_run : box17094_3_gram2_right.bind (run row17094Orientation.signs 20 0x843243212130321084ba21a882b542b5b875b2a4a2747562654265b7b89797b64276b7a4b6a4a674) = box17094_3_gram4_run0 :=
  box17094_3_gram4_run0_eq

def box17094_3_gram4 : Tree 12 := .close 20 0x843243212130321084ba21a882b542b5b875b2a4a2747562654265b7b89797b64276b7a4b6a4a674
private theorem box17094_3_gram4_checked : box17094_3_gram4.checkToFrom row17094Orientation.signs (fun _ => false) box17094_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box17094_3_gram4_run (by decide +kernel)

def box17094_3_gram2 : Tree 12 := .split 10 0x71a8879598b787a1716487a2a27671a461a4a674 4 7 (-187239949456748) box17094_3_gram3 box17094_3_gram4
private theorem box17094_3_gram2_checked : box17094_3_gram2.checkToFrom row17094Orientation.signs (fun _ => false) box17094_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box17094_3_gram2_run box17094_3_gram2_left_eq box17094_3_gram2_right_eq box17094_3_gram3_checked box17094_3_gram4_checked

private def box17094_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_3_gram1_right.bind (run row17094Orientation.signs 32 0x321032a821a8a28782b58795b8a4987475628742a3428432813287a1432121307120321065b794b797b670b6b276a276b6a4b2a4218487a2a672a6426542a2764276b97571b4b7a4a6747164))).map Grid.toRows)
private def box17094_3_gram5_run0 : Option (Grid 12) := box17094_3_gram5_run0Rows.map Grid.ofRows
private theorem box17094_3_gram5_run0_eq : (box17094_3_gram1_right.bind (run row17094Orientation.signs 32 0x321032a821a8a28782b58795b8a4987475628742a3428432813287a1432121307120321065b794b797b670b6b276a276b6a4b2a4218487a2a672a6426542a2764276b97571b4b7a4a6747164)) = box17094_3_gram5_run0 := by decide +kernel

private def box17094_3_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_3_gram5_run0.bind (run row17094Orientation.signs 6 0x321032a821a8a28782b58795))).map Grid.toRows)
private def box17094_3_gram5_run32 : Option (Grid 12) := box17094_3_gram5_run32Rows.map Grid.ofRows
private theorem box17094_3_gram5_run32_eq : (box17094_3_gram5_run0.bind (run row17094Orientation.signs 6 0x321032a821a8a28782b58795)) = box17094_3_gram5_run32 := by decide +kernel

private theorem box17094_3_gram5_run : box17094_3_gram1_right.bind (run row17094Orientation.signs 38 0x321032a821a8a28782b58795b8a4987475628742a3428432813287a1432121307120321065b794b797b670b6b276a276b6a4b2a4218487a2a672a6426542a2764276b97571b4b7a4a6747164) = box17094_3_gram5_run32 :=
  run_from_eq row17094Orientation.signs 32 6 0x321032a821a8a28782b58795b8a4987475628742a3428432813287a1432121307120321065b794b797b670b6b276a276b6a4b2a4218487a2a672a6426542a2764276b97571b4b7a4a6747164 box17094_3_gram5_run0_eq (box17094_3_gram5_run32_eq)

def box17094_3_gram5 : Tree 12 := .close 38 0x321032a821a8a28782b58795b8a4987475628742a3428432813287a1432121307120321065b794b797b670b6b276a276b6a4b2a4218487a2a672a6426542a2764276b97571b4b7a4a6747164
private theorem box17094_3_gram5_checked : box17094_3_gram5.checkToFrom row17094Orientation.signs (fun _ => false) box17094_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box17094_3_gram5_run (by decide +kernel)

def box17094_3_gram1 : Tree 12 := .split 4 0xb841b1a8b8419460 4 7 (-167736528519519) box17094_3_gram2 box17094_3_gram5
private theorem box17094_3_gram1_checked : box17094_3_gram1.checkToFrom row17094Orientation.signs (fun _ => false) box17094_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box17094_3_gram1_run box17094_3_gram1_left_eq box17094_3_gram1_right_eq box17094_3_gram2_checked box17094_3_gram5_checked

private def box17094_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_3_gram0_right.bind (run row17094Orientation.signs 2 0x62a7a674))).map Grid.toRows)
private def box17094_3_gram6_run0 : Option (Grid 12) := box17094_3_gram6_run0Rows.map Grid.ofRows
private theorem box17094_3_gram6_run0_eq : (box17094_3_gram0_right.bind (run row17094Orientation.signs 2 0x62a7a674)) = box17094_3_gram6_run0 := by decide +kernel

private theorem box17094_3_gram6_run : box17094_3_gram0_right.bind (run row17094Orientation.signs 2 0x62a7a674) = box17094_3_gram6_run0 :=
  box17094_3_gram6_run0_eq

def box17094_3_gram6 : Tree 12 := .close 2 0x62a7a674
private theorem box17094_3_gram6_checked : box17094_3_gram6.checkToFrom row17094Orientation.signs (fun _ => false) box17094_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box17094_3_gram6_run (by decide +kernel)

def box17094_3_gram0 : Tree 12 := .split 14 0x408121303210803221303210b8a2b142402121303210a6b7b2762184 4 7 (-128729686645062) box17094_3_gram1 box17094_3_gram6
private theorem box17094_3_gram0_checked : box17094_3_gram0.checkToFrom row17094Orientation.signs (fun _ => false) box17094_3_start = true :=
  Tree.checkToFrom_split_eq box17094_3_gram0_run box17094_3_gram0_left_eq box17094_3_gram0_right_eq box17094_3_gram1_checked box17094_3_gram6_checked

def box17094_3 : CoherenceTree 12 := .box box17094_3_gram0

theorem box17094_3_checked : box17094_3.withAngles row17094Pattern row17094Orientation.signs row17094Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17094Pattern) (s := row17094Orientation.signs) (cuts := row17094Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box17094_3_gram0)
    box17094_3_start_eq box17094_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
