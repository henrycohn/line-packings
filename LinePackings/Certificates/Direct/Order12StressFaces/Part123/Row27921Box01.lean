module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27921Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27921Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27921 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27921_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27921Pattern row27921Cuts (204526754952379, 205265626766245)))).map Grid.toRows)
private def box27921_1_start : Option (Grid 12) := box27921_1_startRows.map Grid.ofRows
private theorem box27921_1_start_eq : (some (angleStart row27921Pattern row27921Cuts (204526754952379, 205265626766245))) = box27921_1_start := by decide +kernel

private def box27921_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_1_start.bind (run row27921Orientation.signs 12 0x50217186806463b864a861a8a184618485b38593b0936152))).map Grid.toRows)
private def box27921_1_gram0_run0 : Option (Grid 12) := box27921_1_gram0_run0Rows.map Grid.ofRows
private theorem box27921_1_gram0_run0_eq : (box27921_1_start.bind (run row27921Orientation.signs 12 0x50217186806463b864a861a8a184618485b38593b0936152)) = box27921_1_gram0_run0 := by decide +kernel

private theorem box27921_1_gram0_run : box27921_1_start.bind (run row27921Orientation.signs 12 0x50217186806463b864a861a8a184618485b38593b0936152) = box27921_1_gram0_run0 :=
  box27921_1_gram0_run0_eq

private def box27921_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_1_gram0_run0 0 0 1 11 (99095445914911) false).map Grid.toRows)
private def box27921_1_gram0_left : Option (Grid 12) := box27921_1_gram0_leftRows.map Grid.ofRows
private theorem box27921_1_gram0_left_eq : splitChild? row27921Orientation.signs box27921_1_gram0_run0 0 0 1 11 (99095445914911) false = box27921_1_gram0_left := by decide +kernel

private def box27921_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_1_gram0_run0 0 0 1 11 (99095445914911) true).map Grid.toRows)
private def box27921_1_gram0_right : Option (Grid 12) := box27921_1_gram0_rightRows.map Grid.ofRows
private theorem box27921_1_gram0_right_eq : splitChild? row27921Orientation.signs box27921_1_gram0_run0 0 0 1 11 (99095445914911) true = box27921_1_gram0_right := by decide +kernel

private def box27921_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_1_gram0_left.bind (run row27921Orientation.signs 8 0x50212150548665b36310608480b3b031))).map Grid.toRows)
private def box27921_1_gram1_run0 : Option (Grid 12) := box27921_1_gram1_run0Rows.map Grid.ofRows
private theorem box27921_1_gram1_run0_eq : (box27921_1_gram0_left.bind (run row27921Orientation.signs 8 0x50212150548665b36310608480b3b031)) = box27921_1_gram1_run0 := by decide +kernel

private theorem box27921_1_gram1_run : box27921_1_gram0_left.bind (run row27921Orientation.signs 8 0x50212150548665b36310608480b3b031) = box27921_1_gram1_run0 :=
  box27921_1_gram1_run0_eq

private def box27921_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_1_gram1_run0 0 0 1 11 (60061271818527) false).map Grid.toRows)
private def box27921_1_gram1_left : Option (Grid 12) := box27921_1_gram1_leftRows.map Grid.ofRows
private theorem box27921_1_gram1_left_eq : splitChild? row27921Orientation.signs box27921_1_gram1_run0 0 0 1 11 (60061271818527) false = box27921_1_gram1_left := by decide +kernel

private def box27921_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_1_gram1_run0 0 0 1 11 (60061271818527) true).map Grid.toRows)
private def box27921_1_gram1_right : Option (Grid 12) := box27921_1_gram1_rightRows.map Grid.ofRows
private theorem box27921_1_gram1_right_eq : splitChild? row27921Orientation.signs box27921_1_gram1_run0 0 0 1 11 (60061271818527) true = box27921_1_gram1_right := by decide +kernel

private def box27921_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_1_gram1_left.bind (run row27921Orientation.signs 3 0x10b3b051b031))).map Grid.toRows)
private def box27921_1_gram2_run0 : Option (Grid 12) := box27921_1_gram2_run0Rows.map Grid.ofRows
private theorem box27921_1_gram2_run0_eq : (box27921_1_gram1_left.bind (run row27921Orientation.signs 3 0x10b3b051b031)) = box27921_1_gram2_run0 := by decide +kernel

private theorem box27921_1_gram2_run : box27921_1_gram1_left.bind (run row27921Orientation.signs 3 0x10b3b051b031) = box27921_1_gram2_run0 :=
  box27921_1_gram2_run0_eq

def box27921_1_gram2 : Tree 12 := .close 3 0x10b3b051b031
private theorem box27921_1_gram2_checked : box27921_1_gram2.checkToFrom row27921Orientation.signs (fun _ => false) box27921_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box27921_1_gram2_run (by decide +kernel)

private def box27921_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_1_gram1_right.bind (run row27921Orientation.signs 10 0x80318140841040b6608481b380b3b481b451b031))).map Grid.toRows)
private def box27921_1_gram3_run0 : Option (Grid 12) := box27921_1_gram3_run0Rows.map Grid.ofRows
private theorem box27921_1_gram3_run0_eq : (box27921_1_gram1_right.bind (run row27921Orientation.signs 10 0x80318140841040b6608481b380b3b481b451b031)) = box27921_1_gram3_run0 := by decide +kernel

private theorem box27921_1_gram3_run : box27921_1_gram1_right.bind (run row27921Orientation.signs 10 0x80318140841040b6608481b380b3b481b451b031) = box27921_1_gram3_run0 :=
  box27921_1_gram3_run0_eq

def box27921_1_gram3 : Tree 12 := .close 10 0x80318140841040b6608481b380b3b481b451b031
private theorem box27921_1_gram3_checked : box27921_1_gram3.checkToFrom row27921Orientation.signs (fun _ => false) box27921_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box27921_1_gram3_run (by decide +kernel)

def box27921_1_gram1 : Tree 12 := .split 8 0x50212150548665b36310608480b3b031 1 11 (60061271818527) box27921_1_gram2 box27921_1_gram3
private theorem box27921_1_gram1_checked : box27921_1_gram1.checkToFrom row27921Orientation.signs (fun _ => false) box27921_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27921_1_gram1_run box27921_1_gram1_left_eq box27921_1_gram1_right_eq box27921_1_gram2_checked box27921_1_gram3_checked

private def box27921_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_1_gram0_right.bind (run row27921Orientation.signs 19 0x43b8b184b451b184b451b184b451b184b451b184b451b184b451b05350915471719591b3b481))).map Grid.toRows)
private def box27921_1_gram4_run0 : Option (Grid 12) := box27921_1_gram4_run0Rows.map Grid.ofRows
private theorem box27921_1_gram4_run0_eq : (box27921_1_gram0_right.bind (run row27921Orientation.signs 19 0x43b8b184b451b184b451b184b451b184b451b184b451b184b451b05350915471719591b3b481)) = box27921_1_gram4_run0 := by decide +kernel

private theorem box27921_1_gram4_run : box27921_1_gram0_right.bind (run row27921Orientation.signs 19 0x43b8b184b451b184b451b184b451b184b451b184b451b184b451b05350915471719591b3b481) = box27921_1_gram4_run0 :=
  box27921_1_gram4_run0_eq

private def box27921_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_1_gram4_run0 0 0 1 11 (136373378122672) false).map Grid.toRows)
private def box27921_1_gram4_left : Option (Grid 12) := box27921_1_gram4_leftRows.map Grid.ofRows
private theorem box27921_1_gram4_left_eq : splitChild? row27921Orientation.signs box27921_1_gram4_run0 0 0 1 11 (136373378122672) false = box27921_1_gram4_left := by decide +kernel

private def box27921_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_1_gram4_run0 0 0 1 11 (136373378122672) true).map Grid.toRows)
private def box27921_1_gram4_right : Option (Grid 12) := box27921_1_gram4_rightRows.map Grid.ofRows
private theorem box27921_1_gram4_right_eq : splitChild? row27921Orientation.signs box27921_1_gram4_run0 0 0 1 11 (136373378122672) true = box27921_1_gram4_right := by decide +kernel

private def box27921_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_1_gram4_left.bind (run row27921Orientation.signs 23 0xb65363526532534143b03250326563b4b06465b350b35341403143b06340631060b4b06443b860b443b1b451b031))).map Grid.toRows)
private def box27921_1_gram5_run0 : Option (Grid 12) := box27921_1_gram5_run0Rows.map Grid.ofRows
private theorem box27921_1_gram5_run0_eq : (box27921_1_gram4_left.bind (run row27921Orientation.signs 23 0xb65363526532534143b03250326563b4b06465b350b35341403143b06340631060b4b06443b860b443b1b451b031)) = box27921_1_gram5_run0 := by decide +kernel

private theorem box27921_1_gram5_run : box27921_1_gram4_left.bind (run row27921Orientation.signs 23 0xb65363526532534143b03250326563b4b06465b350b35341403143b06340631060b4b06443b860b443b1b451b031) = box27921_1_gram5_run0 :=
  box27921_1_gram5_run0_eq

def box27921_1_gram5 : Tree 12 := .close 23 0xb65363526532534143b03250326563b4b06465b350b35341403143b06340631060b4b06443b860b443b1b451b031
private theorem box27921_1_gram5_checked : box27921_1_gram5.checkToFrom row27921Orientation.signs (fun _ => false) box27921_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box27921_1_gram5_run (by decide +kernel)

private def box27921_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_1_gram4_right.bind (run row27921Orientation.signs 7 0xb17571b4b78484b343b1b481b451))).map Grid.toRows)
private def box27921_1_gram6_run0 : Option (Grid 12) := box27921_1_gram6_run0Rows.map Grid.ofRows
private theorem box27921_1_gram6_run0_eq : (box27921_1_gram4_right.bind (run row27921Orientation.signs 7 0xb17571b4b78484b343b1b481b451)) = box27921_1_gram6_run0 := by decide +kernel

private theorem box27921_1_gram6_run : box27921_1_gram4_right.bind (run row27921Orientation.signs 7 0xb17571b4b78484b343b1b481b451) = box27921_1_gram6_run0 :=
  box27921_1_gram6_run0_eq

def box27921_1_gram6 : Tree 12 := .close 7 0xb17571b4b78484b343b1b481b451
private theorem box27921_1_gram6_checked : box27921_1_gram6.checkToFrom row27921Orientation.signs (fun _ => false) box27921_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box27921_1_gram6_run (by decide +kernel)

def box27921_1_gram4 : Tree 12 := .split 19 0x43b8b184b451b184b451b184b451b184b451b184b451b184b451b05350915471719591b3b481 1 11 (136373378122672) box27921_1_gram5 box27921_1_gram6
private theorem box27921_1_gram4_checked : box27921_1_gram4.checkToFrom row27921Orientation.signs (fun _ => false) box27921_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27921_1_gram4_run box27921_1_gram4_left_eq box27921_1_gram4_right_eq box27921_1_gram5_checked box27921_1_gram6_checked

def box27921_1_gram0 : Tree 12 := .split 12 0x50217186806463b864a861a8a184618485b38593b0936152 1 11 (99095445914911) box27921_1_gram1 box27921_1_gram4
private theorem box27921_1_gram0_checked : box27921_1_gram0.checkToFrom row27921Orientation.signs (fun _ => false) box27921_1_start = true :=
  Tree.checkToFrom_split_eq box27921_1_gram0_run box27921_1_gram0_left_eq box27921_1_gram0_right_eq box27921_1_gram1_checked box27921_1_gram4_checked

def box27921_1 : CoherenceTree 12 := .box box27921_1_gram0

theorem box27921_1_checked : box27921_1.withAngles row27921Pattern row27921Orientation.signs row27921Cuts
    (fun _ _ => false) (204526754952379, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27921Pattern) (s := row27921Orientation.signs) (cuts := row27921Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 205265626766245)) (t := box27921_1_gram0)
    box27921_1_start_eq box27921_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
