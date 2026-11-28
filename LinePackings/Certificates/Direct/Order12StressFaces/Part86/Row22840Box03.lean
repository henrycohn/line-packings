module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22840Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22840Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22840 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22840_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22840Pattern row22840Cuts (207482242207841, 208221114021707)))).map Grid.toRows)
private def box22840_3_start : Option (Grid 12) := box22840_3_startRows.map Grid.ofRows
private theorem box22840_3_start_eq : (some (angleStart row22840Pattern row22840Cuts (207482242207841, 208221114021707))) = box22840_3_start := by decide +kernel

private def box22840_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22840_3_start.bind (run row22840Orientation.signs 32 0x21732130321021739143432121303210217321303210217321303210217321303210217321303210217321303210217321303210215321303210215321303210a18421532130321043a92153))).map Grid.toRows)
private def box22840_3_gram0_run0 : Option (Grid 12) := box22840_3_gram0_run0Rows.map Grid.ofRows
private theorem box22840_3_gram0_run0_eq : (box22840_3_start.bind (run row22840Orientation.signs 32 0x21732130321021739143432121303210217321303210217321303210217321303210217321303210217321303210217321303210215321303210215321303210a18421532130321043a92153)) = box22840_3_gram0_run0 := by decide +kernel

private def box22840_3_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22840_3_gram0_run0.bind (run row22840Orientation.signs 6 0x217321303210217391434321))).map Grid.toRows)
private def box22840_3_gram0_run32 : Option (Grid 12) := box22840_3_gram0_run32Rows.map Grid.ofRows
private theorem box22840_3_gram0_run32_eq : (box22840_3_gram0_run0.bind (run row22840Orientation.signs 6 0x217321303210217391434321)) = box22840_3_gram0_run32 := by decide +kernel

private theorem box22840_3_gram0_run : box22840_3_start.bind (run row22840Orientation.signs 38 0x21732130321021739143432121303210217321303210217321303210217321303210217321303210217321303210217321303210215321303210215321303210a18421532130321043a92153) = box22840_3_gram0_run32 :=
  run_from_eq row22840Orientation.signs 32 6 0x21732130321021739143432121303210217321303210217321303210217321303210217321303210217321303210217321303210215321303210215321303210a18421532130321043a92153 box22840_3_gram0_run0_eq (box22840_3_gram0_run32_eq)

private def box22840_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22840Orientation.signs box22840_3_gram0_run32 0 0 1 9 (144548123788512) false).map Grid.toRows)
private def box22840_3_gram0_left : Option (Grid 12) := box22840_3_gram0_leftRows.map Grid.ofRows
private theorem box22840_3_gram0_left_eq : splitChild? row22840Orientation.signs box22840_3_gram0_run32 0 0 1 9 (144548123788512) false = box22840_3_gram0_left := by decide +kernel

private def box22840_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22840Orientation.signs box22840_3_gram0_run32 0 0 1 9 (144548123788512) true).map Grid.toRows)
private def box22840_3_gram0_right : Option (Grid 12) := box22840_3_gram0_rightRows.map Grid.ofRows
private theorem box22840_3_gram0_right_eq : splitChild? row22840Orientation.signs box22840_3_gram0_run32 0 0 1 9 (144548123788512) true = box22840_3_gram0_right := by decide +kernel

private def box22840_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22840_3_gram0_left.bind (run row22840Orientation.signs 10 0x7321213032107194217391434391432121303210))).map Grid.toRows)
private def box22840_3_gram1_run0 : Option (Grid 12) := box22840_3_gram1_run0Rows.map Grid.ofRows
private theorem box22840_3_gram1_run0_eq : (box22840_3_gram0_left.bind (run row22840Orientation.signs 10 0x7321213032107194217391434391432121303210)) = box22840_3_gram1_run0 := by decide +kernel

private theorem box22840_3_gram1_run : box22840_3_gram0_left.bind (run row22840Orientation.signs 10 0x7321213032107194217391434391432121303210) = box22840_3_gram1_run0 :=
  box22840_3_gram1_run0_eq

def box22840_3_gram1 : Tree 12 := .close 10 0x7321213032107194217391434391432121303210
private theorem box22840_3_gram1_checked : box22840_3_gram1.checkToFrom row22840Orientation.signs (fun _ => false) box22840_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box22840_3_gram1_run (by decide +kernel)

private def box22840_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22840_3_gram0_right.bind (run row22840Orientation.signs 5 0x21732130321021733210))).map Grid.toRows)
private def box22840_3_gram2_run0 : Option (Grid 12) := box22840_3_gram2_run0Rows.map Grid.ofRows
private theorem box22840_3_gram2_run0_eq : (box22840_3_gram0_right.bind (run row22840Orientation.signs 5 0x21732130321021733210)) = box22840_3_gram2_run0 := by decide +kernel

private theorem box22840_3_gram2_run : box22840_3_gram0_right.bind (run row22840Orientation.signs 5 0x21732130321021733210) = box22840_3_gram2_run0 :=
  box22840_3_gram2_run0_eq

private def box22840_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22840Orientation.signs box22840_3_gram2_run0 0 0 1 9 (176384618905109) false).map Grid.toRows)
private def box22840_3_gram2_left : Option (Grid 12) := box22840_3_gram2_leftRows.map Grid.ofRows
private theorem box22840_3_gram2_left_eq : splitChild? row22840Orientation.signs box22840_3_gram2_run0 0 0 1 9 (176384618905109) false = box22840_3_gram2_left := by decide +kernel

private def box22840_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22840Orientation.signs box22840_3_gram2_run0 0 0 1 9 (176384618905109) true).map Grid.toRows)
private def box22840_3_gram2_right : Option (Grid 12) := box22840_3_gram2_rightRows.map Grid.ofRows
private theorem box22840_3_gram2_right_eq : splitChild? row22840Orientation.signs box22840_3_gram2_run0 0 0 1 9 (176384618905109) true = box22840_3_gram2_right := by decide +kernel

private def box22840_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22840_3_gram2_left.bind (run row22840Orientation.signs 6 0x732121303210719421733210))).map Grid.toRows)
private def box22840_3_gram3_run0 : Option (Grid 12) := box22840_3_gram3_run0Rows.map Grid.ofRows
private theorem box22840_3_gram3_run0_eq : (box22840_3_gram2_left.bind (run row22840Orientation.signs 6 0x732121303210719421733210)) = box22840_3_gram3_run0 := by decide +kernel

private theorem box22840_3_gram3_run : box22840_3_gram2_left.bind (run row22840Orientation.signs 6 0x732121303210719421733210) = box22840_3_gram3_run0 :=
  box22840_3_gram3_run0_eq

def box22840_3_gram3 : Tree 12 := .close 6 0x732121303210719421733210
private theorem box22840_3_gram3_checked : box22840_3_gram3.checkToFrom row22840Orientation.signs (fun _ => false) box22840_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box22840_3_gram3_run (by decide +kernel)

private def box22840_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22840_3_gram2_right.bind (run row22840Orientation.signs 32 0x21b8b296b175b983b783b35298a1b281537182712130321092a7b175827381732173b7627532b7a187a1b2a1ba815371a2717321769021303210b7a8b1858573a27381732173753287a18571a37170317321213032108173217387a1732121303210a1947194217321303210))).map Grid.toRows)
private def box22840_3_gram4_run0 : Option (Grid 12) := box22840_3_gram4_run0Rows.map Grid.ofRows
private theorem box22840_3_gram4_run0_eq : (box22840_3_gram2_right.bind (run row22840Orientation.signs 32 0x21b8b296b175b983b783b35298a1b281537182712130321092a7b175827381732173b7627532b7a187a1b2a1ba815371a2717321769021303210b7a8b1858573a27381732173753287a18571a37170317321213032108173217387a1732121303210a1947194217321303210)) = box22840_3_gram4_run0 := by decide +kernel

private def box22840_3_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22840_3_gram4_run0.bind (run row22840Orientation.signs 22 0x21b8b296b175b983b783b35298a1b281537182712130321092a7b175827381732173b7627532b7a187a1b2a1))).map Grid.toRows)
private def box22840_3_gram4_run32 : Option (Grid 12) := box22840_3_gram4_run32Rows.map Grid.ofRows
private theorem box22840_3_gram4_run32_eq : (box22840_3_gram4_run0.bind (run row22840Orientation.signs 22 0x21b8b296b175b983b783b35298a1b281537182712130321092a7b175827381732173b7627532b7a187a1b2a1)) = box22840_3_gram4_run32 := by decide +kernel

private theorem box22840_3_gram4_run : box22840_3_gram2_right.bind (run row22840Orientation.signs 54 0x21b8b296b175b983b783b35298a1b281537182712130321092a7b175827381732173b7627532b7a187a1b2a1ba815371a2717321769021303210b7a8b1858573a27381732173753287a18571a37170317321213032108173217387a1732121303210a1947194217321303210) = box22840_3_gram4_run32 :=
  run_from_eq row22840Orientation.signs 32 22 0x21b8b296b175b983b783b35298a1b281537182712130321092a7b175827381732173b7627532b7a187a1b2a1ba815371a2717321769021303210b7a8b1858573a27381732173753287a18571a37170317321213032108173217387a1732121303210a1947194217321303210 box22840_3_gram4_run0_eq (box22840_3_gram4_run32_eq)

def box22840_3_gram4 : Tree 12 := .close 54 0x21b8b296b175b983b783b35298a1b281537182712130321092a7b175827381732173b7627532b7a187a1b2a1ba815371a2717321769021303210b7a8b1858573a27381732173753287a18571a37170317321213032108173217387a1732121303210a1947194217321303210
private theorem box22840_3_gram4_checked : box22840_3_gram4.checkToFrom row22840Orientation.signs (fun _ => false) box22840_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box22840_3_gram4_run (by decide +kernel)

def box22840_3_gram2 : Tree 12 := .split 5 0x21732130321021733210 1 9 (176384618905109) box22840_3_gram3 box22840_3_gram4
private theorem box22840_3_gram2_checked : box22840_3_gram2.checkToFrom row22840Orientation.signs (fun _ => false) box22840_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box22840_3_gram2_run box22840_3_gram2_left_eq box22840_3_gram2_right_eq box22840_3_gram3_checked box22840_3_gram4_checked

def box22840_3_gram0 : Tree 12 := .split 38 0x21732130321021739143432121303210217321303210217321303210217321303210217321303210217321303210217321303210215321303210215321303210a18421532130321043a92153 1 9 (144548123788512) box22840_3_gram1 box22840_3_gram2
private theorem box22840_3_gram0_checked : box22840_3_gram0.checkToFrom row22840Orientation.signs (fun _ => false) box22840_3_start = true :=
  Tree.checkToFrom_split_eq box22840_3_gram0_run box22840_3_gram0_left_eq box22840_3_gram0_right_eq box22840_3_gram1_checked box22840_3_gram2_checked

def box22840_3 : CoherenceTree 12 := .box box22840_3_gram0

theorem box22840_3_checked : box22840_3.withAngles row22840Pattern row22840Orientation.signs row22840Cuts
    (fun _ _ => false) (207482242207841, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22840Pattern) (s := row22840Orientation.signs) (cuts := row22840Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 208221114021707)) (t := box22840_3_gram0)
    box22840_3_start_eq box22840_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
