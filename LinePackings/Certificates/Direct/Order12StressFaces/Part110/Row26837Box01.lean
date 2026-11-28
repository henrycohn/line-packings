module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26837Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26837Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26837 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26837_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26837Pattern row26837Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box26837_1_start : Option (Grid 12) := box26837_1_startRows.map Grid.ofRows
private theorem box26837_1_start_eq : (some (angleStart row26837Pattern row26837Cuts (204526754952379, 204896190859312))) = box26837_1_start := by decide +kernel

private def box26837_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_1_start.bind (run row26837Orientation.signs 16 0x9253321050419031213032102130321091549043804354918041853121303210))).map Grid.toRows)
private def box26837_1_gram0_run0 : Option (Grid 12) := box26837_1_gram0_run0Rows.map Grid.ofRows
private theorem box26837_1_gram0_run0_eq : (box26837_1_start.bind (run row26837Orientation.signs 16 0x9253321050419031213032102130321091549043804354918041853121303210)) = box26837_1_gram0_run0 := by decide +kernel

private theorem box26837_1_gram0_run : box26837_1_start.bind (run row26837Orientation.signs 16 0x9253321050419031213032102130321091549043804354918041853121303210) = box26837_1_gram0_run0 :=
  box26837_1_gram0_run0_eq

private def box26837_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_1_gram0_run0 0 0 0 6 (110324860391599) false).map Grid.toRows)
private def box26837_1_gram0_left : Option (Grid 12) := box26837_1_gram0_leftRows.map Grid.ofRows
private theorem box26837_1_gram0_left_eq : splitChild? row26837Orientation.signs box26837_1_gram0_run0 0 0 0 6 (110324860391599) false = box26837_1_gram0_left := by decide +kernel

private def box26837_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_1_gram0_run0 0 0 0 6 (110324860391599) true).map Grid.toRows)
private def box26837_1_gram0_right : Option (Grid 12) := box26837_1_gram0_rightRows.map Grid.ofRows
private theorem box26837_1_gram0_right_eq : splitChild? row26837Orientation.signs box26837_1_gram0_run0 0 0 0 6 (110324860391599) true = box26837_1_gram0_right := by decide +kernel

private def box26837_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_1_gram0_left.bind (run row26837Orientation.signs 10 0x9084986490626051648086406410509390626180))).map Grid.toRows)
private def box26837_1_gram1_run0 : Option (Grid 12) := box26837_1_gram1_run0Rows.map Grid.ofRows
private theorem box26837_1_gram1_run0_eq : (box26837_1_gram0_left.bind (run row26837Orientation.signs 10 0x9084986490626051648086406410509390626180)) = box26837_1_gram1_run0 := by decide +kernel

private theorem box26837_1_gram1_run : box26837_1_gram0_left.bind (run row26837Orientation.signs 10 0x9084986490626051648086406410509390626180) = box26837_1_gram1_run0 :=
  box26837_1_gram1_run0_eq

def box26837_1_gram1 : Tree 12 := .close 10 0x9084986490626051648086406410509390626180
private theorem box26837_1_gram1_checked : box26837_1_gram1.checkToFrom row26837Orientation.signs (fun _ => false) box26837_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box26837_1_gram1_run (by decide +kernel)

private def box26837_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_1_gram0_right.bind (run row26837Orientation.signs 20 0x95405410509490849062928121808230829698548510541050989840908498545481851050939062))).map Grid.toRows)
private def box26837_1_gram2_run0 : Option (Grid 12) := box26837_1_gram2_run0Rows.map Grid.ofRows
private theorem box26837_1_gram2_run0_eq : (box26837_1_gram0_right.bind (run row26837Orientation.signs 20 0x95405410509490849062928121808230829698548510541050989840908498545481851050939062)) = box26837_1_gram2_run0 := by decide +kernel

private theorem box26837_1_gram2_run : box26837_1_gram0_right.bind (run row26837Orientation.signs 20 0x95405410509490849062928121808230829698548510541050989840908498545481851050939062) = box26837_1_gram2_run0 :=
  box26837_1_gram2_run0_eq

def box26837_1_gram2 : Tree 12 := .close 20 0x95405410509490849062928121808230829698548510541050989840908498545481851050939062
private theorem box26837_1_gram2_checked : box26837_1_gram2.checkToFrom row26837Orientation.signs (fun _ => false) box26837_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box26837_1_gram2_run (by decide +kernel)

def box26837_1_gram0 : Tree 12 := .split 16 0x9253321050419031213032102130321091549043804354918041853121303210 0 6 (110324860391599) box26837_1_gram1 box26837_1_gram2
private theorem box26837_1_gram0_checked : box26837_1_gram0.checkToFrom row26837Orientation.signs (fun _ => false) box26837_1_start = true :=
  Tree.checkToFrom_split_eq box26837_1_gram0_run box26837_1_gram0_left_eq box26837_1_gram0_right_eq box26837_1_gram1_checked box26837_1_gram2_checked

def box26837_1 : CoherenceTree 12 := .box box26837_1_gram0

theorem box26837_1_checked : box26837_1.withAngles row26837Pattern row26837Orientation.signs row26837Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26837Pattern) (s := row26837Orientation.signs) (cuts := row26837Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box26837_1_gram0)
    box26837_1_start_eq box26837_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
