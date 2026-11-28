module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19743Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19743Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19743 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19743_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19743Pattern row19743Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box19743_0_start : Option (Grid 12) := box19743_0_startRows.map Grid.ofRows
private theorem box19743_0_start_eq : (some (angleStart row19743Pattern row19743Cuts (203787883138514, 204157319045446))) = box19743_0_start := by decide +kernel

private def box19743_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_0_start.bind (run row19743Orientation.signs 19 0x21532130321021532130321021532130321021532130321021539843814365a2438195712130))).map Grid.toRows)
private def box19743_0_gram0_run0 : Option (Grid 12) := box19743_0_gram0_run0Rows.map Grid.ofRows
private theorem box19743_0_gram0_run0_eq : (box19743_0_start.bind (run row19743Orientation.signs 19 0x21532130321021532130321021532130321021532130321021539843814365a2438195712130)) = box19743_0_gram0_run0 := by decide +kernel

private theorem box19743_0_gram0_run : box19743_0_start.bind (run row19743Orientation.signs 19 0x21532130321021532130321021532130321021532130321021539843814365a2438195712130) = box19743_0_gram0_run0 :=
  box19743_0_gram0_run0_eq

private def box19743_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_0_gram0_run0 0 0 1 10 (108883598559678) false).map Grid.toRows)
private def box19743_0_gram0_left : Option (Grid 12) := box19743_0_gram0_leftRows.map Grid.ofRows
private theorem box19743_0_gram0_left_eq : splitChild? row19743Orientation.signs box19743_0_gram0_run0 0 0 1 10 (108883598559678) false = box19743_0_gram0_left := by decide +kernel

private def box19743_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_0_gram0_run0 0 0 1 10 (108883598559678) true).map Grid.toRows)
private def box19743_0_gram0_right : Option (Grid 12) := box19743_0_gram0_rightRows.map Grid.ofRows
private theorem box19743_0_gram0_right_eq : splitChild? row19743Orientation.signs box19743_0_gram0_run0 0 0 1 10 (108883598559678) true = box19743_0_gram0_right := by decide +kernel

private def box19743_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_0_gram0_left.bind (run row19743Orientation.signs 20 0x64a5653263203210a26560525021213032102153213032102153745121303210215354a121303210))).map Grid.toRows)
private def box19743_0_gram1_run0 : Option (Grid 12) := box19743_0_gram1_run0Rows.map Grid.ofRows
private theorem box19743_0_gram1_run0_eq : (box19743_0_gram0_left.bind (run row19743Orientation.signs 20 0x64a5653263203210a26560525021213032102153213032102153745121303210215354a121303210)) = box19743_0_gram1_run0 := by decide +kernel

private theorem box19743_0_gram1_run : box19743_0_gram0_left.bind (run row19743Orientation.signs 20 0x64a5653263203210a26560525021213032102153213032102153745121303210215354a121303210) = box19743_0_gram1_run0 :=
  box19743_0_gram1_run0_eq

private def box19743_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_0_gram1_run0 0 0 3 10 (-113134222203042) false).map Grid.toRows)
private def box19743_0_gram1_left : Option (Grid 12) := box19743_0_gram1_leftRows.map Grid.ofRows
private theorem box19743_0_gram1_left_eq : splitChild? row19743Orientation.signs box19743_0_gram1_run0 0 0 3 10 (-113134222203042) false = box19743_0_gram1_left := by decide +kernel

private def box19743_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_0_gram1_run0 0 0 3 10 (-113134222203042) true).map Grid.toRows)
private def box19743_0_gram1_right : Option (Grid 12) := box19743_0_gram1_rightRows.map Grid.ofRows
private theorem box19743_0_gram1_right_eq : splitChild? row19743Orientation.signs box19743_0_gram1_run0 0 0 3 10 (-113134222203042) true = box19743_0_gram1_right := by decide +kernel

private def box19743_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_0_gram1_left.bind (run row19743Orientation.signs 28 0x53626352637565a46532649754a664a5637596536532649763759653653263848640649764a596536532638486406497965343a795a4a943))).map Grid.toRows)
private def box19743_0_gram2_run0 : Option (Grid 12) := box19743_0_gram2_run0Rows.map Grid.ofRows
private theorem box19743_0_gram2_run0_eq : (box19743_0_gram1_left.bind (run row19743Orientation.signs 28 0x53626352637565a46532649754a664a5637596536532649763759653653263848640649764a596536532638486406497965343a795a4a943)) = box19743_0_gram2_run0 := by decide +kernel

private theorem box19743_0_gram2_run : box19743_0_gram1_left.bind (run row19743Orientation.signs 28 0x53626352637565a46532649754a664a5637596536532649763759653653263848640649764a596536532638486406497965343a795a4a943) = box19743_0_gram2_run0 :=
  box19743_0_gram2_run0_eq

def box19743_0_gram2 : Tree 12 := .close 28 0x53626352637565a46532649754a664a5637596536532649763759653653263848640649764a596536532638486406497965343a795a4a943
private theorem box19743_0_gram2_checked : box19743_0_gram2.checkToFrom row19743Orientation.signs (fun _ => false) box19743_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box19743_0_gram2_run (by decide +kernel)

private def box19743_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_0_gram1_right.bind (run row19743Orientation.signs 19 0xa064a063a65363a2a3625362a06265326032648063a886a763a7649787a396a3a983a083a253))).map Grid.toRows)
private def box19743_0_gram3_run0 : Option (Grid 12) := box19743_0_gram3_run0Rows.map Grid.ofRows
private theorem box19743_0_gram3_run0_eq : (box19743_0_gram1_right.bind (run row19743Orientation.signs 19 0xa064a063a65363a2a3625362a06265326032648063a886a763a7649787a396a3a983a083a253)) = box19743_0_gram3_run0 := by decide +kernel

private theorem box19743_0_gram3_run : box19743_0_gram1_right.bind (run row19743Orientation.signs 19 0xa064a063a65363a2a3625362a06265326032648063a886a763a7649787a396a3a983a083a253) = box19743_0_gram3_run0 :=
  box19743_0_gram3_run0_eq

def box19743_0_gram3 : Tree 12 := .close 19 0xa064a063a65363a2a3625362a06265326032648063a886a763a7649787a396a3a983a083a253
private theorem box19743_0_gram3_checked : box19743_0_gram3.checkToFrom row19743Orientation.signs (fun _ => false) box19743_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box19743_0_gram3_run (by decide +kernel)

def box19743_0_gram1 : Tree 12 := .split 20 0x64a5653263203210a26560525021213032102153213032102153745121303210215354a121303210 3 10 (-113134222203042) box19743_0_gram2 box19743_0_gram3
private theorem box19743_0_gram1_checked : box19743_0_gram1.checkToFrom row19743Orientation.signs (fun _ => false) box19743_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box19743_0_gram1_run box19743_0_gram1_left_eq box19743_0_gram1_right_eq box19743_0_gram2_checked box19743_0_gram3_checked

private def box19743_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_0_gram0_right.bind (run row19743Orientation.signs 22 0x9271923192309276725353629681867172619031612096ba63a761a791a472536052603287a1a971a3515021))).map Grid.toRows)
private def box19743_0_gram4_run0 : Option (Grid 12) := box19743_0_gram4_run0Rows.map Grid.ofRows
private theorem box19743_0_gram4_run0_eq : (box19743_0_gram0_right.bind (run row19743Orientation.signs 22 0x9271923192309276725353629681867172619031612096ba63a761a791a472536052603287a1a971a3515021)) = box19743_0_gram4_run0 := by decide +kernel

private theorem box19743_0_gram4_run : box19743_0_gram0_right.bind (run row19743Orientation.signs 22 0x9271923192309276725353629681867172619031612096ba63a761a791a472536052603287a1a971a3515021) = box19743_0_gram4_run0 :=
  box19743_0_gram4_run0_eq

def box19743_0_gram4 : Tree 12 := .close 22 0x9271923192309276725353629681867172619031612096ba63a761a791a472536052603287a1a971a3515021
private theorem box19743_0_gram4_checked : box19743_0_gram4.checkToFrom row19743Orientation.signs (fun _ => false) box19743_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box19743_0_gram4_run (by decide +kernel)

def box19743_0_gram0 : Tree 12 := .split 19 0x21532130321021532130321021532130321021532130321021539843814365a2438195712130 1 10 (108883598559678) box19743_0_gram1 box19743_0_gram4
private theorem box19743_0_gram0_checked : box19743_0_gram0.checkToFrom row19743Orientation.signs (fun _ => false) box19743_0_start = true :=
  Tree.checkToFrom_split_eq box19743_0_gram0_run box19743_0_gram0_left_eq box19743_0_gram0_right_eq box19743_0_gram1_checked box19743_0_gram4_checked

def box19743_0 : CoherenceTree 12 := .box box19743_0_gram0

theorem box19743_0_checked : box19743_0.withAngles row19743Pattern row19743Orientation.signs row19743Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19743Pattern) (s := row19743Orientation.signs) (cuts := row19743Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box19743_0_gram0)
    box19743_0_start_eq box19743_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
