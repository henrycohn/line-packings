module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19932Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19932Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19932 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19932_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19932Pattern row19932Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box19932_2_start : Option (Grid 12) := box19932_2_startRows.map Grid.ofRows
private theorem box19932_2_start_eq : (some (angleStart row19932Pattern row19932Cuts (205265626766245, 205635062673177))) = box19932_2_start := by decide +kernel

private def box19932_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_2_start.bind (run row19932Orientation.signs 21 0x729121303210725321532130321021532130321021532130321063a79174215365b23251753121303210))).map Grid.toRows)
private def box19932_2_gram0_run0 : Option (Grid 12) := box19932_2_gram0_run0Rows.map Grid.ofRows
private theorem box19932_2_gram0_run0_eq : (box19932_2_start.bind (run row19932Orientation.signs 21 0x729121303210725321532130321021532130321021532130321063a79174215365b23251753121303210)) = box19932_2_gram0_run0 := by decide +kernel

private theorem box19932_2_gram0_run : box19932_2_start.bind (run row19932Orientation.signs 21 0x729121303210725321532130321021532130321021532130321063a79174215365b23251753121303210) = box19932_2_gram0_run0 :=
  box19932_2_gram0_run0_eq

private def box19932_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_2_gram0_run0 0 0 3 6 (95507321531715) false).map Grid.toRows)
private def box19932_2_gram0_left : Option (Grid 12) := box19932_2_gram0_leftRows.map Grid.ofRows
private theorem box19932_2_gram0_left_eq : splitChild? row19932Orientation.signs box19932_2_gram0_run0 0 0 3 6 (95507321531715) false = box19932_2_gram0_left := by decide +kernel

private def box19932_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_2_gram0_run0 0 0 3 6 (95507321531715) true).map Grid.toRows)
private def box19932_2_gram0_right : Option (Grid 12) := box19932_2_gram0_rightRows.map Grid.ofRows
private theorem box19932_2_gram0_right_eq : splitChild? row19932Orientation.signs box19932_2_gram0_run0 0 0 3 6 (95507321531715) true = box19932_2_gram0_right := by decide +kernel

private def box19932_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_2_gram0_left.bind (run row19932Orientation.signs 22 0x903193b8927172536052603272919271b96150212130321086b9b365b1652153615265322130321061532153))).map Grid.toRows)
private def box19932_2_gram1_run0 : Option (Grid 12) := box19932_2_gram1_run0Rows.map Grid.ofRows
private theorem box19932_2_gram1_run0_eq : (box19932_2_gram0_left.bind (run row19932Orientation.signs 22 0x903193b8927172536052603272919271b96150212130321086b9b365b1652153615265322130321061532153)) = box19932_2_gram1_run0 := by decide +kernel

private theorem box19932_2_gram1_run : box19932_2_gram0_left.bind (run row19932Orientation.signs 22 0x903193b8927172536052603272919271b96150212130321086b9b365b1652153615265322130321061532153) = box19932_2_gram1_run0 :=
  box19932_2_gram1_run0_eq

private def box19932_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_2_gram1_run0 0 0 0 6 (113619182055748) false).map Grid.toRows)
private def box19932_2_gram1_left : Option (Grid 12) := box19932_2_gram1_leftRows.map Grid.ofRows
private theorem box19932_2_gram1_left_eq : splitChild? row19932Orientation.signs box19932_2_gram1_run0 0 0 0 6 (113619182055748) false = box19932_2_gram1_left := by decide +kernel

private def box19932_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_2_gram1_run0 0 0 0 6 (113619182055748) true).map Grid.toRows)
private def box19932_2_gram1_right : Option (Grid 12) := box19932_2_gram1_rightRows.map Grid.ofRows
private theorem box19932_2_gram1_right_eq : splitChild? row19932Orientation.signs box19932_2_gram1_run0 0 0 0 6 (113619182055748) true = box19932_2_gram1_right := by decide +kernel

private def box19932_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_2_gram1_left.bind (run row19932Orientation.signs 4 0x4096609490626480))).map Grid.toRows)
private def box19932_2_gram2_run0 : Option (Grid 12) := box19932_2_gram2_run0Rows.map Grid.ofRows
private theorem box19932_2_gram2_run0_eq : (box19932_2_gram1_left.bind (run row19932Orientation.signs 4 0x4096609490626480)) = box19932_2_gram2_run0 := by decide +kernel

private theorem box19932_2_gram2_run : box19932_2_gram1_left.bind (run row19932Orientation.signs 4 0x4096609490626480) = box19932_2_gram2_run0 :=
  box19932_2_gram2_run0_eq

def box19932_2_gram2 : Tree 12 := .close 4 0x4096609490626480
private theorem box19932_2_gram2_checked : box19932_2_gram2.checkToFrom row19932Orientation.signs (fun _ => false) box19932_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box19932_2_gram2_run (by decide +kernel)

private def box19932_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_2_gram1_right.bind (run row19932Orientation.signs 32 0x519895b685b691b681b6b196b16561849174b983653286918491819071909180951085109310b39895b69174819390629271849074906470974071309310709490625062))).map Grid.toRows)
private def box19932_2_gram3_run0 : Option (Grid 12) := box19932_2_gram3_run0Rows.map Grid.ofRows
private theorem box19932_2_gram3_run0_eq : (box19932_2_gram1_right.bind (run row19932Orientation.signs 32 0x519895b685b691b681b6b196b16561849174b983653286918491819071909180951085109310b39895b69174819390629271849074906470974071309310709490625062)) = box19932_2_gram3_run0 := by decide +kernel

private def box19932_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_2_gram3_run0.bind (run row19932Orientation.signs 2 0x519895b6))).map Grid.toRows)
private def box19932_2_gram3_run32 : Option (Grid 12) := box19932_2_gram3_run32Rows.map Grid.ofRows
private theorem box19932_2_gram3_run32_eq : (box19932_2_gram3_run0.bind (run row19932Orientation.signs 2 0x519895b6)) = box19932_2_gram3_run32 := by decide +kernel

private theorem box19932_2_gram3_run : box19932_2_gram1_right.bind (run row19932Orientation.signs 34 0x519895b685b691b681b6b196b16561849174b983653286918491819071909180951085109310b39895b69174819390629271849074906470974071309310709490625062) = box19932_2_gram3_run32 :=
  run_from_eq row19932Orientation.signs 32 2 0x519895b685b691b681b6b196b16561849174b983653286918491819071909180951085109310b39895b69174819390629271849074906470974071309310709490625062 box19932_2_gram3_run0_eq (box19932_2_gram3_run32_eq)

def box19932_2_gram3 : Tree 12 := .close 34 0x519895b685b691b681b6b196b16561849174b983653286918491819071909180951085109310b39895b69174819390629271849074906470974071309310709490625062
private theorem box19932_2_gram3_checked : box19932_2_gram3.checkToFrom row19932Orientation.signs (fun _ => false) box19932_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box19932_2_gram3_run (by decide +kernel)

def box19932_2_gram1 : Tree 12 := .split 22 0x903193b8927172536052603272919271b96150212130321086b9b365b1652153615265322130321061532153 0 6 (113619182055748) box19932_2_gram2 box19932_2_gram3
private theorem box19932_2_gram1_checked : box19932_2_gram1.checkToFrom row19932Orientation.signs (fun _ => false) box19932_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box19932_2_gram1_run box19932_2_gram1_left_eq box19932_2_gram1_right_eq box19932_2_gram2_checked box19932_2_gram3_checked

private def box19932_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_2_gram0_right.bind (run row19932Orientation.signs 9 0x217661535362615265327291927121303210))).map Grid.toRows)
private def box19932_2_gram4_run0 : Option (Grid 12) := box19932_2_gram4_run0Rows.map Grid.ofRows
private theorem box19932_2_gram4_run0_eq : (box19932_2_gram0_right.bind (run row19932Orientation.signs 9 0x217661535362615265327291927121303210)) = box19932_2_gram4_run0 := by decide +kernel

private theorem box19932_2_gram4_run : box19932_2_gram0_right.bind (run row19932Orientation.signs 9 0x217661535362615265327291927121303210) = box19932_2_gram4_run0 :=
  box19932_2_gram4_run0_eq

def box19932_2_gram4 : Tree 12 := .close 9 0x217661535362615265327291927121303210
private theorem box19932_2_gram4_checked : box19932_2_gram4.checkToFrom row19932Orientation.signs (fun _ => false) box19932_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box19932_2_gram4_run (by decide +kernel)

def box19932_2_gram0 : Tree 12 := .split 21 0x729121303210725321532130321021532130321021532130321063a79174215365b23251753121303210 3 6 (95507321531715) box19932_2_gram1 box19932_2_gram4
private theorem box19932_2_gram0_checked : box19932_2_gram0.checkToFrom row19932Orientation.signs (fun _ => false) box19932_2_start = true :=
  Tree.checkToFrom_split_eq box19932_2_gram0_run box19932_2_gram0_left_eq box19932_2_gram0_right_eq box19932_2_gram1_checked box19932_2_gram4_checked

def box19932_2 : CoherenceTree 12 := .box box19932_2_gram0

theorem box19932_2_checked : box19932_2.withAngles row19932Pattern row19932Orientation.signs row19932Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19932Pattern) (s := row19932Orientation.signs) (cuts := row19932Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box19932_2_gram0)
    box19932_2_start_eq box19932_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
