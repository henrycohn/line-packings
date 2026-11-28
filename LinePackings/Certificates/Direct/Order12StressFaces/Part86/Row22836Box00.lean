module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22836Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22836Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22836 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22836_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22836Pattern row22836Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box22836_0_start : Option (Grid 12) := box22836_0_startRows.map Grid.ofRows
private theorem box22836_0_start_eq : (some (angleStart row22836Pattern row22836Cuts (203787883138514, 205265626766245))) = box22836_0_start := by decide +kernel

private def box22836_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_0_start.bind (run row22836Orientation.signs 32 0x2130321063a9a3b8b3a8215321303210a3b8b3a8215321303210a3b8b3a8b3752153213073203210a3b8b3a87094976476a421535481735132516490439091402130))).map Grid.toRows)
private def box22836_0_gram0_run0 : Option (Grid 12) := box22836_0_gram0_run0Rows.map Grid.ofRows
private theorem box22836_0_gram0_run0_eq : (box22836_0_start.bind (run row22836Orientation.signs 32 0x2130321063a9a3b8b3a8215321303210a3b8b3a8215321303210a3b8b3a8b3752153213073203210a3b8b3a87094976476a421535481735132516490439091402130)) = box22836_0_gram0_run0 := by decide +kernel

private def box22836_0_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_0_gram0_run0.bind (run row22836Orientation.signs 1 0x2130))).map Grid.toRows)
private def box22836_0_gram0_run32 : Option (Grid 12) := box22836_0_gram0_run32Rows.map Grid.ofRows
private theorem box22836_0_gram0_run32_eq : (box22836_0_gram0_run0.bind (run row22836Orientation.signs 1 0x2130)) = box22836_0_gram0_run32 := by decide +kernel

private theorem box22836_0_gram0_run : box22836_0_start.bind (run row22836Orientation.signs 33 0x2130321063a9a3b8b3a8215321303210a3b8b3a8215321303210a3b8b3a8b3752153213073203210a3b8b3a87094976476a421535481735132516490439091402130) = box22836_0_gram0_run32 :=
  run_from_eq row22836Orientation.signs 32 1 0x2130321063a9a3b8b3a8215321303210a3b8b3a8215321303210a3b8b3a8b3752153213073203210a3b8b3a87094976476a421535481735132516490439091402130 box22836_0_gram0_run0_eq (box22836_0_gram0_run32_eq)

private def box22836_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_0_gram0_run32 0 0 3 4 (142913859889075) false).map Grid.toRows)
private def box22836_0_gram0_left : Option (Grid 12) := box22836_0_gram0_leftRows.map Grid.ofRows
private theorem box22836_0_gram0_left_eq : splitChild? row22836Orientation.signs box22836_0_gram0_run32 0 0 3 4 (142913859889075) false = box22836_0_gram0_left := by decide +kernel

private def box22836_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_0_gram0_run32 0 0 3 4 (142913859889075) true).map Grid.toRows)
private def box22836_0_gram0_right : Option (Grid 12) := box22836_0_gram0_rightRows.map Grid.ofRows
private theorem box22836_0_gram0_right_eq : splitChild? row22836Orientation.signs box22836_0_gram0_run32 0 0 3 4 (142913859889075) true = box22836_0_gram0_right := by decide +kernel

private def box22836_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_0_gram0_left.bind (run row22836Orientation.signs 32 0x71a881a7a174a16487545463756271626152764242314360426021606340643061302130321063a9a3b8b37561847364735461932153654391435341543140314360634021303210))).map Grid.toRows)
private def box22836_0_gram1_run0 : Option (Grid 12) := box22836_0_gram1_run0Rows.map Grid.ofRows
private theorem box22836_0_gram1_run0_eq : (box22836_0_gram0_left.bind (run row22836Orientation.signs 32 0x71a881a7a174a16487545463756271626152764242314360426021606340643061302130321063a9a3b8b37561847364735461932153654391435341543140314360634021303210)) = box22836_0_gram1_run0 := by decide +kernel

private def box22836_0_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_0_gram1_run0.bind (run row22836Orientation.signs 4 0x71a881a7a174a164))).map Grid.toRows)
private def box22836_0_gram1_run32 : Option (Grid 12) := box22836_0_gram1_run32Rows.map Grid.ofRows
private theorem box22836_0_gram1_run32_eq : (box22836_0_gram1_run0.bind (run row22836Orientation.signs 4 0x71a881a7a174a164)) = box22836_0_gram1_run32 := by decide +kernel

private theorem box22836_0_gram1_run : box22836_0_gram0_left.bind (run row22836Orientation.signs 36 0x71a881a7a174a16487545463756271626152764242314360426021606340643061302130321063a9a3b8b37561847364735461932153654391435341543140314360634021303210) = box22836_0_gram1_run32 :=
  run_from_eq row22836Orientation.signs 32 4 0x71a881a7a174a16487545463756271626152764242314360426021606340643061302130321063a9a3b8b37561847364735461932153654391435341543140314360634021303210 box22836_0_gram1_run0_eq (box22836_0_gram1_run32_eq)

def box22836_0_gram1 : Tree 12 := .close 36 0x71a881a7a174a16487545463756271626152764242314360426021606340643061302130321063a9a3b8b37561847364735461932153654391435341543140314360634021303210
private theorem box22836_0_gram1_checked : box22836_0_gram1.checkToFrom row22836Orientation.signs (fun _ => false) box22836_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box22836_0_gram1_run (by decide +kernel)

private def box22836_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_0_gram0_right.bind (run row22836Orientation.signs 28 0x71a8a174a164875471626152216061302130321063a9a3b8b3a8b37521606130732063a9a3b8b37570946184736461939143635240316540))).map Grid.toRows)
private def box22836_0_gram2_run0 : Option (Grid 12) := box22836_0_gram2_run0Rows.map Grid.ofRows
private theorem box22836_0_gram2_run0_eq : (box22836_0_gram0_right.bind (run row22836Orientation.signs 28 0x71a8a174a164875471626152216061302130321063a9a3b8b3a8b37521606130732063a9a3b8b37570946184736461939143635240316540)) = box22836_0_gram2_run0 := by decide +kernel

private theorem box22836_0_gram2_run : box22836_0_gram0_right.bind (run row22836Orientation.signs 28 0x71a8a174a164875471626152216061302130321063a9a3b8b3a8b37521606130732063a9a3b8b37570946184736461939143635240316540) = box22836_0_gram2_run0 :=
  box22836_0_gram2_run0_eq

def box22836_0_gram2 : Tree 12 := .close 28 0x71a8a174a164875471626152216061302130321063a9a3b8b3a8b37521606130732063a9a3b8b37570946184736461939143635240316540
private theorem box22836_0_gram2_checked : box22836_0_gram2.checkToFrom row22836Orientation.signs (fun _ => false) box22836_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box22836_0_gram2_run (by decide +kernel)

def box22836_0_gram0 : Tree 12 := .split 33 0x2130321063a9a3b8b3a8215321303210a3b8b3a8215321303210a3b8b3a8b3752153213073203210a3b8b3a87094976476a421535481735132516490439091402130 3 4 (142913859889075) box22836_0_gram1 box22836_0_gram2
private theorem box22836_0_gram0_checked : box22836_0_gram0.checkToFrom row22836Orientation.signs (fun _ => false) box22836_0_start = true :=
  Tree.checkToFrom_split_eq box22836_0_gram0_run box22836_0_gram0_left_eq box22836_0_gram0_right_eq box22836_0_gram1_checked box22836_0_gram2_checked

def box22836_0 : CoherenceTree 12 := .box box22836_0_gram0

theorem box22836_0_checked : box22836_0.withAngles row22836Pattern row22836Orientation.signs row22836Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22836Pattern) (s := row22836Orientation.signs) (cuts := row22836Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box22836_0_gram0)
    box22836_0_start_eq box22836_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
