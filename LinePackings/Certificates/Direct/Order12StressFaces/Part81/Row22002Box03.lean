module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22002Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22002Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22002 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22002_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22002Pattern row22002Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box22002_3_start : Option (Grid 12) := box22002_3_startRows.map Grid.ofRows
private theorem box22002_3_start_eq : (some (angleStart row22002Pattern row22002Cuts (206373934487043, 206743370393976))) = box22002_3_start := by decide +kernel

private def box22002_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_3_start.bind (run row22002Orientation.signs 32 0x215343a221303210a3b8b3a8b375a27321532130321073a9a3b8b3a8b3752130321073a9a3b8b3a8b3752153321073a9a3b8b3a8b3752130321073a9a3b8b3a82130321073b97320a3b8b3a870642153b3a9a3b8b3a8748554813251946021303210))).map Grid.toRows)
private def box22002_3_gram0_run0 : Option (Grid 12) := box22002_3_gram0_run0Rows.map Grid.ofRows
private theorem box22002_3_gram0_run0_eq : (box22002_3_start.bind (run row22002Orientation.signs 32 0x215343a221303210a3b8b3a8b375a27321532130321073a9a3b8b3a8b3752130321073a9a3b8b3a8b3752153321073a9a3b8b3a8b3752130321073a9a3b8b3a82130321073b97320a3b8b3a870642153b3a9a3b8b3a8748554813251946021303210)) = box22002_3_gram0_run0 := by decide +kernel

private def box22002_3_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_3_gram0_run0.bind (run row22002Orientation.signs 17 0x215343a221303210a3b8b3a8b375a27321532130321073a9a3b8b3a8b37521303210))).map Grid.toRows)
private def box22002_3_gram0_run32 : Option (Grid 12) := box22002_3_gram0_run32Rows.map Grid.ofRows
private theorem box22002_3_gram0_run32_eq : (box22002_3_gram0_run0.bind (run row22002Orientation.signs 17 0x215343a221303210a3b8b3a8b375a27321532130321073a9a3b8b3a8b37521303210)) = box22002_3_gram0_run32 := by decide +kernel

private theorem box22002_3_gram0_run : box22002_3_start.bind (run row22002Orientation.signs 49 0x215343a221303210a3b8b3a8b375a27321532130321073a9a3b8b3a8b3752130321073a9a3b8b3a8b3752153321073a9a3b8b3a8b3752130321073a9a3b8b3a82130321073b97320a3b8b3a870642153b3a9a3b8b3a8748554813251946021303210) = box22002_3_gram0_run32 :=
  run_from_eq row22002Orientation.signs 32 17 0x215343a221303210a3b8b3a8b375a27321532130321073a9a3b8b3a8b3752130321073a9a3b8b3a8b3752153321073a9a3b8b3a8b3752130321073a9a3b8b3a82130321073b97320a3b8b3a870642153b3a9a3b8b3a8748554813251946021303210 box22002_3_gram0_run0_eq (box22002_3_gram0_run32_eq)

private def box22002_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_3_gram0_run32 0 0 1 6 (-113944985933378) false).map Grid.toRows)
private def box22002_3_gram0_left : Option (Grid 12) := box22002_3_gram0_leftRows.map Grid.ofRows
private theorem box22002_3_gram0_left_eq : splitChild? row22002Orientation.signs box22002_3_gram0_run32 0 0 1 6 (-113944985933378) false = box22002_3_gram0_left := by decide +kernel

private def box22002_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_3_gram0_run32 0 0 1 6 (-113944985933378) true).map Grid.toRows)
private def box22002_3_gram0_right : Option (Grid 12) := box22002_3_gram0_rightRows.map Grid.ofRows
private theorem box22002_3_gram0_right_eq : splitChild? row22002Orientation.signs box22002_3_gram0_run32 0 0 1 6 (-113944985933378) true = box22002_3_gram0_right := by decide +kernel

private def box22002_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_3_gram0_left.bind (run row22002Orientation.signs 15 0xa23121303210a3b8a276b375a164a6932153a67263727362634121303210))).map Grid.toRows)
private def box22002_3_gram1_run0 : Option (Grid 12) := box22002_3_gram1_run0Rows.map Grid.ofRows
private theorem box22002_3_gram1_run0_eq : (box22002_3_gram0_left.bind (run row22002Orientation.signs 15 0xa23121303210a3b8a276b375a164a6932153a67263727362634121303210)) = box22002_3_gram1_run0 := by decide +kernel

private theorem box22002_3_gram1_run : box22002_3_gram0_left.bind (run row22002Orientation.signs 15 0xa23121303210a3b8a276b375a164a6932153a67263727362634121303210) = box22002_3_gram1_run0 :=
  box22002_3_gram1_run0_eq

def box22002_3_gram1 : Tree 12 := .close 15 0xa23121303210a3b8a276b375a164a6932153a67263727362634121303210
private theorem box22002_3_gram1_checked : box22002_3_gram1.checkToFrom row22002Orientation.signs (fun _ => false) box22002_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box22002_3_gram1_run (by decide +kernel)

private def box22002_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_3_gram0_right.bind (run row22002Orientation.signs 15 0x43a2a672a3b8b3a892a3a2732130321073a9a3b8b3a8b37573a9a3b8b3a8))).map Grid.toRows)
private def box22002_3_gram2_run0 : Option (Grid 12) := box22002_3_gram2_run0Rows.map Grid.ofRows
private theorem box22002_3_gram2_run0_eq : (box22002_3_gram0_right.bind (run row22002Orientation.signs 15 0x43a2a672a3b8b3a892a3a2732130321073a9a3b8b3a8b37573a9a3b8b3a8)) = box22002_3_gram2_run0 := by decide +kernel

private theorem box22002_3_gram2_run : box22002_3_gram0_right.bind (run row22002Orientation.signs 15 0x43a2a672a3b8b3a892a3a2732130321073a9a3b8b3a8b37573a9a3b8b3a8) = box22002_3_gram2_run0 :=
  box22002_3_gram2_run0_eq

private def box22002_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_3_gram2_run0 0 0 1 6 (-67545793703079) false).map Grid.toRows)
private def box22002_3_gram2_left : Option (Grid 12) := box22002_3_gram2_leftRows.map Grid.ofRows
private theorem box22002_3_gram2_left_eq : splitChild? row22002Orientation.signs box22002_3_gram2_run0 0 0 1 6 (-67545793703079) false = box22002_3_gram2_left := by decide +kernel

private def box22002_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_3_gram2_run0 0 0 1 6 (-67545793703079) true).map Grid.toRows)
private def box22002_3_gram2_right : Option (Grid 12) := box22002_3_gram2_rightRows.map Grid.ofRows
private theorem box22002_3_gram2_right_eq : splitChild? row22002Orientation.signs box22002_3_gram2_run0 0 0 1 6 (-67545793703079) true = box22002_3_gram2_right := by decide +kernel

private theorem box22002_3_gram3_run : box22002_3_gram2_left.bind (run row22002Orientation.signs 0 0x0) = box22002_3_gram2_left :=
  run_from_zero row22002Orientation.signs 0 box22002_3_gram2_left

private def box22002_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_3_gram2_left 0 0 1 2 (81964125018628) false).map Grid.toRows)
private def box22002_3_gram3_left : Option (Grid 12) := box22002_3_gram3_leftRows.map Grid.ofRows
private theorem box22002_3_gram3_left_eq : splitChild? row22002Orientation.signs box22002_3_gram2_left 0 0 1 2 (81964125018628) false = box22002_3_gram3_left := by decide +kernel

private def box22002_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_3_gram2_left 0 0 1 2 (81964125018628) true).map Grid.toRows)
private def box22002_3_gram3_right : Option (Grid 12) := box22002_3_gram3_rightRows.map Grid.ofRows
private theorem box22002_3_gram3_right_eq : splitChild? row22002Orientation.signs box22002_3_gram2_left 0 0 1 2 (81964125018628) true = box22002_3_gram3_right := by decide +kernel

private def box22002_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_3_gram3_left.bind (run row22002Orientation.signs 4 0xa432324142314321))).map Grid.toRows)
private def box22002_3_gram4_run0 : Option (Grid 12) := box22002_3_gram4_run0Rows.map Grid.ofRows
private theorem box22002_3_gram4_run0_eq : (box22002_3_gram3_left.bind (run row22002Orientation.signs 4 0xa432324142314321)) = box22002_3_gram4_run0 := by decide +kernel

private theorem box22002_3_gram4_run : box22002_3_gram3_left.bind (run row22002Orientation.signs 4 0xa432324142314321) = box22002_3_gram4_run0 :=
  box22002_3_gram4_run0_eq

def box22002_3_gram4 : Tree 12 := .close 4 0xa432324142314321
private theorem box22002_3_gram4_checked : box22002_3_gram4.checkToFrom row22002Orientation.signs (fun _ => false) box22002_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box22002_3_gram4_run (by decide +kernel)

private def box22002_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_3_gram3_right.bind (run row22002Orientation.signs 7 0xa24343a242515431432121303210))).map Grid.toRows)
private def box22002_3_gram5_run0 : Option (Grid 12) := box22002_3_gram5_run0Rows.map Grid.ofRows
private theorem box22002_3_gram5_run0_eq : (box22002_3_gram3_right.bind (run row22002Orientation.signs 7 0xa24343a242515431432121303210)) = box22002_3_gram5_run0 := by decide +kernel

private theorem box22002_3_gram5_run : box22002_3_gram3_right.bind (run row22002Orientation.signs 7 0xa24343a242515431432121303210) = box22002_3_gram5_run0 :=
  box22002_3_gram5_run0_eq

def box22002_3_gram5 : Tree 12 := .close 7 0xa24343a242515431432121303210
private theorem box22002_3_gram5_checked : box22002_3_gram5.checkToFrom row22002Orientation.signs (fun _ => false) box22002_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box22002_3_gram5_run (by decide +kernel)

def box22002_3_gram3 : Tree 12 := .split 0 0x0 1 2 (81964125018628) box22002_3_gram4 box22002_3_gram5
private theorem box22002_3_gram3_checked : box22002_3_gram3.checkToFrom row22002Orientation.signs (fun _ => false) box22002_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box22002_3_gram3_run box22002_3_gram3_left_eq box22002_3_gram3_right_eq box22002_3_gram4_checked box22002_3_gram5_checked

private def box22002_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_3_gram2_right.bind (run row22002Orientation.signs 14 0x32a7a253736232102196a5b392a3a53232102196a2769164a6936310))).map Grid.toRows)
private def box22002_3_gram6_run0 : Option (Grid 12) := box22002_3_gram6_run0Rows.map Grid.ofRows
private theorem box22002_3_gram6_run0_eq : (box22002_3_gram2_right.bind (run row22002Orientation.signs 14 0x32a7a253736232102196a5b392a3a53232102196a2769164a6936310)) = box22002_3_gram6_run0 := by decide +kernel

private theorem box22002_3_gram6_run : box22002_3_gram2_right.bind (run row22002Orientation.signs 14 0x32a7a253736232102196a5b392a3a53232102196a2769164a6936310) = box22002_3_gram6_run0 :=
  box22002_3_gram6_run0_eq

def box22002_3_gram6 : Tree 12 := .close 14 0x32a7a253736232102196a5b392a3a53232102196a2769164a6936310
private theorem box22002_3_gram6_checked : box22002_3_gram6.checkToFrom row22002Orientation.signs (fun _ => false) box22002_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box22002_3_gram6_run (by decide +kernel)

def box22002_3_gram2 : Tree 12 := .split 15 0x43a2a672a3b8b3a892a3a2732130321073a9a3b8b3a8b37573a9a3b8b3a8 1 6 (-67545793703079) box22002_3_gram3 box22002_3_gram6
private theorem box22002_3_gram2_checked : box22002_3_gram2.checkToFrom row22002Orientation.signs (fun _ => false) box22002_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box22002_3_gram2_run box22002_3_gram2_left_eq box22002_3_gram2_right_eq box22002_3_gram3_checked box22002_3_gram6_checked

def box22002_3_gram0 : Tree 12 := .split 49 0x215343a221303210a3b8b3a8b375a27321532130321073a9a3b8b3a8b3752130321073a9a3b8b3a8b3752153321073a9a3b8b3a8b3752130321073a9a3b8b3a82130321073b97320a3b8b3a870642153b3a9a3b8b3a8748554813251946021303210 1 6 (-113944985933378) box22002_3_gram1 box22002_3_gram2
private theorem box22002_3_gram0_checked : box22002_3_gram0.checkToFrom row22002Orientation.signs (fun _ => false) box22002_3_start = true :=
  Tree.checkToFrom_split_eq box22002_3_gram0_run box22002_3_gram0_left_eq box22002_3_gram0_right_eq box22002_3_gram1_checked box22002_3_gram2_checked

def box22002_3 : CoherenceTree 12 := .box box22002_3_gram0

theorem box22002_3_checked : box22002_3.withAngles row22002Pattern row22002Orientation.signs row22002Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22002Pattern) (s := row22002Orientation.signs) (cuts := row22002Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box22002_3_gram0)
    box22002_3_start_eq box22002_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
