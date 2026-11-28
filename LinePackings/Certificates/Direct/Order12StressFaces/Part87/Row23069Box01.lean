module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23069Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23069Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23069 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23069_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23069Pattern row23069Cuts (205265626766245, 206004498580110)))).map Grid.toRows)
private def box23069_1_start : Option (Grid 12) := box23069_1_startRows.map Grid.ofRows
private theorem box23069_1_start_eq : (some (angleStart row23069Pattern row23069Cuts (205265626766245, 206004498580110))) = box23069_1_start := by decide +kernel

private def box23069_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_1_start.bind (run row23069Orientation.signs 32 0x74852153546242312130321042a7437587a3b083b973a273215321303210a3b8b3a8215354624231654021303210a3b8b3a842a77485a27321538051502121303210a3b8b3a87185437587a3215321303210a3b8b3a895b742a6b375a3757183987387537453215354814390327021303210))).map Grid.toRows)
private def box23069_1_gram0_run0 : Option (Grid 12) := box23069_1_gram0_run0Rows.map Grid.ofRows
private theorem box23069_1_gram0_run0_eq : (box23069_1_start.bind (run row23069Orientation.signs 32 0x74852153546242312130321042a7437587a3b083b973a273215321303210a3b8b3a8215354624231654021303210a3b8b3a842a77485a27321538051502121303210a3b8b3a87185437587a3215321303210a3b8b3a895b742a6b375a3757183987387537453215354814390327021303210)) = box23069_1_gram0_run0 := by decide +kernel

private def box23069_1_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_1_gram0_run0.bind (run row23069Orientation.signs 25 0x74852153546242312130321042a7437587a3b083b973a273215321303210a3b8b3a8215354624231654021303210a3b8b3a8))).map Grid.toRows)
private def box23069_1_gram0_run32 : Option (Grid 12) := box23069_1_gram0_run32Rows.map Grid.ofRows
private theorem box23069_1_gram0_run32_eq : (box23069_1_gram0_run0.bind (run row23069Orientation.signs 25 0x74852153546242312130321042a7437587a3b083b973a273215321303210a3b8b3a8215354624231654021303210a3b8b3a8)) = box23069_1_gram0_run32 := by decide +kernel

private theorem box23069_1_gram0_run : box23069_1_start.bind (run row23069Orientation.signs 57 0x74852153546242312130321042a7437587a3b083b973a273215321303210a3b8b3a8215354624231654021303210a3b8b3a842a77485a27321538051502121303210a3b8b3a87185437587a3215321303210a3b8b3a895b742a6b375a3757183987387537453215354814390327021303210) = box23069_1_gram0_run32 :=
  run_from_eq row23069Orientation.signs 32 25 0x74852153546242312130321042a7437587a3b083b973a273215321303210a3b8b3a8215354624231654021303210a3b8b3a842a77485a27321538051502121303210a3b8b3a87185437587a3215321303210a3b8b3a895b742a6b375a3757183987387537453215354814390327021303210 box23069_1_gram0_run0_eq (box23069_1_gram0_run32_eq)

private def box23069_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_1_gram0_run32 0 0 8 9 (106713233717710) false).map Grid.toRows)
private def box23069_1_gram0_left : Option (Grid 12) := box23069_1_gram0_leftRows.map Grid.ofRows
private theorem box23069_1_gram0_left_eq : splitChild? row23069Orientation.signs box23069_1_gram0_run32 0 0 8 9 (106713233717710) false = box23069_1_gram0_left := by decide +kernel

private def box23069_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_1_gram0_run32 0 0 8 9 (106713233717710) true).map Grid.toRows)
private def box23069_1_gram0_right : Option (Grid 12) := box23069_1_gram0_rightRows.map Grid.ofRows
private theorem box23069_1_gram0_right_eq : splitChild? row23069Orientation.signs box23069_1_gram0_run32 0 0 8 9 (106713233717710) true = box23069_1_gram0_right := by decide +kernel

private def box23069_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_1_gram0_left.bind (run row23069Orientation.signs 22 0x71a4a164a1736152713232717321213071203210217370327031213032107194918491832153713221303210))).map Grid.toRows)
private def box23069_1_gram1_run0 : Option (Grid 12) := box23069_1_gram1_run0Rows.map Grid.ofRows
private theorem box23069_1_gram1_run0_eq : (box23069_1_gram0_left.bind (run row23069Orientation.signs 22 0x71a4a164a1736152713232717321213071203210217370327031213032107194918491832153713221303210)) = box23069_1_gram1_run0 := by decide +kernel

private theorem box23069_1_gram1_run : box23069_1_gram0_left.bind (run row23069Orientation.signs 22 0x71a4a164a1736152713232717321213071203210217370327031213032107194918491832153713221303210) = box23069_1_gram1_run0 :=
  box23069_1_gram1_run0_eq

def box23069_1_gram1 : Tree 12 := .close 22 0x71a4a164a1736152713232717321213071203210217370327031213032107194918491832153713221303210
private theorem box23069_1_gram1_checked : box23069_1_gram1.checkToFrom row23069Orientation.signs (fun _ => false) box23069_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box23069_1_gram1_run (by decide +kernel)

private def box23069_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_1_gram0_right.bind (run row23069Orientation.signs 16 0xb9858593985395b6b960b0757094b0a370325021a064a0736490b98395839083))).map Grid.toRows)
private def box23069_1_gram2_run0 : Option (Grid 12) := box23069_1_gram2_run0Rows.map Grid.ofRows
private theorem box23069_1_gram2_run0_eq : (box23069_1_gram0_right.bind (run row23069Orientation.signs 16 0xb9858593985395b6b960b0757094b0a370325021a064a0736490b98395839083)) = box23069_1_gram2_run0 := by decide +kernel

private theorem box23069_1_gram2_run : box23069_1_gram0_right.bind (run row23069Orientation.signs 16 0xb9858593985395b6b960b0757094b0a370325021a064a0736490b98395839083) = box23069_1_gram2_run0 :=
  box23069_1_gram2_run0_eq

def box23069_1_gram2 : Tree 12 := .close 16 0xb9858593985395b6b960b0757094b0a370325021a064a0736490b98395839083
private theorem box23069_1_gram2_checked : box23069_1_gram2.checkToFrom row23069Orientation.signs (fun _ => false) box23069_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box23069_1_gram2_run (by decide +kernel)

def box23069_1_gram0 : Tree 12 := .split 57 0x74852153546242312130321042a7437587a3b083b973a273215321303210a3b8b3a8215354624231654021303210a3b8b3a842a77485a27321538051502121303210a3b8b3a87185437587a3215321303210a3b8b3a895b742a6b375a3757183987387537453215354814390327021303210 8 9 (106713233717710) box23069_1_gram1 box23069_1_gram2
private theorem box23069_1_gram0_checked : box23069_1_gram0.checkToFrom row23069Orientation.signs (fun _ => false) box23069_1_start = true :=
  Tree.checkToFrom_split_eq box23069_1_gram0_run box23069_1_gram0_left_eq box23069_1_gram0_right_eq box23069_1_gram1_checked box23069_1_gram2_checked

def box23069_1 : CoherenceTree 12 := .box box23069_1_gram0

theorem box23069_1_checked : box23069_1.withAngles row23069Pattern row23069Orientation.signs row23069Cuts
    (fun _ _ => false) (205265626766245, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23069Pattern) (s := row23069Orientation.signs) (cuts := row23069Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206004498580110)) (t := box23069_1_gram0)
    box23069_1_start_eq box23069_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
