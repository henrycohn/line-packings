module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21981 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21981_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21981Pattern row21981Cuts (205265626766245, 206004498580110)))).map Grid.toRows)
private def box21981_1_start : Option (Grid 12) := box21981_1_startRows.map Grid.ofRows
private theorem box21981_1_start_eq : (some (angleStart row21981Pattern row21981Cuts (205265626766245, 206004498580110))) = box21981_1_start := by decide +kernel

private def box21981_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_1_start.bind (run row21981Orientation.signs 16 0x21303210706421532130742032102153321095b77064a9537490946021303210))).map Grid.toRows)
private def box21981_1_gram0_run0 : Option (Grid 12) := box21981_1_gram0_run0Rows.map Grid.ofRows
private theorem box21981_1_gram0_run0_eq : (box21981_1_start.bind (run row21981Orientation.signs 16 0x21303210706421532130742032102153321095b77064a9537490946021303210)) = box21981_1_gram0_run0 := by decide +kernel

private theorem box21981_1_gram0_run : box21981_1_start.bind (run row21981Orientation.signs 16 0x21303210706421532130742032102153321095b77064a9537490946021303210) = box21981_1_gram0_run0 :=
  box21981_1_gram0_run0_eq

private def box21981_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_1_gram0_run0 0 0 0 7 (150380722165706) false).map Grid.toRows)
private def box21981_1_gram0_left : Option (Grid 12) := box21981_1_gram0_leftRows.map Grid.ofRows
private theorem box21981_1_gram0_left_eq : splitChild? row21981Orientation.signs box21981_1_gram0_run0 0 0 0 7 (150380722165706) false = box21981_1_gram0_left := by decide +kernel

private def box21981_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_1_gram0_run0 0 0 0 7 (150380722165706) true).map Grid.toRows)
private def box21981_1_gram0_right : Option (Grid 12) := box21981_1_gram0_rightRows.map Grid.ofRows
private theorem box21981_1_gram0_right_eq : splitChild? row21981Orientation.signs box21981_1_gram0_run0 0 0 0 7 (150380722165706) true = box21981_1_gram0_right := by decide +kernel

private def box21981_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_1_gram0_left.bind (run row21981Orientation.signs 32 0xa096a9b590a4a094a06495a3a06294a0a6909460a940a640a9b595a36072a062a690a9404076a9b5706495a3ba936072a0429460a94042764076a9b5706495a36072a04294607460a94042764076a9b5ba85b37570646072a0428571735195709460746071204276407671a4706421536072a132a7607460a640213032104076706421536072a042a05150974276407670646072a132746074203210))).map Grid.toRows)
private def box21981_1_gram1_run0 : Option (Grid 12) := box21981_1_gram1_run0Rows.map Grid.ofRows
private theorem box21981_1_gram1_run0_eq : (box21981_1_gram0_left.bind (run row21981Orientation.signs 32 0xa096a9b590a4a094a06495a3a06294a0a6909460a940a640a9b595a36072a062a690a9404076a9b5706495a3ba936072a0429460a94042764076a9b5706495a36072a04294607460a94042764076a9b5ba85b37570646072a0428571735195709460746071204276407671a4706421536072a132a7607460a640213032104076706421536072a042a05150974276407670646072a132746074203210)) = box21981_1_gram1_run0 := by decide +kernel

private def box21981_1_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_1_gram1_run0.bind (run row21981Orientation.signs 32 0xa096a9b590a4a094a06495a3a06294a0a6909460a940a640a9b595a36072a062a690a9404076a9b5706495a3ba936072a0429460a94042764076a9b5706495a36072a04294607460a94042764076a9b5ba85b37570646072a0428571))).map Grid.toRows)
private def box21981_1_gram1_run32 : Option (Grid 12) := box21981_1_gram1_run32Rows.map Grid.ofRows
private theorem box21981_1_gram1_run32_eq : (box21981_1_gram1_run0.bind (run row21981Orientation.signs 32 0xa096a9b590a4a094a06495a3a06294a0a6909460a940a640a9b595a36072a062a690a9404076a9b5706495a3ba936072a0429460a94042764076a9b5706495a36072a04294607460a94042764076a9b5ba85b37570646072a0428571)) = box21981_1_gram1_run32 := by decide +kernel

private def box21981_1_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_1_gram1_run32.bind (run row21981Orientation.signs 14 0xa096a9b590a4a094a06495a3a06294a0a6909460a940a640a9b595a3))).map Grid.toRows)
private def box21981_1_gram1_run64 : Option (Grid 12) := box21981_1_gram1_run64Rows.map Grid.ofRows
private theorem box21981_1_gram1_run64_eq : (box21981_1_gram1_run32.bind (run row21981Orientation.signs 14 0xa096a9b590a4a094a06495a3a06294a0a6909460a940a640a9b595a3)) = box21981_1_gram1_run64 := by decide +kernel

private theorem box21981_1_gram1_run : box21981_1_gram0_left.bind (run row21981Orientation.signs 78 0xa096a9b590a4a094a06495a3a06294a0a6909460a940a640a9b595a36072a062a690a9404076a9b5706495a3ba936072a0429460a94042764076a9b5706495a36072a04294607460a94042764076a9b5ba85b37570646072a0428571735195709460746071204276407671a4706421536072a132a7607460a640213032104076706421536072a042a05150974276407670646072a132746074203210) = box21981_1_gram1_run64 :=
  run_from_eq row21981Orientation.signs 32 46 0xa096a9b590a4a094a06495a3a06294a0a6909460a940a640a9b595a36072a062a690a9404076a9b5706495a3ba936072a0429460a94042764076a9b5706495a36072a04294607460a94042764076a9b5ba85b37570646072a0428571735195709460746071204276407671a4706421536072a132a7607460a640213032104076706421536072a042a05150974276407670646072a132746074203210 box21981_1_gram1_run0_eq (run_from_eq row21981Orientation.signs 32 14 0xa096a9b590a4a094a06495a3a06294a0a6909460a940a640a9b595a36072a062a690a9404076a9b5706495a3ba936072a0429460a94042764076a9b5706495a36072a04294607460a94042764076a9b5ba85b37570646072a0428571 box21981_1_gram1_run32_eq (box21981_1_gram1_run64_eq))

def box21981_1_gram1 : Tree 12 := .close 78 0xa096a9b590a4a094a06495a3a06294a0a6909460a940a640a9b595a36072a062a690a9404076a9b5706495a3ba936072a0429460a94042764076a9b5706495a36072a04294607460a94042764076a9b5ba85b37570646072a0428571735195709460746071204276407671a4706421536072a132a7607460a640213032104076706421536072a042a05150974276407670646072a132746074203210
private theorem box21981_1_gram1_checked : box21981_1_gram1.checkToFrom row21981Orientation.signs (fun _ => false) box21981_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box21981_1_gram1_run (by decide +kernel)

private theorem box21981_1_gram2_run : box21981_1_gram0_right.bind (run row21981Orientation.signs 0 0x0) = box21981_1_gram0_right :=
  run_from_zero row21981Orientation.signs 0 box21981_1_gram0_right

private def box21981_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_1_gram0_right 0 0 1 2 (80442499652967) false).map Grid.toRows)
private def box21981_1_gram2_left : Option (Grid 12) := box21981_1_gram2_leftRows.map Grid.ofRows
private theorem box21981_1_gram2_left_eq : splitChild? row21981Orientation.signs box21981_1_gram0_right 0 0 1 2 (80442499652967) false = box21981_1_gram2_left := by decide +kernel

private def box21981_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_1_gram0_right 0 0 1 2 (80442499652967) true).map Grid.toRows)
private def box21981_1_gram2_right : Option (Grid 12) := box21981_1_gram2_rightRows.map Grid.ofRows
private theorem box21981_1_gram2_right_eq : splitChild? row21981Orientation.signs box21981_1_gram0_right 0 0 1 2 (80442499652967) true = box21981_1_gram2_right := by decide +kernel

private def box21981_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_1_gram2_left.bind (run row21981Orientation.signs 8 0xa231321021a5a243a142a13232514321))).map Grid.toRows)
private def box21981_1_gram3_run0 : Option (Grid 12) := box21981_1_gram3_run0Rows.map Grid.ofRows
private theorem box21981_1_gram3_run0_eq : (box21981_1_gram2_left.bind (run row21981Orientation.signs 8 0xa231321021a5a243a142a13232514321)) = box21981_1_gram3_run0 := by decide +kernel

private theorem box21981_1_gram3_run : box21981_1_gram2_left.bind (run row21981Orientation.signs 8 0xa231321021a5a243a142a13232514321) = box21981_1_gram3_run0 :=
  box21981_1_gram3_run0_eq

def box21981_1_gram3 : Tree 12 := .close 8 0xa231321021a5a243a142a13232514321
private theorem box21981_1_gram3_checked : box21981_1_gram3.checkToFrom row21981Orientation.signs (fun _ => false) box21981_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box21981_1_gram3_run (by decide +kernel)

private def box21981_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_1_gram2_right.bind (run row21981Orientation.signs 32 0x40a9a096a9b59543904343a2a0429431a9609460a640321091b7b1a554a3a043904343a2a0514031ba214321502121307120321043a2a1425432a13221303210))).map Grid.toRows)
private def box21981_1_gram4_run0 : Option (Grid 12) := box21981_1_gram4_run0Rows.map Grid.ofRows
private theorem box21981_1_gram4_run0_eq : (box21981_1_gram2_right.bind (run row21981Orientation.signs 32 0x40a9a096a9b59543904343a2a0429431a9609460a640321091b7b1a554a3a043904343a2a0514031ba214321502121307120321043a2a1425432a13221303210)) = box21981_1_gram4_run0 := by decide +kernel

private theorem box21981_1_gram4_run : box21981_1_gram2_right.bind (run row21981Orientation.signs 32 0x40a9a096a9b59543904343a2a0429431a9609460a640321091b7b1a554a3a043904343a2a0514031ba214321502121307120321043a2a1425432a13221303210) = box21981_1_gram4_run0 :=
  box21981_1_gram4_run0_eq

def box21981_1_gram4 : Tree 12 := .close 32 0x40a9a096a9b59543904343a2a0429431a9609460a640321091b7b1a554a3a043904343a2a0514031ba214321502121307120321043a2a1425432a13221303210
private theorem box21981_1_gram4_checked : box21981_1_gram4.checkToFrom row21981Orientation.signs (fun _ => false) box21981_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box21981_1_gram4_run (by decide +kernel)

def box21981_1_gram2 : Tree 12 := .split 0 0x0 1 2 (80442499652967) box21981_1_gram3 box21981_1_gram4
private theorem box21981_1_gram2_checked : box21981_1_gram2.checkToFrom row21981Orientation.signs (fun _ => false) box21981_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box21981_1_gram2_run box21981_1_gram2_left_eq box21981_1_gram2_right_eq box21981_1_gram3_checked box21981_1_gram4_checked

def box21981_1_gram0 : Tree 12 := .split 16 0x21303210706421532130742032102153321095b77064a9537490946021303210 0 7 (150380722165706) box21981_1_gram1 box21981_1_gram2
private theorem box21981_1_gram0_checked : box21981_1_gram0.checkToFrom row21981Orientation.signs (fun _ => false) box21981_1_start = true :=
  Tree.checkToFrom_split_eq box21981_1_gram0_run box21981_1_gram0_left_eq box21981_1_gram0_right_eq box21981_1_gram1_checked box21981_1_gram2_checked

def box21981_1 : CoherenceTree 12 := .box box21981_1_gram0

theorem box21981_1_checked : box21981_1.withAngles row21981Pattern row21981Orientation.signs row21981Cuts
    (fun _ _ => false) (205265626766245, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21981Pattern) (s := row21981Orientation.signs) (cuts := row21981Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206004498580110)) (t := box21981_1_gram0)
    box21981_1_start_eq box21981_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
