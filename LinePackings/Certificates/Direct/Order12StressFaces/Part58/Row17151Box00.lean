module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17151Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17151Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17151 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17151_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17151Pattern row17151Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box17151_0_start : Option (Grid 12) := box17151_0_startRows.map Grid.ofRows
private theorem box17151_0_start_eq : (some (angleStart row17151Pattern row17151Cuts (203787883138514, 205265626766245))) = box17151_0_start := by decide +kernel

private def box17151_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_0_start.bind (run row17151Orientation.signs 3 0x82b694757690))).map Grid.toRows)
private def box17151_0_gram0_run0 : Option (Grid 12) := box17151_0_gram0_run0Rows.map Grid.ofRows
private theorem box17151_0_gram0_run0_eq : (box17151_0_start.bind (run row17151Orientation.signs 3 0x82b694757690)) = box17151_0_gram0_run0 := by decide +kernel

private theorem box17151_0_gram0_run : box17151_0_start.bind (run row17151Orientation.signs 3 0x82b694757690) = box17151_0_gram0_run0 :=
  box17151_0_gram0_run0_eq

private def box17151_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17151Orientation.signs box17151_0_gram0_run0 0 0 2 9 (-111874855692866) false).map Grid.toRows)
private def box17151_0_gram0_left : Option (Grid 12) := box17151_0_gram0_leftRows.map Grid.ofRows
private theorem box17151_0_gram0_left_eq : splitChild? row17151Orientation.signs box17151_0_gram0_run0 0 0 2 9 (-111874855692866) false = box17151_0_gram0_left := by decide +kernel

private def box17151_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17151Orientation.signs box17151_0_gram0_run0 0 0 2 9 (-111874855692866) true).map Grid.toRows)
private def box17151_0_gram0_right : Option (Grid 12) := box17151_0_gram0_rightRows.map Grid.ofRows
private theorem box17151_0_gram0_right_eq : splitChild? row17151Orientation.signs box17151_0_gram0_run0 0 0 2 9 (-111874855692866) true = box17151_0_gram0_right := by decide +kernel

private def box17151_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_0_gram0_left.bind (run row17151Orientation.signs 1 0x3290))).map Grid.toRows)
private def box17151_0_gram1_run0 : Option (Grid 12) := box17151_0_gram1_run0Rows.map Grid.ofRows
private theorem box17151_0_gram1_run0_eq : (box17151_0_gram0_left.bind (run row17151Orientation.signs 1 0x3290)) = box17151_0_gram1_run0 := by decide +kernel

private theorem box17151_0_gram1_run : box17151_0_gram0_left.bind (run row17151Orientation.signs 1 0x3290) = box17151_0_gram1_run0 :=
  box17151_0_gram1_run0_eq

private def box17151_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17151Orientation.signs box17151_0_gram1_run0 0 0 2 3 (78490371354577) false).map Grid.toRows)
private def box17151_0_gram1_left : Option (Grid 12) := box17151_0_gram1_leftRows.map Grid.ofRows
private theorem box17151_0_gram1_left_eq : splitChild? row17151Orientation.signs box17151_0_gram1_run0 0 0 2 3 (78490371354577) false = box17151_0_gram1_left := by decide +kernel

private def box17151_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17151Orientation.signs box17151_0_gram1_run0 0 0 2 3 (78490371354577) true).map Grid.toRows)
private def box17151_0_gram1_right : Option (Grid 12) := box17151_0_gram1_rightRows.map Grid.ofRows
private theorem box17151_0_gram1_right_eq : splitChild? row17151Orientation.signs box17151_0_gram1_run0 0 0 2 3 (78490371354577) true = box17151_0_gram1_right := by decide +kernel

private def box17151_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_0_gram1_left.bind (run row17151Orientation.signs 25 0x431040a9a0977096947676a47490946074a974a676a4a04140319460431074a6a072403143b270924310b253a28140212130))).map Grid.toRows)
private def box17151_0_gram2_run0 : Option (Grid 12) := box17151_0_gram2_run0Rows.map Grid.ofRows
private theorem box17151_0_gram2_run0_eq : (box17151_0_gram1_left.bind (run row17151Orientation.signs 25 0x431040a9a0977096947676a47490946074a974a676a4a04140319460431074a6a072403143b270924310b253a28140212130)) = box17151_0_gram2_run0 := by decide +kernel

private theorem box17151_0_gram2_run : box17151_0_gram1_left.bind (run row17151Orientation.signs 25 0x431040a9a0977096947676a47490946074a974a676a4a04140319460431074a6a072403143b270924310b253a28140212130) = box17151_0_gram2_run0 :=
  box17151_0_gram2_run0_eq

def box17151_0_gram2 : Tree 12 := .close 25 0x431040a9a0977096947676a47490946074a974a676a4a04140319460431074a6a072403143b270924310b253a28140212130
private theorem box17151_0_gram2_checked : box17151_0_gram2.checkToFrom row17151Orientation.signs (fun _ => false) box17151_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box17151_0_gram2_run (by decide +kernel)

private def box17151_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_0_gram1_right.bind (run row17151Orientation.signs 14 0x903232a1a281a341432121303210a387a28742867392a82184212130))).map Grid.toRows)
private def box17151_0_gram3_run0 : Option (Grid 12) := box17151_0_gram3_run0Rows.map Grid.ofRows
private theorem box17151_0_gram3_run0_eq : (box17151_0_gram1_right.bind (run row17151Orientation.signs 14 0x903232a1a281a341432121303210a387a28742867392a82184212130)) = box17151_0_gram3_run0 := by decide +kernel

private theorem box17151_0_gram3_run : box17151_0_gram1_right.bind (run row17151Orientation.signs 14 0x903232a1a281a341432121303210a387a28742867392a82184212130) = box17151_0_gram3_run0 :=
  box17151_0_gram3_run0_eq

def box17151_0_gram3 : Tree 12 := .close 14 0x903232a1a281a341432121303210a387a28742867392a82184212130
private theorem box17151_0_gram3_checked : box17151_0_gram3.checkToFrom row17151Orientation.signs (fun _ => false) box17151_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box17151_0_gram3_run (by decide +kernel)

def box17151_0_gram1 : Tree 12 := .split 1 0x3290 2 3 (78490371354577) box17151_0_gram2 box17151_0_gram3
private theorem box17151_0_gram1_checked : box17151_0_gram1.checkToFrom row17151Orientation.signs (fun _ => false) box17151_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box17151_0_gram1_run box17151_0_gram1_left_eq box17151_0_gram1_right_eq box17151_0_gram2_checked box17151_0_gram3_checked

private def box17151_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_0_gram0_right.bind (run row17151Orientation.signs 11 0x74a676a474a676a474a676a474a676a474a676a474a6))).map Grid.toRows)
private def box17151_0_gram4_run0 : Option (Grid 12) := box17151_0_gram4_run0Rows.map Grid.ofRows
private theorem box17151_0_gram4_run0_eq : (box17151_0_gram0_right.bind (run row17151Orientation.signs 11 0x74a676a474a676a474a676a474a676a474a676a474a6)) = box17151_0_gram4_run0 := by decide +kernel

private theorem box17151_0_gram4_run : box17151_0_gram0_right.bind (run row17151Orientation.signs 11 0x74a676a474a676a474a676a474a676a474a676a474a6) = box17151_0_gram4_run0 :=
  box17151_0_gram4_run0_eq

private def box17151_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17151Orientation.signs box17151_0_gram4_run0 0 0 2 3 (80383243603068) false).map Grid.toRows)
private def box17151_0_gram4_left : Option (Grid 12) := box17151_0_gram4_leftRows.map Grid.ofRows
private theorem box17151_0_gram4_left_eq : splitChild? row17151Orientation.signs box17151_0_gram4_run0 0 0 2 3 (80383243603068) false = box17151_0_gram4_left := by decide +kernel

private def box17151_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17151Orientation.signs box17151_0_gram4_run0 0 0 2 3 (80383243603068) true).map Grid.toRows)
private def box17151_0_gram4_right : Option (Grid 12) := box17151_0_gram4_rightRows.map Grid.ofRows
private theorem box17151_0_gram4_right_eq : splitChild? row17151Orientation.signs box17151_0_gram4_run0 0 0 2 3 (80383243603068) true = box17151_0_gram4_right := by decide +kernel

private def box17151_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_0_gram4_left.bind (run row17151Orientation.signs 32 0x7240742074a970a990a7a09742867094a0644092a07290428432a04140319460431074a97094409240319460431074a676a4403174a676a443b294627690431074a676a49283b2537032a28140212130))).map Grid.toRows)
private def box17151_0_gram5_run0 : Option (Grid 12) := box17151_0_gram5_run0Rows.map Grid.ofRows
private theorem box17151_0_gram5_run0_eq : (box17151_0_gram4_left.bind (run row17151Orientation.signs 32 0x7240742074a970a990a7a09742867094a0644092a07290428432a04140319460431074a97094409240319460431074a676a4403174a676a443b294627690431074a676a49283b2537032a28140212130)) = box17151_0_gram5_run0 := by decide +kernel

private def box17151_0_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_0_gram5_run0.bind (run row17151Orientation.signs 8 0x7240742074a970a990a7a09742867094))).map Grid.toRows)
private def box17151_0_gram5_run32 : Option (Grid 12) := box17151_0_gram5_run32Rows.map Grid.ofRows
private theorem box17151_0_gram5_run32_eq : (box17151_0_gram5_run0.bind (run row17151Orientation.signs 8 0x7240742074a970a990a7a09742867094)) = box17151_0_gram5_run32 := by decide +kernel

private theorem box17151_0_gram5_run : box17151_0_gram4_left.bind (run row17151Orientation.signs 40 0x7240742074a970a990a7a09742867094a0644092a07290428432a04140319460431074a97094409240319460431074a676a4403174a676a443b294627690431074a676a49283b2537032a28140212130) = box17151_0_gram5_run32 :=
  run_from_eq row17151Orientation.signs 32 8 0x7240742074a970a990a7a09742867094a0644092a07290428432a04140319460431074a97094409240319460431074a676a4403174a676a443b294627690431074a676a49283b2537032a28140212130 box17151_0_gram5_run0_eq (box17151_0_gram5_run32_eq)

def box17151_0_gram5 : Tree 12 := .close 40 0x7240742074a970a990a7a09742867094a0644092a07290428432a04140319460431074a97094409240319460431074a676a4403174a676a443b294627690431074a676a49283b2537032a28140212130
private theorem box17151_0_gram5_checked : box17151_0_gram5.checkToFrom row17151Orientation.signs (fun _ => false) box17151_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box17151_0_gram5_run (by decide +kernel)

private def box17151_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_0_gram4_right.bind (run row17151Orientation.signs 17 0xa372a3427342a281a341a8214321213043103210a297a2874286a821842140212130))).map Grid.toRows)
private def box17151_0_gram6_run0 : Option (Grid 12) := box17151_0_gram6_run0Rows.map Grid.ofRows
private theorem box17151_0_gram6_run0_eq : (box17151_0_gram4_right.bind (run row17151Orientation.signs 17 0xa372a3427342a281a341a8214321213043103210a297a2874286a821842140212130)) = box17151_0_gram6_run0 := by decide +kernel

private theorem box17151_0_gram6_run : box17151_0_gram4_right.bind (run row17151Orientation.signs 17 0xa372a3427342a281a341a8214321213043103210a297a2874286a821842140212130) = box17151_0_gram6_run0 :=
  box17151_0_gram6_run0_eq

def box17151_0_gram6 : Tree 12 := .close 17 0xa372a3427342a281a341a8214321213043103210a297a2874286a821842140212130
private theorem box17151_0_gram6_checked : box17151_0_gram6.checkToFrom row17151Orientation.signs (fun _ => false) box17151_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box17151_0_gram6_run (by decide +kernel)

def box17151_0_gram4 : Tree 12 := .split 11 0x74a676a474a676a474a676a474a676a474a676a474a6 2 3 (80383243603068) box17151_0_gram5 box17151_0_gram6
private theorem box17151_0_gram4_checked : box17151_0_gram4.checkToFrom row17151Orientation.signs (fun _ => false) box17151_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box17151_0_gram4_run box17151_0_gram4_left_eq box17151_0_gram4_right_eq box17151_0_gram5_checked box17151_0_gram6_checked

def box17151_0_gram0 : Tree 12 := .split 3 0x82b694757690 2 9 (-111874855692866) box17151_0_gram1 box17151_0_gram4
private theorem box17151_0_gram0_checked : box17151_0_gram0.checkToFrom row17151Orientation.signs (fun _ => false) box17151_0_start = true :=
  Tree.checkToFrom_split_eq box17151_0_gram0_run box17151_0_gram0_left_eq box17151_0_gram0_right_eq box17151_0_gram1_checked box17151_0_gram4_checked

def box17151_0 : CoherenceTree 12 := .box box17151_0_gram0

theorem box17151_0_checked : box17151_0.withAngles row17151Pattern row17151Orientation.signs row17151Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17151Pattern) (s := row17151Orientation.signs) (cuts := row17151Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box17151_0_gram0)
    box17151_0_start_eq box17151_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
