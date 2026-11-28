module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14472Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14472Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14472 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14472_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14472Pattern row14472Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box14472_6_start : Option (Grid 12) := box14472_6_startRows.map Grid.ofRows
private theorem box14472_6_start_eq : (some (angleStart row14472Pattern row14472Cuts (207112806300908, 207482242207841))) = box14472_6_start := by decide +kernel

private def box14472_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_6_start.bind (run row14472Orientation.signs 10 0x21303210b097b04121303210b197a09321303210))).map Grid.toRows)
private def box14472_6_gram0_run0 : Option (Grid 12) := box14472_6_gram0_run0Rows.map Grid.ofRows
private theorem box14472_6_gram0_run0_eq : (box14472_6_start.bind (run row14472Orientation.signs 10 0x21303210b097b04121303210b197a09321303210)) = box14472_6_gram0_run0 := by decide +kernel

private theorem box14472_6_gram0_run : box14472_6_start.bind (run row14472Orientation.signs 10 0x21303210b097b04121303210b197a09321303210) = box14472_6_gram0_run0 :=
  box14472_6_gram0_run0_eq

private def box14472_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_6_gram0_run0 0 0 3 4 (82514161086741) false).map Grid.toRows)
private def box14472_6_gram0_left : Option (Grid 12) := box14472_6_gram0_leftRows.map Grid.ofRows
private theorem box14472_6_gram0_left_eq : splitChild? row14472Orientation.signs box14472_6_gram0_run0 0 0 3 4 (82514161086741) false = box14472_6_gram0_left := by decide +kernel

private def box14472_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_6_gram0_run0 0 0 3 4 (82514161086741) true).map Grid.toRows)
private def box14472_6_gram0_right : Option (Grid 12) := box14472_6_gram0_rightRows.map Grid.ofRows
private theorem box14472_6_gram0_right_eq : splitChild? row14472Orientation.signs box14472_6_gram0_run0 0 0 3 4 (82514161086741) true = box14472_6_gram0_right := by decide +kernel

private def box14472_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_6_gram0_left.bind (run row14472Orientation.signs 19 0x6084b840a840421086a9a194a0947483a8434381408186718490819391439043804343814081))).map Grid.toRows)
private def box14472_6_gram1_run0 : Option (Grid 12) := box14472_6_gram1_run0Rows.map Grid.ofRows
private theorem box14472_6_gram1_run0_eq : (box14472_6_gram0_left.bind (run row14472Orientation.signs 19 0x6084b840a840421086a9a194a0947483a8434381408186718490819391439043804343814081)) = box14472_6_gram1_run0 := by decide +kernel

private theorem box14472_6_gram1_run : box14472_6_gram0_left.bind (run row14472Orientation.signs 19 0x6084b840a840421086a9a194a0947483a8434381408186718490819391439043804343814081) = box14472_6_gram1_run0 :=
  box14472_6_gram1_run0_eq

private def box14472_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_6_gram1_run0 0 0 7 9 (49134406954624) false).map Grid.toRows)
private def box14472_6_gram1_left : Option (Grid 12) := box14472_6_gram1_leftRows.map Grid.ofRows
private theorem box14472_6_gram1_left_eq : splitChild? row14472Orientation.signs box14472_6_gram1_run0 0 0 7 9 (49134406954624) false = box14472_6_gram1_left := by decide +kernel

private def box14472_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_6_gram1_run0 0 0 7 9 (49134406954624) true).map Grid.toRows)
private def box14472_6_gram1_right : Option (Grid 12) := box14472_6_gram1_rightRows.map Grid.ofRows
private theorem box14472_6_gram1_right_eq : splitChild? row14472Orientation.signs box14472_6_gram1_run0 0 0 7 9 (49134406954624) true = box14472_6_gram1_right := by decide +kernel

private def box14472_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_6_gram1_left.bind (run row14472Orientation.signs 13 0xa062a23132406084867142b06140b09760847093867161406120))).map Grid.toRows)
private def box14472_6_gram2_run0 : Option (Grid 12) := box14472_6_gram2_run0Rows.map Grid.ofRows
private theorem box14472_6_gram2_run0_eq : (box14472_6_gram1_left.bind (run row14472Orientation.signs 13 0xa062a23132406084867142b06140b09760847093867161406120)) = box14472_6_gram2_run0 := by decide +kernel

private theorem box14472_6_gram2_run : box14472_6_gram1_left.bind (run row14472Orientation.signs 13 0xa062a23132406084867142b06140b09760847093867161406120) = box14472_6_gram2_run0 :=
  box14472_6_gram2_run0_eq

def box14472_6_gram2 : Tree 12 := .close 13 0xa062a23132406084867142b06140b09760847093867161406120
private theorem box14472_6_gram2_checked : box14472_6_gram2.checkToFrom row14472Orientation.signs (fun _ => false) box14472_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box14472_6_gram2_run (by decide +kernel)

private def box14472_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_6_gram1_right.bind (run row14472Orientation.signs 14 0x864064a9609796a4708386a164806180612086b7b697608486748793))).map Grid.toRows)
private def box14472_6_gram3_run0 : Option (Grid 12) := box14472_6_gram3_run0Rows.map Grid.ofRows
private theorem box14472_6_gram3_run0_eq : (box14472_6_gram1_right.bind (run row14472Orientation.signs 14 0x864064a9609796a4708386a164806180612086b7b697608486748793)) = box14472_6_gram3_run0 := by decide +kernel

private theorem box14472_6_gram3_run : box14472_6_gram1_right.bind (run row14472Orientation.signs 14 0x864064a9609796a4708386a164806180612086b7b697608486748793) = box14472_6_gram3_run0 :=
  box14472_6_gram3_run0_eq

def box14472_6_gram3 : Tree 12 := .close 14 0x864064a9609796a4708386a164806180612086b7b697608486748793
private theorem box14472_6_gram3_checked : box14472_6_gram3.checkToFrom row14472Orientation.signs (fun _ => false) box14472_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box14472_6_gram3_run (by decide +kernel)

def box14472_6_gram1 : Tree 12 := .split 19 0x6084b840a840421086a9a194a0947483a8434381408186718490819391439043804343814081 7 9 (49134406954624) box14472_6_gram2 box14472_6_gram3
private theorem box14472_6_gram1_checked : box14472_6_gram1.checkToFrom row14472Orientation.signs (fun _ => false) box14472_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box14472_6_gram1_run box14472_6_gram1_left_eq box14472_6_gram1_right_eq box14472_6_gram2_checked box14472_6_gram3_checked

private def box14472_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_6_gram0_right.bind (run row14472Orientation.signs 32 0x86a9a3948043408184904310a19461a3819391438043408184904310a394819391438043408184904310819391438043408143108193a8439143804340818490431080434081849043104081))).map Grid.toRows)
private def box14472_6_gram4_run0 : Option (Grid 12) := box14472_6_gram4_run0Rows.map Grid.ofRows
private theorem box14472_6_gram4_run0_eq : (box14472_6_gram0_right.bind (run row14472Orientation.signs 32 0x86a9a3948043408184904310a19461a3819391438043408184904310a394819391438043408184904310819391438043408143108193a8439143804340818490431080434081849043104081)) = box14472_6_gram4_run0 := by decide +kernel

private def box14472_6_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_6_gram4_run0.bind (run row14472Orientation.signs 6 0x86a9a3948043408184904310))).map Grid.toRows)
private def box14472_6_gram4_run32 : Option (Grid 12) := box14472_6_gram4_run32Rows.map Grid.ofRows
private theorem box14472_6_gram4_run32_eq : (box14472_6_gram4_run0.bind (run row14472Orientation.signs 6 0x86a9a3948043408184904310)) = box14472_6_gram4_run32 := by decide +kernel

private theorem box14472_6_gram4_run : box14472_6_gram0_right.bind (run row14472Orientation.signs 38 0x86a9a3948043408184904310a19461a3819391438043408184904310a394819391438043408184904310819391438043408143108193a8439143804340818490431080434081849043104081) = box14472_6_gram4_run32 :=
  run_from_eq row14472Orientation.signs 32 6 0x86a9a3948043408184904310a19461a3819391438043408184904310a394819391438043408184904310819391438043408143108193a8439143804340818490431080434081849043104081 box14472_6_gram4_run0_eq (box14472_6_gram4_run32_eq)

private def box14472_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_6_gram4_run32 0 0 7 9 (49134406954624) false).map Grid.toRows)
private def box14472_6_gram4_left : Option (Grid 12) := box14472_6_gram4_leftRows.map Grid.ofRows
private theorem box14472_6_gram4_left_eq : splitChild? row14472Orientation.signs box14472_6_gram4_run32 0 0 7 9 (49134406954624) false = box14472_6_gram4_left := by decide +kernel

private def box14472_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_6_gram4_run32 0 0 7 9 (49134406954624) true).map Grid.toRows)
private def box14472_6_gram4_right : Option (Grid 12) := box14472_6_gram4_rightRows.map Grid.ofRows
private theorem box14472_6_gram4_right_eq : splitChild? row14472Orientation.signs box14472_6_gram4_run32 0 0 7 9 (49134406954624) true = box14472_6_gram4_right := by decide +kernel

private def box14472_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_6_gram4_left.bind (run row14472Orientation.signs 32 0x431040a990a4a0624081a231324043104210a19460848193807391434081867142b0849061204310b097608461a387938193709391739143804340818671849061204310))).map Grid.toRows)
private def box14472_6_gram5_run0 : Option (Grid 12) := box14472_6_gram5_run0Rows.map Grid.ofRows
private theorem box14472_6_gram5_run0_eq : (box14472_6_gram4_left.bind (run row14472Orientation.signs 32 0x431040a990a4a0624081a231324043104210a19460848193807391434081867142b0849061204310b097608461a387938193709391739143804340818671849061204310)) = box14472_6_gram5_run0 := by decide +kernel

private def box14472_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_6_gram5_run0.bind (run row14472Orientation.signs 2 0x431040a9))).map Grid.toRows)
private def box14472_6_gram5_run32 : Option (Grid 12) := box14472_6_gram5_run32Rows.map Grid.ofRows
private theorem box14472_6_gram5_run32_eq : (box14472_6_gram5_run0.bind (run row14472Orientation.signs 2 0x431040a9)) = box14472_6_gram5_run32 := by decide +kernel

private theorem box14472_6_gram5_run : box14472_6_gram4_left.bind (run row14472Orientation.signs 34 0x431040a990a4a0624081a231324043104210a19460848193807391434081867142b0849061204310b097608461a387938193709391739143804340818671849061204310) = box14472_6_gram5_run32 :=
  run_from_eq row14472Orientation.signs 32 2 0x431040a990a4a0624081a231324043104210a19460848193807391434081867142b0849061204310b097608461a387938193709391739143804340818671849061204310 box14472_6_gram5_run0_eq (box14472_6_gram5_run32_eq)

def box14472_6_gram5 : Tree 12 := .close 34 0x431040a990a4a0624081a231324043104210a19460848193807391434081867142b0849061204310b097608461a387938193709391739143804340818671849061204310
private theorem box14472_6_gram5_checked : box14472_6_gram5.checkToFrom row14472Orientation.signs (fun _ => false) box14472_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box14472_6_gram5_run (by decide +kernel)

private def box14472_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_6_gram4_right.bind (run row14472Orientation.signs 25 0xa062a23132404310421042a64081a231648086a986b7b697a394a194a09460848674879381937483a84391438043b8404310))).map Grid.toRows)
private def box14472_6_gram6_run0 : Option (Grid 12) := box14472_6_gram6_run0Rows.map Grid.ofRows
private theorem box14472_6_gram6_run0_eq : (box14472_6_gram4_right.bind (run row14472Orientation.signs 25 0xa062a23132404310421042a64081a231648086a986b7b697a394a194a09460848674879381937483a84391438043b8404310)) = box14472_6_gram6_run0 := by decide +kernel

private theorem box14472_6_gram6_run : box14472_6_gram4_right.bind (run row14472Orientation.signs 25 0xa062a23132404310421042a64081a231648086a986b7b697a394a194a09460848674879381937483a84391438043b8404310) = box14472_6_gram6_run0 :=
  box14472_6_gram6_run0_eq

def box14472_6_gram6 : Tree 12 := .close 25 0xa062a23132404310421042a64081a231648086a986b7b697a394a194a09460848674879381937483a84391438043b8404310
private theorem box14472_6_gram6_checked : box14472_6_gram6.checkToFrom row14472Orientation.signs (fun _ => false) box14472_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box14472_6_gram6_run (by decide +kernel)

def box14472_6_gram4 : Tree 12 := .split 38 0x86a9a3948043408184904310a19461a3819391438043408184904310a394819391438043408184904310819391438043408143108193a8439143804340818490431080434081849043104081 7 9 (49134406954624) box14472_6_gram5 box14472_6_gram6
private theorem box14472_6_gram4_checked : box14472_6_gram4.checkToFrom row14472Orientation.signs (fun _ => false) box14472_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box14472_6_gram4_run box14472_6_gram4_left_eq box14472_6_gram4_right_eq box14472_6_gram5_checked box14472_6_gram6_checked

def box14472_6_gram0 : Tree 12 := .split 10 0x21303210b097b04121303210b197a09321303210 3 4 (82514161086741) box14472_6_gram1 box14472_6_gram4
private theorem box14472_6_gram0_checked : box14472_6_gram0.checkToFrom row14472Orientation.signs (fun _ => false) box14472_6_start = true :=
  Tree.checkToFrom_split_eq box14472_6_gram0_run box14472_6_gram0_left_eq box14472_6_gram0_right_eq box14472_6_gram1_checked box14472_6_gram4_checked

def box14472_6 : CoherenceTree 12 := .box box14472_6_gram0

theorem box14472_6_checked : box14472_6.withAngles row14472Pattern row14472Orientation.signs row14472Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14472Pattern) (s := row14472Orientation.signs) (cuts := row14472Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box14472_6_gram0)
    box14472_6_start_eq box14472_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
