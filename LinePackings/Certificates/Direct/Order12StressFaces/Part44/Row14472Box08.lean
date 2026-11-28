module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14472Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14472Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14472 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14472_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14472Pattern row14472Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box14472_8_start : Option (Grid 12) := box14472_8_startRows.map Grid.ofRows
private theorem box14472_8_start_eq : (some (angleStart row14472Pattern row14472Cuts (207851678114774, 208221114021707))) = box14472_8_start := by decide +kernel

private def box14472_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_8_start.bind (run row14472Orientation.signs 9 0x21303210b097b04121303210b197a0938673))).map Grid.toRows)
private def box14472_8_gram0_run0 : Option (Grid 12) := box14472_8_gram0_run0Rows.map Grid.ofRows
private theorem box14472_8_gram0_run0_eq : (box14472_8_start.bind (run row14472Orientation.signs 9 0x21303210b097b04121303210b197a0938673)) = box14472_8_gram0_run0 := by decide +kernel

private theorem box14472_8_gram0_run : box14472_8_start.bind (run row14472Orientation.signs 9 0x21303210b097b04121303210b197a0938673) = box14472_8_gram0_run0 :=
  box14472_8_gram0_run0_eq

private def box14472_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_8_gram0_run0 0 0 3 4 (84405201286301) false).map Grid.toRows)
private def box14472_8_gram0_left : Option (Grid 12) := box14472_8_gram0_leftRows.map Grid.ofRows
private theorem box14472_8_gram0_left_eq : splitChild? row14472Orientation.signs box14472_8_gram0_run0 0 0 3 4 (84405201286301) false = box14472_8_gram0_left := by decide +kernel

private def box14472_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_8_gram0_run0 0 0 3 4 (84405201286301) true).map Grid.toRows)
private def box14472_8_gram0_right : Option (Grid 12) := box14472_8_gram0_rightRows.map Grid.ofRows
private theorem box14472_8_gram0_right_eq : splitChild? row14472Orientation.signs box14472_8_gram0_run0 0 0 3 4 (84405201286301) true = box14472_8_gram0_right := by decide +kernel

private def box14472_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_8_gram0_left.bind (run row14472Orientation.signs 23 0x608484906480b840421086a98043438140818490a0948193a84391439043804343814081a231a19481939143a341))).map Grid.toRows)
private def box14472_8_gram1_run0 : Option (Grid 12) := box14472_8_gram1_run0Rows.map Grid.ofRows
private theorem box14472_8_gram1_run0_eq : (box14472_8_gram0_left.bind (run row14472Orientation.signs 23 0x608484906480b840421086a98043438140818490a0948193a84391439043804343814081a231a19481939143a341)) = box14472_8_gram1_run0 := by decide +kernel

private theorem box14472_8_gram1_run : box14472_8_gram0_left.bind (run row14472Orientation.signs 23 0x608484906480b840421086a98043438140818490a0948193a84391439043804343814081a231a19481939143a341) = box14472_8_gram1_run0 :=
  box14472_8_gram1_run0_eq

private def box14472_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_8_gram1_run0 0 0 7 9 (51147778232861) false).map Grid.toRows)
private def box14472_8_gram1_left : Option (Grid 12) := box14472_8_gram1_leftRows.map Grid.ofRows
private theorem box14472_8_gram1_left_eq : splitChild? row14472Orientation.signs box14472_8_gram1_run0 0 0 7 9 (51147778232861) false = box14472_8_gram1_left := by decide +kernel

private def box14472_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_8_gram1_run0 0 0 7 9 (51147778232861) true).map Grid.toRows)
private def box14472_8_gram1_right : Option (Grid 12) := box14472_8_gram1_rightRows.map Grid.ofRows
private theorem box14472_8_gram1_right_eq : splitChild? row14472Orientation.signs box14472_8_gram1_run0 0 0 7 9 (51147778232861) true = box14472_8_gram1_right := by decide +kernel

private def box14472_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_8_gram1_left.bind (run row14472Orientation.signs 8 0x40a990a4a062a231324042b0b0977093))).map Grid.toRows)
private def box14472_8_gram2_run0 : Option (Grid 12) := box14472_8_gram2_run0Rows.map Grid.ofRows
private theorem box14472_8_gram2_run0_eq : (box14472_8_gram1_left.bind (run row14472Orientation.signs 8 0x40a990a4a062a231324042b0b0977093)) = box14472_8_gram2_run0 := by decide +kernel

private theorem box14472_8_gram2_run : box14472_8_gram1_left.bind (run row14472Orientation.signs 8 0x40a990a4a062a231324042b0b0977093) = box14472_8_gram2_run0 :=
  box14472_8_gram2_run0_eq

def box14472_8_gram2 : Tree 12 := .close 8 0x40a990a4a062a231324042b0b0977093
private theorem box14472_8_gram2_checked : box14472_8_gram2.checkToFrom row14472Orientation.signs (fun _ => false) box14472_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box14472_8_gram2_run (by decide +kernel)

private def box14472_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_8_gram1_right.bind (run row14472Orientation.signs 8 0xa062a231324042a66084648086b78793))).map Grid.toRows)
private def box14472_8_gram3_run0 : Option (Grid 12) := box14472_8_gram3_run0Rows.map Grid.ofRows
private theorem box14472_8_gram3_run0_eq : (box14472_8_gram1_right.bind (run row14472Orientation.signs 8 0xa062a231324042a66084648086b78793)) = box14472_8_gram3_run0 := by decide +kernel

private theorem box14472_8_gram3_run : box14472_8_gram1_right.bind (run row14472Orientation.signs 8 0xa062a231324042a66084648086b78793) = box14472_8_gram3_run0 :=
  box14472_8_gram3_run0_eq

def box14472_8_gram3 : Tree 12 := .close 8 0xa062a231324042a66084648086b78793
private theorem box14472_8_gram3_checked : box14472_8_gram3.checkToFrom row14472Orientation.signs (fun _ => false) box14472_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box14472_8_gram3_run (by decide +kernel)

def box14472_8_gram1 : Tree 12 := .split 23 0x608484906480b840421086a98043438140818490a0948193a84391439043804343814081a231a19481939143a341 7 9 (51147778232861) box14472_8_gram2 box14472_8_gram3
private theorem box14472_8_gram1_checked : box14472_8_gram1.checkToFrom row14472Orientation.signs (fun _ => false) box14472_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box14472_8_gram1_run box14472_8_gram1_left_eq box14472_8_gram1_right_eq box14472_8_gram2_checked box14472_8_gram3_checked

private def box14472_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_8_gram0_right.bind (run row14472Orientation.signs 32 0xb04340818490819391438043431086a9408184908193a84391438043431040818193914380438490431040818490819391438043431040314310403143104031))).map Grid.toRows)
private def box14472_8_gram4_run0 : Option (Grid 12) := box14472_8_gram4_run0Rows.map Grid.ofRows
private theorem box14472_8_gram4_run0_eq : (box14472_8_gram0_right.bind (run row14472Orientation.signs 32 0xb04340818490819391438043431086a9408184908193a84391438043431040818193914380438490431040818490819391438043431040314310403143104031)) = box14472_8_gram4_run0 := by decide +kernel

private theorem box14472_8_gram4_run : box14472_8_gram0_right.bind (run row14472Orientation.signs 32 0xb04340818490819391438043431086a9408184908193a84391438043431040818193914380438490431040818490819391438043431040314310403143104031) = box14472_8_gram4_run0 :=
  box14472_8_gram4_run0_eq

private def box14472_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_8_gram4_run0 0 0 7 9 (51147778232861) false).map Grid.toRows)
private def box14472_8_gram4_left : Option (Grid 12) := box14472_8_gram4_leftRows.map Grid.ofRows
private theorem box14472_8_gram4_left_eq : splitChild? row14472Orientation.signs box14472_8_gram4_run0 0 0 7 9 (51147778232861) false = box14472_8_gram4_left := by decide +kernel

private def box14472_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_8_gram4_run0 0 0 7 9 (51147778232861) true).map Grid.toRows)
private def box14472_8_gram4_right : Option (Grid 12) := box14472_8_gram4_rightRows.map Grid.ofRows
private theorem box14472_8_gram4_right_eq : splitChild? row14472Orientation.signs box14472_8_gram4_run0 0 0 7 9 (51147778232861) true = box14472_8_gram4_right := by decide +kernel

private def box14472_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_8_gram4_left.bind (run row14472Orientation.signs 19 0xa062a23121303210a094608421a332404210a394a1948073408142b0b0978793819370939173))).map Grid.toRows)
private def box14472_8_gram5_run0 : Option (Grid 12) := box14472_8_gram5_run0Rows.map Grid.ofRows
private theorem box14472_8_gram5_run0_eq : (box14472_8_gram4_left.bind (run row14472Orientation.signs 19 0xa062a23121303210a094608421a332404210a394a1948073408142b0b0978793819370939173)) = box14472_8_gram5_run0 := by decide +kernel

private theorem box14472_8_gram5_run : box14472_8_gram4_left.bind (run row14472Orientation.signs 19 0xa062a23121303210a094608421a332404210a394a1948073408142b0b0978793819370939173) = box14472_8_gram5_run0 :=
  box14472_8_gram5_run0_eq

def box14472_8_gram5 : Tree 12 := .close 19 0xa062a23121303210a094608421a332404210a394a1948073408142b0b0978793819370939173
private theorem box14472_8_gram5_checked : box14472_8_gram5.checkToFrom row14472Orientation.signs (fun _ => false) box14472_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box14472_8_gram5_run (by decide +kernel)

private def box14472_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_8_gram4_right.bind (run row14472Orientation.signs 32 0x87616180864086a964a986976197609796a4618461a38193a84391438043408184906480431086a964a996a486a460848193a84391438043408184906480431086a986b7b697a394608486748793749381937483a8439143804340818490b8404310))).map Grid.toRows)
private def box14472_8_gram6_run0 : Option (Grid 12) := box14472_8_gram6_run0Rows.map Grid.ofRows
private theorem box14472_8_gram6_run0_eq : (box14472_8_gram4_right.bind (run row14472Orientation.signs 32 0x87616180864086a964a986976197609796a4618461a38193a84391438043408184906480431086a964a996a486a460848193a84391438043408184906480431086a986b7b697a394608486748793749381937483a8439143804340818490b8404310)) = box14472_8_gram6_run0 := by decide +kernel

private def box14472_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_8_gram6_run0.bind (run row14472Orientation.signs 17 0x87616180864086a964a986976197609796a4618461a38193a8439143804340818490))).map Grid.toRows)
private def box14472_8_gram6_run32 : Option (Grid 12) := box14472_8_gram6_run32Rows.map Grid.ofRows
private theorem box14472_8_gram6_run32_eq : (box14472_8_gram6_run0.bind (run row14472Orientation.signs 17 0x87616180864086a964a986976197609796a4618461a38193a8439143804340818490)) = box14472_8_gram6_run32 := by decide +kernel

private theorem box14472_8_gram6_run : box14472_8_gram4_right.bind (run row14472Orientation.signs 49 0x87616180864086a964a986976197609796a4618461a38193a84391438043408184906480431086a964a996a486a460848193a84391438043408184906480431086a986b7b697a394608486748793749381937483a8439143804340818490b8404310) = box14472_8_gram6_run32 :=
  run_from_eq row14472Orientation.signs 32 17 0x87616180864086a964a986976197609796a4618461a38193a84391438043408184906480431086a964a996a486a460848193a84391438043408184906480431086a986b7b697a394608486748793749381937483a8439143804340818490b8404310 box14472_8_gram6_run0_eq (box14472_8_gram6_run32_eq)

def box14472_8_gram6 : Tree 12 := .close 49 0x87616180864086a964a986976197609796a4618461a38193a84391438043408184906480431086a964a996a486a460848193a84391438043408184906480431086a986b7b697a394608486748793749381937483a8439143804340818490b8404310
private theorem box14472_8_gram6_checked : box14472_8_gram6.checkToFrom row14472Orientation.signs (fun _ => false) box14472_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box14472_8_gram6_run (by decide +kernel)

def box14472_8_gram4 : Tree 12 := .split 32 0xb04340818490819391438043431086a9408184908193a84391438043431040818193914380438490431040818490819391438043431040314310403143104031 7 9 (51147778232861) box14472_8_gram5 box14472_8_gram6
private theorem box14472_8_gram4_checked : box14472_8_gram4.checkToFrom row14472Orientation.signs (fun _ => false) box14472_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box14472_8_gram4_run box14472_8_gram4_left_eq box14472_8_gram4_right_eq box14472_8_gram5_checked box14472_8_gram6_checked

def box14472_8_gram0 : Tree 12 := .split 9 0x21303210b097b04121303210b197a0938673 3 4 (84405201286301) box14472_8_gram1 box14472_8_gram4
private theorem box14472_8_gram0_checked : box14472_8_gram0.checkToFrom row14472Orientation.signs (fun _ => false) box14472_8_start = true :=
  Tree.checkToFrom_split_eq box14472_8_gram0_run box14472_8_gram0_left_eq box14472_8_gram0_right_eq box14472_8_gram1_checked box14472_8_gram4_checked

def box14472_8 : CoherenceTree 12 := .box box14472_8_gram0

theorem box14472_8_checked : box14472_8.withAngles row14472Pattern row14472Orientation.signs row14472Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14472Pattern) (s := row14472Orientation.signs) (cuts := row14472Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box14472_8_gram0)
    box14472_8_start_eq box14472_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
