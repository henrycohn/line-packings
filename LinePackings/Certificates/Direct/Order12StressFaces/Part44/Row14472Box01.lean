module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14472Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14472Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14472 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14472_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14472Pattern row14472Cuts (204526754952379, 205265626766245)))).map Grid.toRows)
private def box14472_1_start : Option (Grid 12) := box14472_1_startRows.map Grid.ofRows
private theorem box14472_1_start_eq : (some (angleStart row14472Pattern row14472Cuts (204526754952379, 205265626766245))) = box14472_1_start := by decide +kernel

private def box14472_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_1_start.bind (run row14472Orientation.signs 8 0x21303210b04121303210a09321303210))).map Grid.toRows)
private def box14472_1_gram0_run0 : Option (Grid 12) := box14472_1_gram0_run0Rows.map Grid.ofRows
private theorem box14472_1_gram0_run0_eq : (box14472_1_start.bind (run row14472Orientation.signs 8 0x21303210b04121303210a09321303210)) = box14472_1_gram0_run0 := by decide +kernel

private theorem box14472_1_gram0_run : box14472_1_start.bind (run row14472Orientation.signs 8 0x21303210b04121303210a09321303210) = box14472_1_gram0_run0 :=
  box14472_1_gram0_run0_eq

private def box14472_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_1_gram0_run0 0 0 3 4 (76867892970587) false).map Grid.toRows)
private def box14472_1_gram0_left : Option (Grid 12) := box14472_1_gram0_leftRows.map Grid.ofRows
private theorem box14472_1_gram0_left_eq : splitChild? row14472Orientation.signs box14472_1_gram0_run0 0 0 3 4 (76867892970587) false = box14472_1_gram0_left := by decide +kernel

private def box14472_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_1_gram0_run0 0 0 3 4 (76867892970587) true).map Grid.toRows)
private def box14472_1_gram0_right : Option (Grid 12) := box14472_1_gram0_rightRows.map Grid.ofRows
private theorem box14472_1_gram0_right_eq : splitChild? row14472Orientation.signs box14472_1_gram0_run0 0 0 3 4 (76867892970587) true = box14472_1_gram0_right := by decide +kernel

private def box14472_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_1_gram0_left.bind (run row14472Orientation.signs 26 0xa062a2313240421042a6608464a996a464808043438140818671a2318490612086a9a194a09461a38193a843914380434081a341))).map Grid.toRows)
private def box14472_1_gram1_run0 : Option (Grid 12) := box14472_1_gram1_run0Rows.map Grid.ofRows
private theorem box14472_1_gram1_run0_eq : (box14472_1_gram0_left.bind (run row14472Orientation.signs 26 0xa062a2313240421042a6608464a996a464808043438140818671a2318490612086a9a194a09461a38193a843914380434081a341)) = box14472_1_gram1_run0 := by decide +kernel

private theorem box14472_1_gram1_run : box14472_1_gram0_left.bind (run row14472Orientation.signs 26 0xa062a2313240421042a6608464a996a464808043438140818671a2318490612086a9a194a09461a38193a843914380434081a341) = box14472_1_gram1_run0 :=
  box14472_1_gram1_run0_eq

def box14472_1_gram1 : Tree 12 := .close 26 0xa062a2313240421042a6608464a996a464808043438140818671a2318490612086a9a194a09461a38193a843914380434081a341
private theorem box14472_1_gram1_checked : box14472_1_gram1.checkToFrom row14472Orientation.signs (fun _ => false) box14472_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box14472_1_gram1_run (by decide +kernel)

private def box14472_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_1_gram0_right.bind (run row14472Orientation.signs 32 0xa394a194608461a381939143804340818490431086a9a8438043408184904310a394819391438043408186718490612043108043408184904310408180434310408184904081))).map Grid.toRows)
private def box14472_1_gram2_run0 : Option (Grid 12) := box14472_1_gram2_run0Rows.map Grid.ofRows
private theorem box14472_1_gram2_run0_eq : (box14472_1_gram0_right.bind (run row14472Orientation.signs 32 0xa394a194608461a381939143804340818490431086a9a8438043408184904310a394819391438043408186718490612043108043408184904310408180434310408184904081)) = box14472_1_gram2_run0 := by decide +kernel

private def box14472_1_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_1_gram2_run0.bind (run row14472Orientation.signs 3 0xa394a1946084))).map Grid.toRows)
private def box14472_1_gram2_run32 : Option (Grid 12) := box14472_1_gram2_run32Rows.map Grid.ofRows
private theorem box14472_1_gram2_run32_eq : (box14472_1_gram2_run0.bind (run row14472Orientation.signs 3 0xa394a1946084)) = box14472_1_gram2_run32 := by decide +kernel

private theorem box14472_1_gram2_run : box14472_1_gram0_right.bind (run row14472Orientation.signs 35 0xa394a194608461a381939143804340818490431086a9a8438043408184904310a394819391438043408186718490612043108043408184904310408180434310408184904081) = box14472_1_gram2_run32 :=
  run_from_eq row14472Orientation.signs 32 3 0xa394a194608461a381939143804340818490431086a9a8438043408184904310a394819391438043408186718490612043108043408184904310408180434310408184904081 box14472_1_gram2_run0_eq (box14472_1_gram2_run32_eq)

private def box14472_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_1_gram2_run32 0 0 7 9 (42632400329542) false).map Grid.toRows)
private def box14472_1_gram2_left : Option (Grid 12) := box14472_1_gram2_leftRows.map Grid.ofRows
private theorem box14472_1_gram2_left_eq : splitChild? row14472Orientation.signs box14472_1_gram2_run32 0 0 7 9 (42632400329542) false = box14472_1_gram2_left := by decide +kernel

private def box14472_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_1_gram2_run32 0 0 7 9 (42632400329542) true).map Grid.toRows)
private def box14472_1_gram2_right : Option (Grid 12) := box14472_1_gram2_rightRows.map Grid.ofRows
private theorem box14472_1_gram2_right_eq : splitChild? row14472Orientation.signs box14472_1_gram2_run32 0 0 7 9 (42632400329542) true = box14472_1_gram2_right := by decide +kernel

private def box14472_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_1_gram2_left.bind (run row14472Orientation.signs 32 0xa062a28182a0a890a840a07682b5b28590a4a794a0946084748340818671a27184907490b84061204310b09772a6a07690a4a794608461a374838073748140818671a731a2318490b940723043106397b097a076a394a194608461a3a7938793819370939173804340818671a731849061204310))).map Grid.toRows)
private def box14472_1_gram3_run0 : Option (Grid 12) := box14472_1_gram3_run0Rows.map Grid.ofRows
private theorem box14472_1_gram3_run0_eq : (box14472_1_gram2_left.bind (run row14472Orientation.signs 32 0xa062a28182a0a890a840a07682b5b28590a4a794a0946084748340818671a27184907490b84061204310b09772a6a07690a4a794608461a374838073748140818671a731a2318490b940723043106397b097a076a394a194608461a3a7938793819370939173804340818671a731849061204310)) = box14472_1_gram3_run0 := by decide +kernel

private def box14472_1_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_1_gram3_run0.bind (run row14472Orientation.signs 26 0xa062a28182a0a890a840a07682b5b28590a4a794a0946084748340818671a27184907490b84061204310b09772a6a07690a4a794))).map Grid.toRows)
private def box14472_1_gram3_run32 : Option (Grid 12) := box14472_1_gram3_run32Rows.map Grid.ofRows
private theorem box14472_1_gram3_run32_eq : (box14472_1_gram3_run0.bind (run row14472Orientation.signs 26 0xa062a28182a0a890a840a07682b5b28590a4a794a0946084748340818671a27184907490b84061204310b09772a6a07690a4a794)) = box14472_1_gram3_run32 := by decide +kernel

private theorem box14472_1_gram3_run : box14472_1_gram2_left.bind (run row14472Orientation.signs 58 0xa062a28182a0a890a840a07682b5b28590a4a794a0946084748340818671a27184907490b84061204310b09772a6a07690a4a794608461a374838073748140818671a731a2318490b940723043106397b097a076a394a194608461a3a7938793819370939173804340818671a731849061204310) = box14472_1_gram3_run32 :=
  run_from_eq row14472Orientation.signs 32 26 0xa062a28182a0a890a840a07682b5b28590a4a794a0946084748340818671a27184907490b84061204310b09772a6a07690a4a794608461a374838073748140818671a731a2318490b940723043106397b097a076a394a194608461a3a7938793819370939173804340818671a731849061204310 box14472_1_gram3_run0_eq (box14472_1_gram3_run32_eq)

def box14472_1_gram3 : Tree 12 := .close 58 0xa062a28182a0a890a840a07682b5b28590a4a794a0946084748340818671a27184907490b84061204310b09772a6a07690a4a794608461a374838073748140818671a731a2318490b940723043106397b097a076a394a194608461a3a7938793819370939173804340818671a731849061204310
private theorem box14472_1_gram3_checked : box14472_1_gram3.checkToFrom row14472Orientation.signs (fun _ => false) box14472_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box14472_1_gram3_run (by decide +kernel)

private def box14472_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_1_gram2_right.bind (run row14472Orientation.signs 12 0xa062a2313240421042a6a0946084a231648086b7b6978793))).map Grid.toRows)
private def box14472_1_gram4_run0 : Option (Grid 12) := box14472_1_gram4_run0Rows.map Grid.ofRows
private theorem box14472_1_gram4_run0_eq : (box14472_1_gram2_right.bind (run row14472Orientation.signs 12 0xa062a2313240421042a6a0946084a231648086b7b6978793)) = box14472_1_gram4_run0 := by decide +kernel

private theorem box14472_1_gram4_run : box14472_1_gram2_right.bind (run row14472Orientation.signs 12 0xa062a2313240421042a6a0946084a231648086b7b6978793) = box14472_1_gram4_run0 :=
  box14472_1_gram4_run0_eq

def box14472_1_gram4 : Tree 12 := .close 12 0xa062a2313240421042a6a0946084a231648086b7b6978793
private theorem box14472_1_gram4_checked : box14472_1_gram4.checkToFrom row14472Orientation.signs (fun _ => false) box14472_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box14472_1_gram4_run (by decide +kernel)

def box14472_1_gram2 : Tree 12 := .split 35 0xa394a194608461a381939143804340818490431086a9a8438043408184904310a394819391438043408186718490612043108043408184904310408180434310408184904081 7 9 (42632400329542) box14472_1_gram3 box14472_1_gram4
private theorem box14472_1_gram2_checked : box14472_1_gram2.checkToFrom row14472Orientation.signs (fun _ => false) box14472_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box14472_1_gram2_run box14472_1_gram2_left_eq box14472_1_gram2_right_eq box14472_1_gram3_checked box14472_1_gram4_checked

def box14472_1_gram0 : Tree 12 := .split 8 0x21303210b04121303210a09321303210 3 4 (76867892970587) box14472_1_gram1 box14472_1_gram2
private theorem box14472_1_gram0_checked : box14472_1_gram0.checkToFrom row14472Orientation.signs (fun _ => false) box14472_1_start = true :=
  Tree.checkToFrom_split_eq box14472_1_gram0_run box14472_1_gram0_left_eq box14472_1_gram0_right_eq box14472_1_gram1_checked box14472_1_gram2_checked

def box14472_1 : CoherenceTree 12 := .box box14472_1_gram0

theorem box14472_1_checked : box14472_1.withAngles row14472Pattern row14472Orientation.signs row14472Cuts
    (fun _ _ => false) (204526754952379, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14472Pattern) (s := row14472Orientation.signs) (cuts := row14472Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 205265626766245)) (t := box14472_1_gram0)
    box14472_1_start_eq box14472_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
