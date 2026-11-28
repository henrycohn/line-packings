module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29514Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29514Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29514 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29514_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29514Pattern row29514Cuts (203787883138514, 204526754952379)))).map Grid.toRows)
private def box29514_0_start : Option (Grid 12) := box29514_0_startRows.map Grid.ofRows
private theorem box29514_0_start_eq : (some (angleStart row29514Pattern row29514Cuts (203787883138514, 204526754952379))) = box29514_0_start := by decide +kernel

private def box29514_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29514_0_start.bind (run row29514Orientation.signs 32 0x5470875095baa98597858075b0a4b564a053957150415470875095ba504154702130a98580756374b5649743a043957150719731953154704270327073407310))).map Grid.toRows)
private def box29514_0_gram0_run0 : Option (Grid 12) := box29514_0_gram0_run0Rows.map Grid.ofRows
private theorem box29514_0_gram0_run0_eq : (box29514_0_start.bind (run row29514Orientation.signs 32 0x5470875095baa98597858075b0a4b564a053957150415470875095ba504154702130a98580756374b5649743a043957150719731953154704270327073407310)) = box29514_0_gram0_run0 := by decide +kernel

private theorem box29514_0_gram0_run : box29514_0_start.bind (run row29514Orientation.signs 32 0x5470875095baa98597858075b0a4b564a053957150415470875095ba504154702130a98580756374b5649743a043957150719731953154704270327073407310) = box29514_0_gram0_run0 :=
  box29514_0_gram0_run0_eq

private def box29514_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29514Orientation.signs box29514_0_gram0_run0 0 0 2 4 (-100615700758835) false).map Grid.toRows)
private def box29514_0_gram0_left : Option (Grid 12) := box29514_0_gram0_leftRows.map Grid.ofRows
private theorem box29514_0_gram0_left_eq : splitChild? row29514Orientation.signs box29514_0_gram0_run0 0 0 2 4 (-100615700758835) false = box29514_0_gram0_left := by decide +kernel

private def box29514_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29514Orientation.signs box29514_0_gram0_run0 0 0 2 4 (-100615700758835) true).map Grid.toRows)
private def box29514_0_gram0_right : Option (Grid 12) := box29514_0_gram0_rightRows.map Grid.ofRows
private theorem box29514_0_gram0_right_eq : splitChild? row29514Orientation.signs box29514_0_gram0_run0 0 0 2 4 (-100615700758835) true = box29514_0_gram0_right := by decide +kernel

private def box29514_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29514_0_gram0_left.bind (run row29514Orientation.signs 32 0x7591975195419740542095b697859685948596b452839643904370828672647287426342b5329571974095ba4276a985978594856385b3948374327494b384726472b352b5329571907132505240))).map Grid.toRows)
private def box29514_0_gram1_run0 : Option (Grid 12) := box29514_0_gram1_run0Rows.map Grid.ofRows
private theorem box29514_0_gram1_run0_eq : (box29514_0_gram0_left.bind (run row29514Orientation.signs 32 0x7591975195419740542095b697859685948596b452839643904370828672647287426342b5329571974095ba4276a985978594856385b3948374327494b384726472b352b5329571907132505240)) = box29514_0_gram1_run0 := by decide +kernel

private def box29514_0_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29514_0_gram1_run0.bind (run row29514Orientation.signs 7 0x7591975195419740542095b69785))).map Grid.toRows)
private def box29514_0_gram1_run32 : Option (Grid 12) := box29514_0_gram1_run32Rows.map Grid.ofRows
private theorem box29514_0_gram1_run32_eq : (box29514_0_gram1_run0.bind (run row29514Orientation.signs 7 0x7591975195419740542095b69785)) = box29514_0_gram1_run32 := by decide +kernel

private theorem box29514_0_gram1_run : box29514_0_gram0_left.bind (run row29514Orientation.signs 39 0x7591975195419740542095b697859685948596b452839643904370828672647287426342b5329571974095ba4276a985978594856385b3948374327494b384726472b352b5329571907132505240) = box29514_0_gram1_run32 :=
  run_from_eq row29514Orientation.signs 32 7 0x7591975195419740542095b697859685948596b452839643904370828672647287426342b5329571974095ba4276a985978594856385b3948374327494b384726472b352b5329571907132505240 box29514_0_gram1_run0_eq (box29514_0_gram1_run32_eq)

def box29514_0_gram1 : Tree 12 := .close 39 0x7591975195419740542095b697859685948596b452839643904370828672647287426342b5329571974095ba4276a985978594856385b3948374327494b384726472b352b5329571907132505240
private theorem box29514_0_gram1_checked : box29514_0_gram1.checkToFrom row29514Orientation.signs (fun _ => false) box29514_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box29514_0_gram1_run (by decide +kernel)

private def box29514_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29514_0_gram0_right.bind (run row29514Orientation.signs 10 0x95baa98597859571b54095baa9859785b0429571))).map Grid.toRows)
private def box29514_0_gram2_run0 : Option (Grid 12) := box29514_0_gram2_run0Rows.map Grid.ofRows
private theorem box29514_0_gram2_run0_eq : (box29514_0_gram0_right.bind (run row29514Orientation.signs 10 0x95baa98597859571b54095baa9859785b0429571)) = box29514_0_gram2_run0 := by decide +kernel

private theorem box29514_0_gram2_run : box29514_0_gram0_right.bind (run row29514Orientation.signs 10 0x95baa98597859571b54095baa9859785b0429571) = box29514_0_gram2_run0 :=
  box29514_0_gram2_run0_eq

private def box29514_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29514Orientation.signs box29514_0_gram2_run0 0 0 2 4 (-57112789416373) false).map Grid.toRows)
private def box29514_0_gram2_left : Option (Grid 12) := box29514_0_gram2_leftRows.map Grid.ofRows
private theorem box29514_0_gram2_left_eq : splitChild? row29514Orientation.signs box29514_0_gram2_run0 0 0 2 4 (-57112789416373) false = box29514_0_gram2_left := by decide +kernel

private def box29514_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29514Orientation.signs box29514_0_gram2_run0 0 0 2 4 (-57112789416373) true).map Grid.toRows)
private def box29514_0_gram2_right : Option (Grid 12) := box29514_0_gram2_rightRows.map Grid.ofRows
private theorem box29514_0_gram2_right_eq : splitChild? row29514Orientation.signs box29514_0_gram2_run0 0 0 2 4 (-57112789416373) true = box29514_0_gram2_right := by decide +kernel

private def box29514_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29514_0_gram2_left.bind (run row29514Orientation.signs 32 0x9651964195415431532154702140943021305210321095b621766195968561859085917596b49064819352839463964063406140813095bab59895b65086a9859685638596b480536042957183509740b540213095baa98597859485907583743274b8646472b04295718420))).map Grid.toRows)
private def box29514_0_gram3_run0 : Option (Grid 12) := box29514_0_gram3_run0Rows.map Grid.ofRows
private theorem box29514_0_gram3_run0_eq : (box29514_0_gram2_left.bind (run row29514Orientation.signs 32 0x9651964195415431532154702140943021305210321095b621766195968561859085917596b49064819352839463964063406140813095bab59895b65086a9859685638596b480536042957183509740b540213095baa98597859485907583743274b8646472b04295718420)) = box29514_0_gram3_run0 := by decide +kernel

private def box29514_0_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29514_0_gram3_run0.bind (run row29514Orientation.signs 22 0x9651964195415431532154702140943021305210321095b621766195968561859085917596b4906481935283))).map Grid.toRows)
private def box29514_0_gram3_run32 : Option (Grid 12) := box29514_0_gram3_run32Rows.map Grid.ofRows
private theorem box29514_0_gram3_run32_eq : (box29514_0_gram3_run0.bind (run row29514Orientation.signs 22 0x9651964195415431532154702140943021305210321095b621766195968561859085917596b4906481935283)) = box29514_0_gram3_run32 := by decide +kernel

private theorem box29514_0_gram3_run : box29514_0_gram2_left.bind (run row29514Orientation.signs 54 0x9651964195415431532154702140943021305210321095b621766195968561859085917596b49064819352839463964063406140813095bab59895b65086a9859685638596b480536042957183509740b540213095baa98597859485907583743274b8646472b04295718420) = box29514_0_gram3_run32 :=
  run_from_eq row29514Orientation.signs 32 22 0x9651964195415431532154702140943021305210321095b621766195968561859085917596b49064819352839463964063406140813095bab59895b65086a9859685638596b480536042957183509740b540213095baa98597859485907583743274b8646472b04295718420 box29514_0_gram3_run0_eq (box29514_0_gram3_run32_eq)

def box29514_0_gram3 : Tree 12 := .close 54 0x9651964195415431532154702140943021305210321095b621766195968561859085917596b49064819352839463964063406140813095bab59895b65086a9859685638596b480536042957183509740b540213095baa98597859485907583743274b8646472b04295718420
private theorem box29514_0_gram3_checked : box29514_0_gram3.checkToFrom row29514Orientation.signs (fun _ => false) box29514_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box29514_0_gram3_run (by decide +kernel)

private def box29514_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29514_0_gram2_right.bind (run row29514Orientation.signs 3 0x432132402140))).map Grid.toRows)
private def box29514_0_gram4_run0 : Option (Grid 12) := box29514_0_gram4_run0Rows.map Grid.ofRows
private theorem box29514_0_gram4_run0_eq : (box29514_0_gram2_right.bind (run row29514Orientation.signs 3 0x432132402140)) = box29514_0_gram4_run0 := by decide +kernel

private theorem box29514_0_gram4_run : box29514_0_gram2_right.bind (run row29514Orientation.signs 3 0x432132402140) = box29514_0_gram4_run0 :=
  box29514_0_gram4_run0_eq

def box29514_0_gram4 : Tree 12 := .close 3 0x432132402140
private theorem box29514_0_gram4_checked : box29514_0_gram4.checkToFrom row29514Orientation.signs (fun _ => false) box29514_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box29514_0_gram4_run (by decide +kernel)

def box29514_0_gram2 : Tree 12 := .split 10 0x95baa98597859571b54095baa9859785b0429571 2 4 (-57112789416373) box29514_0_gram3 box29514_0_gram4
private theorem box29514_0_gram2_checked : box29514_0_gram2.checkToFrom row29514Orientation.signs (fun _ => false) box29514_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box29514_0_gram2_run box29514_0_gram2_left_eq box29514_0_gram2_right_eq box29514_0_gram3_checked box29514_0_gram4_checked

def box29514_0_gram0 : Tree 12 := .split 32 0x5470875095baa98597858075b0a4b564a053957150415470875095ba504154702130a98580756374b5649743a043957150719731953154704270327073407310 2 4 (-100615700758835) box29514_0_gram1 box29514_0_gram2
private theorem box29514_0_gram0_checked : box29514_0_gram0.checkToFrom row29514Orientation.signs (fun _ => false) box29514_0_start = true :=
  Tree.checkToFrom_split_eq box29514_0_gram0_run box29514_0_gram0_left_eq box29514_0_gram0_right_eq box29514_0_gram1_checked box29514_0_gram2_checked

def box29514_0 : CoherenceTree 12 := .box box29514_0_gram0

theorem box29514_0_checked : box29514_0.withAngles row29514Pattern row29514Orientation.signs row29514Cuts
    (fun _ _ => false) (203787883138514, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29514Pattern) (s := row29514Orientation.signs) (cuts := row29514Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204526754952379)) (t := box29514_0_gram0)
    box29514_0_start_eq box29514_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
