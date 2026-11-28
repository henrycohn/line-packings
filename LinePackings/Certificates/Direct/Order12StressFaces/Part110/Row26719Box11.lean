module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26719Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26719Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26719 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26719_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26719Pattern row26719Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box26719_11_start : Option (Grid 12) := box26719_11_startRows.map Grid.ofRows
private theorem box26719_11_start_eq : (some (angleStart row26719Pattern row26719Cuts (208959985835573, 209329421742506))) = box26719_11_start := by decide +kernel

private def box26719_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26719_11_start.bind (run row26719Orientation.signs 18 0x321042b89184b083925321508230321098b4b384b4989043804370818041853150212150))).map Grid.toRows)
private def box26719_11_gram0_run0 : Option (Grid 12) := box26719_11_gram0_run0Rows.map Grid.ofRows
private theorem box26719_11_gram0_run0_eq : (box26719_11_start.bind (run row26719Orientation.signs 18 0x321042b89184b083925321508230321098b4b384b4989043804370818041853150212150)) = box26719_11_gram0_run0 := by decide +kernel

private theorem box26719_11_gram0_run : box26719_11_start.bind (run row26719Orientation.signs 18 0x321042b89184b083925321508230321098b4b384b4989043804370818041853150212150) = box26719_11_gram0_run0 :=
  box26719_11_gram0_run0_eq

private def box26719_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26719Orientation.signs box26719_11_gram0_run0 0 0 4 7 (-98411335247648) false).map Grid.toRows)
private def box26719_11_gram0_left : Option (Grid 12) := box26719_11_gram0_leftRows.map Grid.ofRows
private theorem box26719_11_gram0_left_eq : splitChild? row26719Orientation.signs box26719_11_gram0_run0 0 0 4 7 (-98411335247648) false = box26719_11_gram0_left := by decide +kernel

private def box26719_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26719Orientation.signs box26719_11_gram0_run0 0 0 4 7 (-98411335247648) true).map Grid.toRows)
private def box26719_11_gram0_right : Option (Grid 12) := box26719_11_gram0_rightRows.map Grid.ofRows
private theorem box26719_11_gram0_right_eq : splitChild? row26719Orientation.signs box26719_11_gram0_run0 0 0 4 7 (-98411335247648) true = box26719_11_gram0_right := by decide +kernel

private def box26719_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26719_11_gram0_left.bind (run row26719Orientation.signs 30 0x3240321042979281824132417480214042979253708142312140321042977194918442317480218098b4827491747081b48042977194b07474807180))).map Grid.toRows)
private def box26719_11_gram1_run0 : Option (Grid 12) := box26719_11_gram1_run0Rows.map Grid.ofRows
private theorem box26719_11_gram1_run0_eq : (box26719_11_gram0_left.bind (run row26719Orientation.signs 30 0x3240321042979281824132417480214042979253708142312140321042977194918442317480218098b4827491747081b48042977194b07474807180)) = box26719_11_gram1_run0 := by decide +kernel

private theorem box26719_11_gram1_run : box26719_11_gram0_left.bind (run row26719Orientation.signs 30 0x3240321042979281824132417480214042979253708142312140321042977194918442317480218098b4827491747081b48042977194b07474807180) = box26719_11_gram1_run0 :=
  box26719_11_gram1_run0_eq

def box26719_11_gram1 : Tree 12 := .close 30 0x3240321042979281824132417480214042979253708142312140321042977194918442317480218098b4827491747081b48042977194b07474807180
private theorem box26719_11_gram1_checked : box26719_11_gram1.checkToFrom row26719Orientation.signs (fun _ => false) box26719_11_gram0_left = true :=
  Tree.checkToFrom_close_eq box26719_11_gram1_run (by decide +kernel)

private theorem box26719_11_gram2_run : box26719_11_gram0_right.bind (run row26719Orientation.signs 0 0x0) = box26719_11_gram0_right :=
  run_from_zero row26719Orientation.signs 0 box26719_11_gram0_right

private def box26719_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26719Orientation.signs box26719_11_gram0_right 0 0 0 7 (94911140393541) false).map Grid.toRows)
private def box26719_11_gram2_left : Option (Grid 12) := box26719_11_gram2_leftRows.map Grid.ofRows
private theorem box26719_11_gram2_left_eq : splitChild? row26719Orientation.signs box26719_11_gram0_right 0 0 0 7 (94911140393541) false = box26719_11_gram2_left := by decide +kernel

private def box26719_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26719Orientation.signs box26719_11_gram0_right 0 0 0 7 (94911140393541) true).map Grid.toRows)
private def box26719_11_gram2_right : Option (Grid 12) := box26719_11_gram2_rightRows.map Grid.ofRows
private theorem box26719_11_gram2_right_eq : splitChild? row26719Orientation.signs box26719_11_gram0_right 0 0 0 7 (94911140393541) true = box26719_11_gram2_right := by decide +kernel

private def box26719_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26719_11_gram2_left.bind (run row26719Orientation.signs 32 0x3240321042b992b4b2743281423174b042b0b48021808270321070b8b081b1802180b175b043b0828231b521b580b180718087203210b287b175b38470828231b480718021808270874087203210b083b143b0827082823121803210b287b384b184823185215021b480218082303210b0828231218082303210b5a9b287218082708740))).map Grid.toRows)
private def box26719_11_gram3_run0 : Option (Grid 12) := box26719_11_gram3_run0Rows.map Grid.ofRows
private theorem box26719_11_gram3_run0_eq : (box26719_11_gram2_left.bind (run row26719Orientation.signs 32 0x3240321042b992b4b2743281423174b042b0b48021808270321070b8b081b1802180b175b043b0828231b521b580b180718087203210b287b175b38470828231b480718021808270874087203210b083b143b0827082823121803210b287b384b184823185215021b480218082303210b0828231218082303210b5a9b287218082708740)) = box26719_11_gram3_run0 := by decide +kernel

private def box26719_11_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26719_11_gram3_run0.bind (run row26719Orientation.signs 32 0x3240321042b992b4b2743281423174b042b0b48021808270321070b8b081b1802180b175b043b0828231b521b580b180718087203210b287b175b38470828231b4807180))).map Grid.toRows)
private def box26719_11_gram3_run32 : Option (Grid 12) := box26719_11_gram3_run32Rows.map Grid.ofRows
private theorem box26719_11_gram3_run32_eq : (box26719_11_gram3_run0.bind (run row26719Orientation.signs 32 0x3240321042b992b4b2743281423174b042b0b48021808270321070b8b081b1802180b175b043b0828231b521b580b180718087203210b287b175b38470828231b4807180)) = box26719_11_gram3_run32 := by decide +kernel

private def box26719_11_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26719_11_gram3_run32.bind (run row26719Orientation.signs 2 0x32403210))).map Grid.toRows)
private def box26719_11_gram3_run64 : Option (Grid 12) := box26719_11_gram3_run64Rows.map Grid.ofRows
private theorem box26719_11_gram3_run64_eq : (box26719_11_gram3_run32.bind (run row26719Orientation.signs 2 0x32403210)) = box26719_11_gram3_run64 := by decide +kernel

private theorem box26719_11_gram3_run : box26719_11_gram2_left.bind (run row26719Orientation.signs 66 0x3240321042b992b4b2743281423174b042b0b48021808270321070b8b081b1802180b175b043b0828231b521b580b180718087203210b287b175b38470828231b480718021808270874087203210b083b143b0827082823121803210b287b384b184823185215021b480218082303210b0828231218082303210b5a9b287218082708740) = box26719_11_gram3_run64 :=
  run_from_eq row26719Orientation.signs 32 34 0x3240321042b992b4b2743281423174b042b0b48021808270321070b8b081b1802180b175b043b0828231b521b580b180718087203210b287b175b38470828231b480718021808270874087203210b083b143b0827082823121803210b287b384b184823185215021b480218082303210b0828231218082303210b5a9b287218082708740 box26719_11_gram3_run0_eq (run_from_eq row26719Orientation.signs 32 2 0x3240321042b992b4b2743281423174b042b0b48021808270321070b8b081b1802180b175b043b0828231b521b580b180718087203210b287b175b38470828231b4807180 box26719_11_gram3_run32_eq (box26719_11_gram3_run64_eq))

def box26719_11_gram3 : Tree 12 := .close 66 0x3240321042b992b4b2743281423174b042b0b48021808270321070b8b081b1802180b175b043b0828231b521b580b180718087203210b287b175b38470828231b480718021808270874087203210b083b143b0827082823121803210b287b384b184823185215021b480218082303210b0828231218082303210b5a9b287218082708740
private theorem box26719_11_gram3_checked : box26719_11_gram3.checkToFrom row26719Orientation.signs (fun _ => false) box26719_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box26719_11_gram3_run (by decide +kernel)

private def box26719_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26719_11_gram2_right.bind (run row26719Orientation.signs 12 0x9084907298b070b990b8b098b094b980b4809840b0729072))).map Grid.toRows)
private def box26719_11_gram4_run0 : Option (Grid 12) := box26719_11_gram4_run0Rows.map Grid.ofRows
private theorem box26719_11_gram4_run0_eq : (box26719_11_gram2_right.bind (run row26719Orientation.signs 12 0x9084907298b070b990b8b098b094b980b4809840b0729072)) = box26719_11_gram4_run0 := by decide +kernel

private theorem box26719_11_gram4_run : box26719_11_gram2_right.bind (run row26719Orientation.signs 12 0x9084907298b070b990b8b098b094b980b4809840b0729072) = box26719_11_gram4_run0 :=
  box26719_11_gram4_run0_eq

def box26719_11_gram4 : Tree 12 := .close 12 0x9084907298b070b990b8b098b094b980b4809840b0729072
private theorem box26719_11_gram4_checked : box26719_11_gram4.checkToFrom row26719Orientation.signs (fun _ => false) box26719_11_gram2_right = true :=
  Tree.checkToFrom_close_eq box26719_11_gram4_run (by decide +kernel)

def box26719_11_gram2 : Tree 12 := .split 0 0x0 0 7 (94911140393541) box26719_11_gram3 box26719_11_gram4
private theorem box26719_11_gram2_checked : box26719_11_gram2.checkToFrom row26719Orientation.signs (fun _ => false) box26719_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box26719_11_gram2_run box26719_11_gram2_left_eq box26719_11_gram2_right_eq box26719_11_gram3_checked box26719_11_gram4_checked

def box26719_11_gram0 : Tree 12 := .split 18 0x321042b89184b083925321508230321098b4b384b4989043804370818041853150212150 4 7 (-98411335247648) box26719_11_gram1 box26719_11_gram2
private theorem box26719_11_gram0_checked : box26719_11_gram0.checkToFrom row26719Orientation.signs (fun _ => false) box26719_11_start = true :=
  Tree.checkToFrom_split_eq box26719_11_gram0_run box26719_11_gram0_left_eq box26719_11_gram0_right_eq box26719_11_gram1_checked box26719_11_gram2_checked

def box26719_11 : CoherenceTree 12 := .box box26719_11_gram0

theorem box26719_11_checked : box26719_11.withAngles row26719Pattern row26719Orientation.signs row26719Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26719Pattern) (s := row26719Orientation.signs) (cuts := row26719Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box26719_11_gram0)
    box26719_11_start_eq box26719_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
