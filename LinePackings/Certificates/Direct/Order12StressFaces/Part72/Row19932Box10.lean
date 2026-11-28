module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19932Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19932Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19932 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19932_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19932Pattern row19932Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box19932_10_start : Option (Grid 12) := box19932_10_startRows.map Grid.ofRows
private theorem box19932_10_start_eq : (some (angleStart row19932Pattern row19932Cuts (208221114021707, 208590549928640))) = box19932_10_start := by decide +kernel

private def box19932_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_10_start.bind (run row19932Orientation.signs 18 0x213032109074215390313210215365b293712130321086b963a791742153753121303210))).map Grid.toRows)
private def box19932_10_gram0_run0 : Option (Grid 12) := box19932_10_gram0_run0Rows.map Grid.ofRows
private theorem box19932_10_gram0_run0_eq : (box19932_10_start.bind (run row19932Orientation.signs 18 0x213032109074215390313210215365b293712130321086b963a791742153753121303210)) = box19932_10_gram0_run0 := by decide +kernel

private theorem box19932_10_gram0_run : box19932_10_start.bind (run row19932Orientation.signs 18 0x213032109074215390313210215365b293712130321086b963a791742153753121303210) = box19932_10_gram0_run0 :=
  box19932_10_gram0_run0_eq

private def box19932_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_10_gram0_run0 0 0 3 6 (102312193020560) false).map Grid.toRows)
private def box19932_10_gram0_left : Option (Grid 12) := box19932_10_gram0_leftRows.map Grid.ofRows
private theorem box19932_10_gram0_left_eq : splitChild? row19932Orientation.signs box19932_10_gram0_run0 0 0 3 6 (102312193020560) false = box19932_10_gram0_left := by decide +kernel

private def box19932_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_10_gram0_run0 0 0 3 6 (102312193020560) true).map Grid.toRows)
private def box19932_10_gram0_right : Option (Grid 12) := box19932_10_gram0_rightRows.map Grid.ofRows
private theorem box19932_10_gram0_right_eq : splitChild? row19932Orientation.signs box19932_10_gram0_run0 0 0 3 6 (102312193020560) true = box19932_10_gram0_right := by decide +kernel

private def box19932_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_10_gram0_left.bind (run row19932Orientation.signs 14 0x60526032321021532130321021535021213032106153215321303210))).map Grid.toRows)
private def box19932_10_gram1_run0 : Option (Grid 12) := box19932_10_gram1_run0Rows.map Grid.ofRows
private theorem box19932_10_gram1_run0_eq : (box19932_10_gram0_left.bind (run row19932Orientation.signs 14 0x60526032321021532130321021535021213032106153215321303210)) = box19932_10_gram1_run0 := by decide +kernel

private theorem box19932_10_gram1_run : box19932_10_gram0_left.bind (run row19932Orientation.signs 14 0x60526032321021532130321021535021213032106153215321303210) = box19932_10_gram1_run0 :=
  box19932_10_gram1_run0_eq

private def box19932_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_10_gram1_run0 0 0 0 6 (118084724772686) false).map Grid.toRows)
private def box19932_10_gram1_left : Option (Grid 12) := box19932_10_gram1_leftRows.map Grid.ofRows
private theorem box19932_10_gram1_left_eq : splitChild? row19932Orientation.signs box19932_10_gram1_run0 0 0 0 6 (118084724772686) false = box19932_10_gram1_left := by decide +kernel

private def box19932_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_10_gram1_run0 0 0 0 6 (118084724772686) true).map Grid.toRows)
private def box19932_10_gram1_right : Option (Grid 12) := box19932_10_gram1_rightRows.map Grid.ofRows
private theorem box19932_10_gram1_right_eq : splitChild? row19932Orientation.signs box19932_10_gram1_run0 0 0 0 6 (118084724772686) true = box19932_10_gram1_right := by decide +kernel

private def box19932_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_10_gram1_left.bind (run row19932Orientation.signs 32 0x504254616531543142314031649053606130431043a64296409660945063615390626532927153617261635143515031649053606130213032102196409660947253615390626032547192717561536172616351649064806130213032107253215360325361635186908490613021303210615321539062653292715361726163516130))).map Grid.toRows)
private def box19932_10_gram2_run0 : Option (Grid 12) := box19932_10_gram2_run0Rows.map Grid.ofRows
private theorem box19932_10_gram2_run0_eq : (box19932_10_gram1_left.bind (run row19932Orientation.signs 32 0x504254616531543142314031649053606130431043a64296409660945063615390626532927153617261635143515031649053606130213032102196409660947253615390626032547192717561536172616351649064806130213032107253215360325361635186908490613021303210615321539062653292715361726163516130)) = box19932_10_gram2_run0 := by decide +kernel

private def box19932_10_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_10_gram2_run0.bind (run row19932Orientation.signs 32 0x504254616531543142314031649053606130431043a642964096609450636153906265329271536172616351435150316490536061302130321021964096609472536153))).map Grid.toRows)
private def box19932_10_gram2_run32 : Option (Grid 12) := box19932_10_gram2_run32Rows.map Grid.ofRows
private theorem box19932_10_gram2_run32_eq : (box19932_10_gram2_run0.bind (run row19932Orientation.signs 32 0x504254616531543142314031649053606130431043a642964096609450636153906265329271536172616351435150316490536061302130321021964096609472536153)) = box19932_10_gram2_run32 := by decide +kernel

private def box19932_10_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_10_gram2_run32.bind (run row19932Orientation.signs 2 0x50425461))).map Grid.toRows)
private def box19932_10_gram2_run64 : Option (Grid 12) := box19932_10_gram2_run64Rows.map Grid.ofRows
private theorem box19932_10_gram2_run64_eq : (box19932_10_gram2_run32.bind (run row19932Orientation.signs 2 0x50425461)) = box19932_10_gram2_run64 := by decide +kernel

private theorem box19932_10_gram2_run : box19932_10_gram1_left.bind (run row19932Orientation.signs 66 0x504254616531543142314031649053606130431043a64296409660945063615390626532927153617261635143515031649053606130213032102196409660947253615390626032547192717561536172616351649064806130213032107253215360325361635186908490613021303210615321539062653292715361726163516130) = box19932_10_gram2_run64 :=
  run_from_eq row19932Orientation.signs 32 34 0x504254616531543142314031649053606130431043a64296409660945063615390626532927153617261635143515031649053606130213032102196409660947253615390626032547192717561536172616351649064806130213032107253215360325361635186908490613021303210615321539062653292715361726163516130 box19932_10_gram2_run0_eq (run_from_eq row19932Orientation.signs 32 2 0x504254616531543142314031649053606130431043a642964096609450636153906265329271536172616351435150316490536061302130321021964096609472536153 box19932_10_gram2_run32_eq (box19932_10_gram2_run64_eq))

def box19932_10_gram2 : Tree 12 := .close 66 0x504254616531543142314031649053606130431043a64296409660945063615390626532927153617261635143515031649053606130213032102196409660947253615390626032547192717561536172616351649064806130213032107253215360325361635186908490613021303210615321539062653292715361726163516130
private theorem box19932_10_gram2_checked : box19932_10_gram2.checkToFrom row19932Orientation.signs (fun _ => false) box19932_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box19932_10_gram2_run (by decide +kernel)

private theorem box19932_10_gram3_run : box19932_10_gram1_right.bind (run row19932Orientation.signs 0 0x0) = box19932_10_gram1_right :=
  run_from_zero row19932Orientation.signs 0 box19932_10_gram1_right

private def box19932_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_10_gram1_right 0 0 3 6 (64450177252509) false).map Grid.toRows)
private def box19932_10_gram3_left : Option (Grid 12) := box19932_10_gram3_leftRows.map Grid.ofRows
private theorem box19932_10_gram3_left_eq : splitChild? row19932Orientation.signs box19932_10_gram1_right 0 0 3 6 (64450177252509) false = box19932_10_gram3_left := by decide +kernel

private def box19932_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_10_gram1_right 0 0 3 6 (64450177252509) true).map Grid.toRows)
private def box19932_10_gram3_right : Option (Grid 12) := box19932_10_gram3_rightRows.map Grid.ofRows
private theorem box19932_10_gram3_right_eq : splitChild? row19932Orientation.signs box19932_10_gram1_right 0 0 3 6 (64450177252509) true = box19932_10_gram3_right := by decide +kernel

private def box19932_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_10_gram3_left.bind (run row19932Orientation.signs 4 0x7263706361526532))).map Grid.toRows)
private def box19932_10_gram4_run0 : Option (Grid 12) := box19932_10_gram4_run0Rows.map Grid.ofRows
private theorem box19932_10_gram4_run0_eq : (box19932_10_gram3_left.bind (run row19932Orientation.signs 4 0x7263706361526532)) = box19932_10_gram4_run0 := by decide +kernel

private theorem box19932_10_gram4_run : box19932_10_gram3_left.bind (run row19932Orientation.signs 4 0x7263706361526532) = box19932_10_gram4_run0 :=
  box19932_10_gram4_run0_eq

private def box19932_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_10_gram4_run0 0 0 0 6 (152426443905197) false).map Grid.toRows)
private def box19932_10_gram4_left : Option (Grid 12) := box19932_10_gram4_leftRows.map Grid.ofRows
private theorem box19932_10_gram4_left_eq : splitChild? row19932Orientation.signs box19932_10_gram4_run0 0 0 0 6 (152426443905197) false = box19932_10_gram4_left := by decide +kernel

private def box19932_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_10_gram4_run0 0 0 0 6 (152426443905197) true).map Grid.toRows)
private def box19932_10_gram4_right : Option (Grid 12) := box19932_10_gram4_rightRows.map Grid.ofRows
private theorem box19932_10_gram4_right_eq : splitChild? row19932Orientation.signs box19932_10_gram4_run0 0 0 0 6 (152426443905197) true = box19932_10_gram4_right := by decide +kernel

private def box19932_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_10_gram4_left.bind (run row19932Orientation.signs 12 0x917371909310917490749173719097409310906292717260))).map Grid.toRows)
private def box19932_10_gram5_run0 : Option (Grid 12) := box19932_10_gram5_run0Rows.map Grid.ofRows
private theorem box19932_10_gram5_run0_eq : (box19932_10_gram4_left.bind (run row19932Orientation.signs 12 0x917371909310917490749173719097409310906292717260)) = box19932_10_gram5_run0 := by decide +kernel

private theorem box19932_10_gram5_run : box19932_10_gram4_left.bind (run row19932Orientation.signs 12 0x917371909310917490749173719097409310906292717260) = box19932_10_gram5_run0 :=
  box19932_10_gram5_run0_eq

def box19932_10_gram5 : Tree 12 := .close 12 0x917371909310917490749173719097409310906292717260
private theorem box19932_10_gram5_checked : box19932_10_gram5.checkToFrom row19932Orientation.signs (fun _ => false) box19932_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box19932_10_gram5_run (by decide +kernel)

private def box19932_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_10_gram4_right.bind (run row19932Orientation.signs 15 0x653053106375605250212150753021305320321021965062927172606130))).map Grid.toRows)
private def box19932_10_gram6_run0 : Option (Grid 12) := box19932_10_gram6_run0Rows.map Grid.ofRows
private theorem box19932_10_gram6_run0_eq : (box19932_10_gram4_right.bind (run row19932Orientation.signs 15 0x653053106375605250212150753021305320321021965062927172606130)) = box19932_10_gram6_run0 := by decide +kernel

private theorem box19932_10_gram6_run : box19932_10_gram4_right.bind (run row19932Orientation.signs 15 0x653053106375605250212150753021305320321021965062927172606130) = box19932_10_gram6_run0 :=
  box19932_10_gram6_run0_eq

def box19932_10_gram6 : Tree 12 := .close 15 0x653053106375605250212150753021305320321021965062927172606130
private theorem box19932_10_gram6_checked : box19932_10_gram6.checkToFrom row19932Orientation.signs (fun _ => false) box19932_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box19932_10_gram6_run (by decide +kernel)

def box19932_10_gram4 : Tree 12 := .split 4 0x7263706361526532 0 6 (152426443905197) box19932_10_gram5 box19932_10_gram6
private theorem box19932_10_gram4_checked : box19932_10_gram4.checkToFrom row19932Orientation.signs (fun _ => false) box19932_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box19932_10_gram4_run box19932_10_gram4_left_eq box19932_10_gram4_right_eq box19932_10_gram5_checked box19932_10_gram6_checked

private def box19932_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_10_gram3_right.bind (run row19932Orientation.signs 5 0x53626532321021535362))).map Grid.toRows)
private def box19932_10_gram7_run0 : Option (Grid 12) := box19932_10_gram7_run0Rows.map Grid.ofRows
private theorem box19932_10_gram7_run0_eq : (box19932_10_gram3_right.bind (run row19932Orientation.signs 5 0x53626532321021535362)) = box19932_10_gram7_run0 := by decide +kernel

private theorem box19932_10_gram7_run : box19932_10_gram3_right.bind (run row19932Orientation.signs 5 0x53626532321021535362) = box19932_10_gram7_run0 :=
  box19932_10_gram7_run0_eq

def box19932_10_gram7 : Tree 12 := .close 5 0x53626532321021535362
private theorem box19932_10_gram7_checked : box19932_10_gram7.checkToFrom row19932Orientation.signs (fun _ => false) box19932_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box19932_10_gram7_run (by decide +kernel)

def box19932_10_gram3 : Tree 12 := .split 0 0x0 3 6 (64450177252509) box19932_10_gram4 box19932_10_gram7
private theorem box19932_10_gram3_checked : box19932_10_gram3.checkToFrom row19932Orientation.signs (fun _ => false) box19932_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box19932_10_gram3_run box19932_10_gram3_left_eq box19932_10_gram3_right_eq box19932_10_gram4_checked box19932_10_gram7_checked

def box19932_10_gram1 : Tree 12 := .split 14 0x60526032321021532130321021535021213032106153215321303210 0 6 (118084724772686) box19932_10_gram2 box19932_10_gram3
private theorem box19932_10_gram1_checked : box19932_10_gram1.checkToFrom row19932Orientation.signs (fun _ => false) box19932_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box19932_10_gram1_run box19932_10_gram1_left_eq box19932_10_gram1_right_eq box19932_10_gram2_checked box19932_10_gram3_checked

private def box19932_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_10_gram0_right.bind (run row19932Orientation.signs 21 0x605265325361605165315031502121306120321063a7a376615321535362605265326032502121303210))).map Grid.toRows)
private def box19932_10_gram8_run0 : Option (Grid 12) := box19932_10_gram8_run0Rows.map Grid.ofRows
private theorem box19932_10_gram8_run0_eq : (box19932_10_gram0_right.bind (run row19932Orientation.signs 21 0x605265325361605165315031502121306120321063a7a376615321535362605265326032502121303210)) = box19932_10_gram8_run0 := by decide +kernel

private theorem box19932_10_gram8_run : box19932_10_gram0_right.bind (run row19932Orientation.signs 21 0x605265325361605165315031502121306120321063a7a376615321535362605265326032502121303210) = box19932_10_gram8_run0 :=
  box19932_10_gram8_run0_eq

def box19932_10_gram8 : Tree 12 := .close 21 0x605265325361605165315031502121306120321063a7a376615321535362605265326032502121303210
private theorem box19932_10_gram8_checked : box19932_10_gram8.checkToFrom row19932Orientation.signs (fun _ => false) box19932_10_gram0_right = true :=
  Tree.checkToFrom_close_eq box19932_10_gram8_run (by decide +kernel)

def box19932_10_gram0 : Tree 12 := .split 18 0x213032109074215390313210215365b293712130321086b963a791742153753121303210 3 6 (102312193020560) box19932_10_gram1 box19932_10_gram8
private theorem box19932_10_gram0_checked : box19932_10_gram0.checkToFrom row19932Orientation.signs (fun _ => false) box19932_10_start = true :=
  Tree.checkToFrom_split_eq box19932_10_gram0_run box19932_10_gram0_left_eq box19932_10_gram0_right_eq box19932_10_gram1_checked box19932_10_gram8_checked

def box19932_10 : CoherenceTree 12 := .box box19932_10_gram0

theorem box19932_10_checked : box19932_10.withAngles row19932Pattern row19932Orientation.signs row19932Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19932Pattern) (s := row19932Orientation.signs) (cuts := row19932Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box19932_10_gram0)
    box19932_10_start_eq box19932_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
