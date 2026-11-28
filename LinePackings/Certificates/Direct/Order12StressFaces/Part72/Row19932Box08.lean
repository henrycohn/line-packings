module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19932Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19932Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19932 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19932_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19932Pattern row19932Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box19932_8_start : Option (Grid 12) := box19932_8_startRows.map Grid.ofRows
private theorem box19932_8_start_eq : (some (angleStart row19932Pattern row19932Cuts (207482242207841, 207851678114774))) = box19932_8_start := by decide +kernel

private def box19932_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_8_start.bind (run row19932Orientation.signs 27 0x2130321021532130321021532130321021538490213032109074215390412130321086b9b9a763a7a9749174215365b2753121303210))).map Grid.toRows)
private def box19932_8_gram0_run0 : Option (Grid 12) := box19932_8_gram0_run0Rows.map Grid.ofRows
private theorem box19932_8_gram0_run0_eq : (box19932_8_start.bind (run row19932Orientation.signs 27 0x2130321021532130321021532130321021538490213032109074215390412130321086b9b9a763a7a9749174215365b2753121303210)) = box19932_8_gram0_run0 := by decide +kernel

private theorem box19932_8_gram0_run : box19932_8_start.bind (run row19932Orientation.signs 27 0x2130321021532130321021532130321021538490213032109074215390412130321086b9b9a763a7a9749174215365b2753121303210) = box19932_8_gram0_run0 :=
  box19932_8_gram0_run0_eq

private def box19932_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_8_gram0_run0 0 0 3 6 (100724898904024) false).map Grid.toRows)
private def box19932_8_gram0_left : Option (Grid 12) := box19932_8_gram0_leftRows.map Grid.ofRows
private theorem box19932_8_gram0_left_eq : splitChild? row19932Orientation.signs box19932_8_gram0_run0 0 0 3 6 (100724898904024) false = box19932_8_gram0_left := by decide +kernel

private def box19932_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_8_gram0_run0 0 0 3 6 (100724898904024) true).map Grid.toRows)
private def box19932_8_gram0_right : Option (Grid 12) := box19932_8_gram0_rightRows.map Grid.ofRows
private theorem box19932_8_gram0_right_eq : splitChild? row19932Orientation.signs box19932_8_gram0_run0 0 0 3 6 (100724898904024) true = box19932_8_gram0_right := by decide +kernel

private def box19932_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_8_gram0_left.bind (run row19932Orientation.signs 14 0x60526032321072532153213032102153213032102153502121303210))).map Grid.toRows)
private def box19932_8_gram1_run0 : Option (Grid 12) := box19932_8_gram1_run0Rows.map Grid.ofRows
private theorem box19932_8_gram1_run0_eq : (box19932_8_gram0_left.bind (run row19932Orientation.signs 14 0x60526032321072532153213032102153213032102153502121303210)) = box19932_8_gram1_run0 := by decide +kernel

private theorem box19932_8_gram1_run : box19932_8_gram0_left.bind (run row19932Orientation.signs 14 0x60526032321072532153213032102153213032102153502121303210) = box19932_8_gram1_run0 :=
  box19932_8_gram1_run0_eq

private def box19932_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_8_gram1_run0 0 0 0 6 (116969413741145) false).map Grid.toRows)
private def box19932_8_gram1_left : Option (Grid 12) := box19932_8_gram1_leftRows.map Grid.ofRows
private theorem box19932_8_gram1_left_eq : splitChild? row19932Orientation.signs box19932_8_gram1_run0 0 0 0 6 (116969413741145) false = box19932_8_gram1_left := by decide +kernel

private def box19932_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_8_gram1_run0 0 0 0 6 (116969413741145) true).map Grid.toRows)
private def box19932_8_gram1_right : Option (Grid 12) := box19932_8_gram1_rightRows.map Grid.ofRows
private theorem box19932_8_gram1_right_eq : splitChild? row19932Orientation.signs box19932_8_gram1_run0 0 0 0 6 (116969413741145) true = box19932_8_gram1_right := by decide +kernel

private def box19932_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_8_gram1_left.bind (run row19932Orientation.signs 32 0xa6436490431040966475609490626532439154719271756163517531648053607260613021309310321021967094609461539062653292717261635164806130))).map Grid.toRows)
private def box19932_8_gram2_run0 : Option (Grid 12) := box19932_8_gram2_run0Rows.map Grid.ofRows
private theorem box19932_8_gram2_run0_eq : (box19932_8_gram1_left.bind (run row19932Orientation.signs 32 0xa6436490431040966475609490626532439154719271756163517531648053607260613021309310321021967094609461539062653292717261635164806130)) = box19932_8_gram2_run0 := by decide +kernel

private theorem box19932_8_gram2_run : box19932_8_gram1_left.bind (run row19932Orientation.signs 32 0xa6436490431040966475609490626532439154719271756163517531648053607260613021309310321021967094609461539062653292717261635164806130) = box19932_8_gram2_run0 :=
  box19932_8_gram2_run0_eq

def box19932_8_gram2 : Tree 12 := .close 32 0xa6436490431040966475609490626532439154719271756163517531648053607260613021309310321021967094609461539062653292717261635164806130
private theorem box19932_8_gram2_checked : box19932_8_gram2.checkToFrom row19932Orientation.signs (fun _ => false) box19932_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box19932_8_gram2_run (by decide +kernel)

private theorem box19932_8_gram3_run : box19932_8_gram1_right.bind (run row19932Orientation.signs 0 0x0) = box19932_8_gram1_right :=
  run_from_zero row19932Orientation.signs 0 box19932_8_gram1_right

private def box19932_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_8_gram1_right 0 0 3 6 (62565308884137) false).map Grid.toRows)
private def box19932_8_gram3_left : Option (Grid 12) := box19932_8_gram3_leftRows.map Grid.ofRows
private theorem box19932_8_gram3_left_eq : splitChild? row19932Orientation.signs box19932_8_gram1_right 0 0 3 6 (62565308884137) false = box19932_8_gram3_left := by decide +kernel

private def box19932_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_8_gram1_right 0 0 3 6 (62565308884137) true).map Grid.toRows)
private def box19932_8_gram3_right : Option (Grid 12) := box19932_8_gram3_rightRows.map Grid.ofRows
private theorem box19932_8_gram3_right_eq : splitChild? row19932Orientation.signs box19932_8_gram1_right 0 0 3 6 (62565308884137) true = box19932_8_gram3_right := by decide +kernel

private def box19932_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_8_gram3_left.bind (run row19932Orientation.signs 3 0x706361526532))).map Grid.toRows)
private def box19932_8_gram4_run0 : Option (Grid 12) := box19932_8_gram4_run0Rows.map Grid.ofRows
private theorem box19932_8_gram4_run0_eq : (box19932_8_gram3_left.bind (run row19932Orientation.signs 3 0x706361526532)) = box19932_8_gram4_run0 := by decide +kernel

private theorem box19932_8_gram4_run : box19932_8_gram3_left.bind (run row19932Orientation.signs 3 0x706361526532) = box19932_8_gram4_run0 :=
  box19932_8_gram4_run0_eq

private def box19932_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_8_gram4_run0 0 0 0 6 (151153497276425) false).map Grid.toRows)
private def box19932_8_gram4_left : Option (Grid 12) := box19932_8_gram4_leftRows.map Grid.ofRows
private theorem box19932_8_gram4_left_eq : splitChild? row19932Orientation.signs box19932_8_gram4_run0 0 0 0 6 (151153497276425) false = box19932_8_gram4_left := by decide +kernel

private def box19932_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_8_gram4_run0 0 0 0 6 (151153497276425) true).map Grid.toRows)
private def box19932_8_gram4_right : Option (Grid 12) := box19932_8_gram4_rightRows.map Grid.ofRows
private theorem box19932_8_gram4_right_eq : splitChild? row19932Orientation.signs box19932_8_gram4_run0 0 0 0 6 (151153497276425) true = box19932_8_gram4_right := by decide +kernel

private def box19932_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_8_gram4_left.bind (run row19932Orientation.signs 8 0x91749173719097409310906292717260))).map Grid.toRows)
private def box19932_8_gram5_run0 : Option (Grid 12) := box19932_8_gram5_run0Rows.map Grid.ofRows
private theorem box19932_8_gram5_run0_eq : (box19932_8_gram4_left.bind (run row19932Orientation.signs 8 0x91749173719097409310906292717260)) = box19932_8_gram5_run0 := by decide +kernel

private theorem box19932_8_gram5_run : box19932_8_gram4_left.bind (run row19932Orientation.signs 8 0x91749173719097409310906292717260) = box19932_8_gram5_run0 :=
  box19932_8_gram5_run0_eq

def box19932_8_gram5 : Tree 12 := .close 8 0x91749173719097409310906292717260
private theorem box19932_8_gram5_checked : box19932_8_gram5.checkToFrom row19932Orientation.signs (fun _ => false) box19932_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box19932_8_gram5_run (by decide +kernel)

private def box19932_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_8_gram4_right.bind (run row19932Orientation.signs 20 0x931093b8b3659062605265329271b96132515021726021502130532032102196b165506292716130))).map Grid.toRows)
private def box19932_8_gram6_run0 : Option (Grid 12) := box19932_8_gram6_run0Rows.map Grid.ofRows
private theorem box19932_8_gram6_run0_eq : (box19932_8_gram4_right.bind (run row19932Orientation.signs 20 0x931093b8b3659062605265329271b96132515021726021502130532032102196b165506292716130)) = box19932_8_gram6_run0 := by decide +kernel

private theorem box19932_8_gram6_run : box19932_8_gram4_right.bind (run row19932Orientation.signs 20 0x931093b8b3659062605265329271b96132515021726021502130532032102196b165506292716130) = box19932_8_gram6_run0 :=
  box19932_8_gram6_run0_eq

def box19932_8_gram6 : Tree 12 := .close 20 0x931093b8b3659062605265329271b96132515021726021502130532032102196b165506292716130
private theorem box19932_8_gram6_checked : box19932_8_gram6.checkToFrom row19932Orientation.signs (fun _ => false) box19932_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box19932_8_gram6_run (by decide +kernel)

def box19932_8_gram4 : Tree 12 := .split 3 0x706361526532 0 6 (151153497276425) box19932_8_gram5 box19932_8_gram6
private theorem box19932_8_gram4_checked : box19932_8_gram4.checkToFrom row19932Orientation.signs (fun _ => false) box19932_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box19932_8_gram4_run box19932_8_gram4_left_eq box19932_8_gram4_right_eq box19932_8_gram5_checked box19932_8_gram6_checked

private def box19932_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_8_gram3_right.bind (run row19932Orientation.signs 5 0x53626532321021535362))).map Grid.toRows)
private def box19932_8_gram7_run0 : Option (Grid 12) := box19932_8_gram7_run0Rows.map Grid.ofRows
private theorem box19932_8_gram7_run0_eq : (box19932_8_gram3_right.bind (run row19932Orientation.signs 5 0x53626532321021535362)) = box19932_8_gram7_run0 := by decide +kernel

private theorem box19932_8_gram7_run : box19932_8_gram3_right.bind (run row19932Orientation.signs 5 0x53626532321021535362) = box19932_8_gram7_run0 :=
  box19932_8_gram7_run0_eq

def box19932_8_gram7 : Tree 12 := .close 5 0x53626532321021535362
private theorem box19932_8_gram7_checked : box19932_8_gram7.checkToFrom row19932Orientation.signs (fun _ => false) box19932_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box19932_8_gram7_run (by decide +kernel)

def box19932_8_gram3 : Tree 12 := .split 0 0x0 3 6 (62565308884137) box19932_8_gram4 box19932_8_gram7
private theorem box19932_8_gram3_checked : box19932_8_gram3.checkToFrom row19932Orientation.signs (fun _ => false) box19932_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box19932_8_gram3_run box19932_8_gram3_left_eq box19932_8_gram3_right_eq box19932_8_gram4_checked box19932_8_gram7_checked

def box19932_8_gram1 : Tree 12 := .split 14 0x60526032321072532153213032102153213032102153502121303210 0 6 (116969413741145) box19932_8_gram2 box19932_8_gram3
private theorem box19932_8_gram1_checked : box19932_8_gram1.checkToFrom row19932Orientation.signs (fun _ => false) box19932_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box19932_8_gram1_run box19932_8_gram1_left_eq box19932_8_gram1_right_eq box19932_8_gram2_checked box19932_8_gram3_checked

private def box19932_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_8_gram0_right.bind (run row19932Orientation.signs 17 0x72919761926172612130612032106153215353626052653260329271502121303210))).map Grid.toRows)
private def box19932_8_gram8_run0 : Option (Grid 12) := box19932_8_gram8_run0Rows.map Grid.ofRows
private theorem box19932_8_gram8_run0_eq : (box19932_8_gram0_right.bind (run row19932Orientation.signs 17 0x72919761926172612130612032106153215353626052653260329271502121303210)) = box19932_8_gram8_run0 := by decide +kernel

private theorem box19932_8_gram8_run : box19932_8_gram0_right.bind (run row19932Orientation.signs 17 0x72919761926172612130612032106153215353626052653260329271502121303210) = box19932_8_gram8_run0 :=
  box19932_8_gram8_run0_eq

def box19932_8_gram8 : Tree 12 := .close 17 0x72919761926172612130612032106153215353626052653260329271502121303210
private theorem box19932_8_gram8_checked : box19932_8_gram8.checkToFrom row19932Orientation.signs (fun _ => false) box19932_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box19932_8_gram8_run (by decide +kernel)

def box19932_8_gram0 : Tree 12 := .split 27 0x2130321021532130321021532130321021538490213032109074215390412130321086b9b9a763a7a9749174215365b2753121303210 3 6 (100724898904024) box19932_8_gram1 box19932_8_gram8
private theorem box19932_8_gram0_checked : box19932_8_gram0.checkToFrom row19932Orientation.signs (fun _ => false) box19932_8_start = true :=
  Tree.checkToFrom_split_eq box19932_8_gram0_run box19932_8_gram0_left_eq box19932_8_gram0_right_eq box19932_8_gram1_checked box19932_8_gram8_checked

def box19932_8 : CoherenceTree 12 := .box box19932_8_gram0

theorem box19932_8_checked : box19932_8.withAngles row19932Pattern row19932Orientation.signs row19932Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19932Pattern) (s := row19932Orientation.signs) (cuts := row19932Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box19932_8_gram0)
    box19932_8_start_eq box19932_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
