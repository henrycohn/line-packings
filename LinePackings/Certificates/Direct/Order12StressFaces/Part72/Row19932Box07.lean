module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19932Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19932Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19932 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19932_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19932Pattern row19932Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box19932_7_start : Option (Grid 12) := box19932_7_startRows.map Grid.ofRows
private theorem box19932_7_start_eq : (some (angleStart row19932Pattern row19932Cuts (207112806300908, 207482242207841))) = box19932_7_start := by decide +kernel

private def box19932_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_7_start.bind (run row19932Orientation.signs 26 0x2153213032102153213032102153213032102153213032109074215365b290412130321086b9b9a763a7a9749174215375312130))).map Grid.toRows)
private def box19932_7_gram0_run0 : Option (Grid 12) := box19932_7_gram0_run0Rows.map Grid.ofRows
private theorem box19932_7_gram0_run0_eq : (box19932_7_start.bind (run row19932Orientation.signs 26 0x2153213032102153213032102153213032102153213032109074215365b290412130321086b9b9a763a7a9749174215375312130)) = box19932_7_gram0_run0 := by decide +kernel

private theorem box19932_7_gram0_run : box19932_7_start.bind (run row19932Orientation.signs 26 0x2153213032102153213032102153213032102153213032109074215365b290412130321086b9b9a763a7a9749174215375312130) = box19932_7_gram0_run0 :=
  box19932_7_gram0_run0_eq

private def box19932_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_7_gram0_run0 0 0 3 6 (99932984032999) false).map Grid.toRows)
private def box19932_7_gram0_left : Option (Grid 12) := box19932_7_gram0_leftRows.map Grid.ofRows
private theorem box19932_7_gram0_left_eq : splitChild? row19932Orientation.signs box19932_7_gram0_run0 0 0 3 6 (99932984032999) false = box19932_7_gram0_left := by decide +kernel

private def box19932_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_7_gram0_run0 0 0 3 6 (99932984032999) true).map Grid.toRows)
private def box19932_7_gram0_right : Option (Grid 12) := box19932_7_gram0_rightRows.map Grid.ofRows
private theorem box19932_7_gram0_right_eq : splitChild? row19932Orientation.signs box19932_7_gram0_run0 0 0 3 6 (99932984032999) true = box19932_7_gram0_right := by decide +kernel

private def box19932_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_7_gram0_left.bind (run row19932Orientation.signs 12 0x927160323210215361526532213032107253215321303210))).map Grid.toRows)
private def box19932_7_gram1_run0 : Option (Grid 12) := box19932_7_gram1_run0Rows.map Grid.ofRows
private theorem box19932_7_gram1_run0_eq : (box19932_7_gram0_left.bind (run row19932Orientation.signs 12 0x927160323210215361526532213032107253215321303210)) = box19932_7_gram1_run0 := by decide +kernel

private theorem box19932_7_gram1_run : box19932_7_gram0_left.bind (run row19932Orientation.signs 12 0x927160323210215361526532213032107253215321303210) = box19932_7_gram1_run0 :=
  box19932_7_gram1_run0_eq

private def box19932_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_7_gram1_run0 0 0 0 6 (116411277512109) false).map Grid.toRows)
private def box19932_7_gram1_left : Option (Grid 12) := box19932_7_gram1_leftRows.map Grid.ofRows
private theorem box19932_7_gram1_left_eq : splitChild? row19932Orientation.signs box19932_7_gram1_run0 0 0 0 6 (116411277512109) false = box19932_7_gram1_left := by decide +kernel

private def box19932_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_7_gram1_run0 0 0 0 6 (116411277512109) true).map Grid.toRows)
private def box19932_7_gram1_right : Option (Grid 12) := box19932_7_gram1_rightRows.map Grid.ofRows
private theorem box19932_7_gram1_right_eq : splitChild? row19932Orientation.signs box19932_7_gram1_run0 0 0 0 6 (116411277512109) true = box19932_7_gram1_right := by decide +kernel

private def box19932_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_7_gram1_left.bind (run row19932Orientation.signs 31 0xa430431040966475a0946094a074906265324391547175616351753143a053606130931032102196a096a076709460946153906292717261635164806130))).map Grid.toRows)
private def box19932_7_gram2_run0 : Option (Grid 12) := box19932_7_gram2_run0Rows.map Grid.ofRows
private theorem box19932_7_gram2_run0_eq : (box19932_7_gram1_left.bind (run row19932Orientation.signs 31 0xa430431040966475a0946094a074906265324391547175616351753143a053606130931032102196a096a076709460946153906292717261635164806130)) = box19932_7_gram2_run0 := by decide +kernel

private theorem box19932_7_gram2_run : box19932_7_gram1_left.bind (run row19932Orientation.signs 31 0xa430431040966475a0946094a074906265324391547175616351753143a053606130931032102196a096a076709460946153906292717261635164806130) = box19932_7_gram2_run0 :=
  box19932_7_gram2_run0_eq

def box19932_7_gram2 : Tree 12 := .close 31 0xa430431040966475a0946094a074906265324391547175616351753143a053606130931032102196a096a076709460946153906292717261635164806130
private theorem box19932_7_gram2_checked : box19932_7_gram2.checkToFrom row19932Orientation.signs (fun _ => false) box19932_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box19932_7_gram2_run (by decide +kernel)

private theorem box19932_7_gram3_run : box19932_7_gram1_right.bind (run row19932Orientation.signs 0 0x0) = box19932_7_gram1_right :=
  run_from_zero row19932Orientation.signs 0 box19932_7_gram1_right

private def box19932_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_7_gram1_right 0 0 3 6 (61625195447456) false).map Grid.toRows)
private def box19932_7_gram3_left : Option (Grid 12) := box19932_7_gram3_leftRows.map Grid.ofRows
private theorem box19932_7_gram3_left_eq : splitChild? row19932Orientation.signs box19932_7_gram1_right 0 0 3 6 (61625195447456) false = box19932_7_gram3_left := by decide +kernel

private def box19932_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_7_gram1_right 0 0 3 6 (61625195447456) true).map Grid.toRows)
private def box19932_7_gram3_right : Option (Grid 12) := box19932_7_gram3_rightRows.map Grid.ofRows
private theorem box19932_7_gram3_right_eq : splitChild? row19932Orientation.signs box19932_7_gram1_right 0 0 3 6 (61625195447456) true = box19932_7_gram3_right := by decide +kernel

private def box19932_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_7_gram3_left.bind (run row19932Orientation.signs 5 0xb1656153605265325021))).map Grid.toRows)
private def box19932_7_gram4_run0 : Option (Grid 12) := box19932_7_gram4_run0Rows.map Grid.ofRows
private theorem box19932_7_gram4_run0_eq : (box19932_7_gram3_left.bind (run row19932Orientation.signs 5 0xb1656153605265325021)) = box19932_7_gram4_run0 := by decide +kernel

private theorem box19932_7_gram4_run : box19932_7_gram3_left.bind (run row19932Orientation.signs 5 0xb1656153605265325021) = box19932_7_gram4_run0 :=
  box19932_7_gram4_run0_eq

private def box19932_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_7_gram4_run0 0 0 0 6 (150423427876818) false).map Grid.toRows)
private def box19932_7_gram4_left : Option (Grid 12) := box19932_7_gram4_leftRows.map Grid.ofRows
private theorem box19932_7_gram4_left_eq : splitChild? row19932Orientation.signs box19932_7_gram4_run0 0 0 0 6 (150423427876818) false = box19932_7_gram4_left := by decide +kernel

private def box19932_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_7_gram4_run0 0 0 0 6 (150423427876818) true).map Grid.toRows)
private def box19932_7_gram4_right : Option (Grid 12) := box19932_7_gram4_rightRows.map Grid.ofRows
private theorem box19932_7_gram4_right_eq : splitChild? row19932Orientation.signs box19932_7_gram4_run0 0 0 0 6 (150423427876818) true = box19932_7_gram4_right := by decide +kernel

private def box19932_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_7_gram4_left.bind (run row19932Orientation.signs 7 0x9130931093b8b3659062b9616130))).map Grid.toRows)
private def box19932_7_gram5_run0 : Option (Grid 12) := box19932_7_gram5_run0Rows.map Grid.ofRows
private theorem box19932_7_gram5_run0_eq : (box19932_7_gram4_left.bind (run row19932Orientation.signs 7 0x9130931093b8b3659062b9616130)) = box19932_7_gram5_run0 := by decide +kernel

private theorem box19932_7_gram5_run : box19932_7_gram4_left.bind (run row19932Orientation.signs 7 0x9130931093b8b3659062b9616130) = box19932_7_gram5_run0 :=
  box19932_7_gram5_run0_eq

def box19932_7_gram5 : Tree 12 := .close 7 0x9130931093b8b3659062b9616130
private theorem box19932_7_gram5_checked : box19932_7_gram5.checkToFrom row19932Orientation.signs (fun _ => false) box19932_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box19932_7_gram5_run (by decide +kernel)

private def box19932_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_7_gram4_right.bind (run row19932Orientation.signs 21 0xb398b36593626532b961325192312150213053209310321093b82196b365b165906250626152b9616130))).map Grid.toRows)
private def box19932_7_gram6_run0 : Option (Grid 12) := box19932_7_gram6_run0Rows.map Grid.ofRows
private theorem box19932_7_gram6_run0_eq : (box19932_7_gram4_right.bind (run row19932Orientation.signs 21 0xb398b36593626532b961325192312150213053209310321093b82196b365b165906250626152b9616130)) = box19932_7_gram6_run0 := by decide +kernel

private theorem box19932_7_gram6_run : box19932_7_gram4_right.bind (run row19932Orientation.signs 21 0xb398b36593626532b961325192312150213053209310321093b82196b365b165906250626152b9616130) = box19932_7_gram6_run0 :=
  box19932_7_gram6_run0_eq

def box19932_7_gram6 : Tree 12 := .close 21 0xb398b36593626532b961325192312150213053209310321093b82196b365b165906250626152b9616130
private theorem box19932_7_gram6_checked : box19932_7_gram6.checkToFrom row19932Orientation.signs (fun _ => false) box19932_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box19932_7_gram6_run (by decide +kernel)

def box19932_7_gram4 : Tree 12 := .split 5 0xb1656153605265325021 0 6 (150423427876818) box19932_7_gram5 box19932_7_gram6
private theorem box19932_7_gram4_checked : box19932_7_gram4.checkToFrom row19932Orientation.signs (fun _ => false) box19932_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box19932_7_gram4_run box19932_7_gram4_left_eq box19932_7_gram4_right_eq box19932_7_gram5_checked box19932_7_gram6_checked

private def box19932_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_7_gram3_right.bind (run row19932Orientation.signs 8 0x91626152653221303210219661535362))).map Grid.toRows)
private def box19932_7_gram7_run0 : Option (Grid 12) := box19932_7_gram7_run0Rows.map Grid.ofRows
private theorem box19932_7_gram7_run0_eq : (box19932_7_gram3_right.bind (run row19932Orientation.signs 8 0x91626152653221303210219661535362)) = box19932_7_gram7_run0 := by decide +kernel

private theorem box19932_7_gram7_run : box19932_7_gram3_right.bind (run row19932Orientation.signs 8 0x91626152653221303210219661535362) = box19932_7_gram7_run0 :=
  box19932_7_gram7_run0_eq

def box19932_7_gram7 : Tree 12 := .close 8 0x91626152653221303210219661535362
private theorem box19932_7_gram7_checked : box19932_7_gram7.checkToFrom row19932Orientation.signs (fun _ => false) box19932_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box19932_7_gram7_run (by decide +kernel)

def box19932_7_gram3 : Tree 12 := .split 0 0x0 3 6 (61625195447456) box19932_7_gram4 box19932_7_gram7
private theorem box19932_7_gram3_checked : box19932_7_gram3.checkToFrom row19932Orientation.signs (fun _ => false) box19932_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box19932_7_gram3_run box19932_7_gram3_left_eq box19932_7_gram3_right_eq box19932_7_gram4_checked box19932_7_gram7_checked

def box19932_7_gram1 : Tree 12 := .split 12 0x927160323210215361526532213032107253215321303210 0 6 (116411277512109) box19932_7_gram2 box19932_7_gram3
private theorem box19932_7_gram1_checked : box19932_7_gram1.checkToFrom row19932Orientation.signs (fun _ => false) box19932_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box19932_7_gram1_run box19932_7_gram1_left_eq box19932_7_gram1_right_eq box19932_7_gram2_checked box19932_7_gram3_checked

private def box19932_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_7_gram0_right.bind (run row19932Orientation.signs 15 0x926192312130612032106153215393625362605265326032502121303210))).map Grid.toRows)
private def box19932_7_gram8_run0 : Option (Grid 12) := box19932_7_gram8_run0Rows.map Grid.ofRows
private theorem box19932_7_gram8_run0_eq : (box19932_7_gram0_right.bind (run row19932Orientation.signs 15 0x926192312130612032106153215393625362605265326032502121303210)) = box19932_7_gram8_run0 := by decide +kernel

private theorem box19932_7_gram8_run : box19932_7_gram0_right.bind (run row19932Orientation.signs 15 0x926192312130612032106153215393625362605265326032502121303210) = box19932_7_gram8_run0 :=
  box19932_7_gram8_run0_eq

def box19932_7_gram8 : Tree 12 := .close 15 0x926192312130612032106153215393625362605265326032502121303210
private theorem box19932_7_gram8_checked : box19932_7_gram8.checkToFrom row19932Orientation.signs (fun _ => false) box19932_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box19932_7_gram8_run (by decide +kernel)

def box19932_7_gram0 : Tree 12 := .split 26 0x2153213032102153213032102153213032102153213032109074215365b290412130321086b9b9a763a7a9749174215375312130 3 6 (99932984032999) box19932_7_gram1 box19932_7_gram8
private theorem box19932_7_gram0_checked : box19932_7_gram0.checkToFrom row19932Orientation.signs (fun _ => false) box19932_7_start = true :=
  Tree.checkToFrom_split_eq box19932_7_gram0_run box19932_7_gram0_left_eq box19932_7_gram0_right_eq box19932_7_gram1_checked box19932_7_gram8_checked

def box19932_7 : CoherenceTree 12 := .box box19932_7_gram0

theorem box19932_7_checked : box19932_7.withAngles row19932Pattern row19932Orientation.signs row19932Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19932Pattern) (s := row19932Orientation.signs) (cuts := row19932Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box19932_7_gram0)
    box19932_7_start_eq box19932_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
