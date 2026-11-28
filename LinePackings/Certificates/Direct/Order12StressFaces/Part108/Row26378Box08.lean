module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26378Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26378Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26378 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26378_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26378Pattern row26378Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box26378_8_start : Option (Grid 12) := box26378_8_startRows.map Grid.ofRows
private theorem box26378_8_start_eq : (some (angleStart row26378Pattern row26378Cuts (208221114021707, 208590549928640))) = box26378_8_start := by decide +kernel

private def box26378_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_8_start.bind (run row26378Orientation.signs 15 0x3210a2977395a041b39892a7a29773a5a04354a15461b26152615061a341))).map Grid.toRows)
private def box26378_8_gram0_run0 : Option (Grid 12) := box26378_8_gram0_run0Rows.map Grid.ofRows
private theorem box26378_8_gram0_run0_eq : (box26378_8_start.bind (run row26378Orientation.signs 15 0x3210a2977395a041b39892a7a29773a5a04354a15461b26152615061a341)) = box26378_8_gram0_run0 := by decide +kernel

private theorem box26378_8_gram0_run : box26378_8_start.bind (run row26378Orientation.signs 15 0x3210a2977395a041b39892a7a29773a5a04354a15461b26152615061a341) = box26378_8_gram0_run0 :=
  box26378_8_gram0_run0_eq

private def box26378_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_8_gram0_run0 0 0 4 5 (129464795569416) false).map Grid.toRows)
private def box26378_8_gram0_left : Option (Grid 12) := box26378_8_gram0_leftRows.map Grid.ofRows
private theorem box26378_8_gram0_left_eq : splitChild? row26378Orientation.signs box26378_8_gram0_run0 0 0 4 5 (129464795569416) false = box26378_8_gram0_left := by decide +kernel

private def box26378_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_8_gram0_run0 0 0 4 5 (129464795569416) true).map Grid.toRows)
private def box26378_8_gram0_right : Option (Grid 12) := box26378_8_gram0_rightRows.map Grid.ofRows
private theorem box26378_8_gram0_right_eq : splitChild? row26378Orientation.signs box26378_8_gram0_run0 0 0 4 5 (129464795569416) true = box26378_8_gram0_right := by decide +kernel

private def box26378_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_8_gram0_left.bind (run row26378Orientation.signs 1 0x7495))).map Grid.toRows)
private def box26378_8_gram1_run0 : Option (Grid 12) := box26378_8_gram1_run0Rows.map Grid.ofRows
private theorem box26378_8_gram1_run0_eq : (box26378_8_gram0_left.bind (run row26378Orientation.signs 1 0x7495)) = box26378_8_gram1_run0 := by decide +kernel

private theorem box26378_8_gram1_run : box26378_8_gram0_left.bind (run row26378Orientation.signs 1 0x7495) = box26378_8_gram1_run0 :=
  box26378_8_gram1_run0_eq

private def box26378_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_8_gram1_run0 0 0 4 5 (92357034943677) false).map Grid.toRows)
private def box26378_8_gram1_left : Option (Grid 12) := box26378_8_gram1_leftRows.map Grid.ofRows
private theorem box26378_8_gram1_left_eq : splitChild? row26378Orientation.signs box26378_8_gram1_run0 0 0 4 5 (92357034943677) false = box26378_8_gram1_left := by decide +kernel

private def box26378_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_8_gram1_run0 0 0 4 5 (92357034943677) true).map Grid.toRows)
private def box26378_8_gram1_right : Option (Grid 12) := box26378_8_gram1_rightRows.map Grid.ofRows
private theorem box26378_8_gram1_right_eq : splitChild? row26378Orientation.signs box26378_8_gram1_run0 0 0 4 5 (92357034943677) true = box26378_8_gram1_right := by decide +kernel

private def box26378_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_8_gram1_left.bind (run row26378Orientation.signs 29 0x5273a271213032a054a1a271a341a0412160a4957395a1957195935473549154a0546072768170515341504187a154a17495a195719571949154))).map Grid.toRows)
private def box26378_8_gram2_run0 : Option (Grid 12) := box26378_8_gram2_run0Rows.map Grid.ofRows
private theorem box26378_8_gram2_run0_eq : (box26378_8_gram1_left.bind (run row26378Orientation.signs 29 0x5273a271213032a054a1a271a341a0412160a4957395a1957195935473549154a0546072768170515341504187a154a17495a195719571949154)) = box26378_8_gram2_run0 := by decide +kernel

private theorem box26378_8_gram2_run : box26378_8_gram1_left.bind (run row26378Orientation.signs 29 0x5273a271213032a054a1a271a341a0412160a4957395a1957195935473549154a0546072768170515341504187a154a17495a195719571949154) = box26378_8_gram2_run0 :=
  box26378_8_gram2_run0_eq

private def box26378_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_8_gram2_run0 0 0 4 5 (76025504537507) false).map Grid.toRows)
private def box26378_8_gram2_left : Option (Grid 12) := box26378_8_gram2_leftRows.map Grid.ofRows
private theorem box26378_8_gram2_left_eq : splitChild? row26378Orientation.signs box26378_8_gram2_run0 0 0 4 5 (76025504537507) false = box26378_8_gram2_left := by decide +kernel

private def box26378_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_8_gram2_run0 0 0 4 5 (76025504537507) true).map Grid.toRows)
private def box26378_8_gram2_right : Option (Grid 12) := box26378_8_gram2_rightRows.map Grid.ofRows
private theorem box26378_8_gram2_right_eq : splitChild? row26378Orientation.signs box26378_8_gram2_run0 0 0 4 5 (76025504537507) true = box26378_8_gram2_right := by decide +kernel

private def box26378_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_8_gram2_left.bind (run row26378Orientation.signs 9 0xa42042b6a054b453b253a4515341504132a0))).map Grid.toRows)
private def box26378_8_gram3_run0 : Option (Grid 12) := box26378_8_gram3_run0Rows.map Grid.ofRows
private theorem box26378_8_gram3_run0_eq : (box26378_8_gram2_left.bind (run row26378Orientation.signs 9 0xa42042b6a054b453b253a4515341504132a0)) = box26378_8_gram3_run0 := by decide +kernel

private theorem box26378_8_gram3_run : box26378_8_gram2_left.bind (run row26378Orientation.signs 9 0xa42042b6a054b453b253a4515341504132a0) = box26378_8_gram3_run0 :=
  box26378_8_gram3_run0_eq

def box26378_8_gram3 : Tree 12 := .close 9 0xa42042b6a054b453b253a4515341504132a0
private theorem box26378_8_gram3_checked : box26378_8_gram3.checkToFrom row26378Orientation.signs (fun _ => false) box26378_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box26378_8_gram3_run (by decide +kernel)

private def box26378_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_8_gram2_right.bind (run row26378Orientation.signs 23 0x42b6b4a5ba75b764b264ba53b753b2537642b73242a03250524042b6b4a5a4957495a395a054b453b25353415041))).map Grid.toRows)
private def box26378_8_gram4_run0 : Option (Grid 12) := box26378_8_gram4_run0Rows.map Grid.ofRows
private theorem box26378_8_gram4_run0_eq : (box26378_8_gram2_right.bind (run row26378Orientation.signs 23 0x42b6b4a5ba75b764b264ba53b753b2537642b73242a03250524042b6b4a5a4957495a395a054b453b25353415041)) = box26378_8_gram4_run0 := by decide +kernel

private theorem box26378_8_gram4_run : box26378_8_gram2_right.bind (run row26378Orientation.signs 23 0x42b6b4a5ba75b764b264ba53b753b2537642b73242a03250524042b6b4a5a4957495a395a054b453b25353415041) = box26378_8_gram4_run0 :=
  box26378_8_gram4_run0_eq

def box26378_8_gram4 : Tree 12 := .close 23 0x42b6b4a5ba75b764b264ba53b753b2537642b73242a03250524042b6b4a5a4957495a395a054b453b25353415041
private theorem box26378_8_gram4_checked : box26378_8_gram4.checkToFrom row26378Orientation.signs (fun _ => false) box26378_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box26378_8_gram4_run (by decide +kernel)

def box26378_8_gram2 : Tree 12 := .split 29 0x5273a271213032a054a1a271a341a0412160a4957395a1957195935473549154a0546072768170515341504187a154a17495a195719571949154 4 5 (76025504537507) box26378_8_gram3 box26378_8_gram4
private theorem box26378_8_gram2_checked : box26378_8_gram2.checkToFrom row26378Orientation.signs (fun _ => false) box26378_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box26378_8_gram2_run box26378_8_gram2_left_eq box26378_8_gram2_right_eq box26378_8_gram3_checked box26378_8_gram4_checked

private def box26378_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_8_gram1_right.bind (run row26378Orientation.signs 15 0x3250527373503250521070545273ba5321607495a3957395605153415041))).map Grid.toRows)
private def box26378_8_gram5_run0 : Option (Grid 12) := box26378_8_gram5_run0Rows.map Grid.ofRows
private theorem box26378_8_gram5_run0_eq : (box26378_8_gram1_right.bind (run row26378Orientation.signs 15 0x3250527373503250521070545273ba5321607495a3957395605153415041)) = box26378_8_gram5_run0 := by decide +kernel

private theorem box26378_8_gram5_run : box26378_8_gram1_right.bind (run row26378Orientation.signs 15 0x3250527373503250521070545273ba5321607495a3957395605153415041) = box26378_8_gram5_run0 :=
  box26378_8_gram5_run0_eq

private def box26378_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_8_gram5_run0 0 0 4 5 (110910915256546) false).map Grid.toRows)
private def box26378_8_gram5_left : Option (Grid 12) := box26378_8_gram5_leftRows.map Grid.ofRows
private theorem box26378_8_gram5_left_eq : splitChild? row26378Orientation.signs box26378_8_gram5_run0 0 0 4 5 (110910915256546) false = box26378_8_gram5_left := by decide +kernel

private def box26378_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_8_gram5_run0 0 0 4 5 (110910915256546) true).map Grid.toRows)
private def box26378_8_gram5_right : Option (Grid 12) := box26378_8_gram5_rightRows.map Grid.ofRows
private theorem box26378_8_gram5_right_eq : splitChild? row26378Orientation.signs box26378_8_gram5_run0 0 0 4 5 (110910915256546) true = box26378_8_gram5_right := by decide +kernel

private def box26378_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_8_gram5_left.bind (run row26378Orientation.signs 27 0x42b6b4a5ba75427552b3b753b253b7323250b3a852b35273ba53b753b253735032505210b3a87495a395935473545273534150412130))).map Grid.toRows)
private def box26378_8_gram6_run0 : Option (Grid 12) := box26378_8_gram6_run0Rows.map Grid.ofRows
private theorem box26378_8_gram6_run0_eq : (box26378_8_gram5_left.bind (run row26378Orientation.signs 27 0x42b6b4a5ba75427552b3b753b253b7323250b3a852b35273ba53b753b253735032505210b3a87495a395935473545273534150412130)) = box26378_8_gram6_run0 := by decide +kernel

private theorem box26378_8_gram6_run : box26378_8_gram5_left.bind (run row26378Orientation.signs 27 0x42b6b4a5ba75427552b3b753b253b7323250b3a852b35273ba53b753b253735032505210b3a87495a395935473545273534150412130) = box26378_8_gram6_run0 :=
  box26378_8_gram6_run0_eq

def box26378_8_gram6 : Tree 12 := .close 27 0x42b6b4a5ba75427552b3b753b253b7323250b3a852b35273ba53b753b253735032505210b3a87495a395935473545273534150412130
private theorem box26378_8_gram6_checked : box26378_8_gram6.checkToFrom row26378Orientation.signs (fun _ => false) box26378_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box26378_8_gram6_run (by decide +kernel)

private def box26378_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_8_gram5_right.bind (run row26378Orientation.signs 3 0x547074955041))).map Grid.toRows)
private def box26378_8_gram7_run0 : Option (Grid 12) := box26378_8_gram7_run0Rows.map Grid.ofRows
private theorem box26378_8_gram7_run0_eq : (box26378_8_gram5_right.bind (run row26378Orientation.signs 3 0x547074955041)) = box26378_8_gram7_run0 := by decide +kernel

private theorem box26378_8_gram7_run : box26378_8_gram5_right.bind (run row26378Orientation.signs 3 0x547074955041) = box26378_8_gram7_run0 :=
  box26378_8_gram7_run0_eq

def box26378_8_gram7 : Tree 12 := .close 3 0x547074955041
private theorem box26378_8_gram7_checked : box26378_8_gram7.checkToFrom row26378Orientation.signs (fun _ => false) box26378_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box26378_8_gram7_run (by decide +kernel)

def box26378_8_gram5 : Tree 12 := .split 15 0x3250527373503250521070545273ba5321607495a3957395605153415041 4 5 (110910915256546) box26378_8_gram6 box26378_8_gram7
private theorem box26378_8_gram5_checked : box26378_8_gram5.checkToFrom row26378Orientation.signs (fun _ => false) box26378_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box26378_8_gram5_run box26378_8_gram5_left_eq box26378_8_gram5_right_eq box26378_8_gram6_checked box26378_8_gram7_checked

def box26378_8_gram1 : Tree 12 := .split 1 0x7495 4 5 (92357034943677) box26378_8_gram2 box26378_8_gram5
private theorem box26378_8_gram1_checked : box26378_8_gram1.checkToFrom row26378Orientation.signs (fun _ => false) box26378_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box26378_8_gram1_run box26378_8_gram1_left_eq box26378_8_gram1_right_eq box26378_8_gram2_checked box26378_8_gram5_checked

private def box26378_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_8_gram0_right.bind (run row26378Orientation.signs 14 0x40a77495a075507470545041745054977495745074a5705353415041))).map Grid.toRows)
private def box26378_8_gram8_run0 : Option (Grid 12) := box26378_8_gram8_run0Rows.map Grid.ofRows
private theorem box26378_8_gram8_run0_eq : (box26378_8_gram0_right.bind (run row26378Orientation.signs 14 0x40a77495a075507470545041745054977495745074a5705353415041)) = box26378_8_gram8_run0 := by decide +kernel

private theorem box26378_8_gram8_run : box26378_8_gram0_right.bind (run row26378Orientation.signs 14 0x40a77495a075507470545041745054977495745074a5705353415041) = box26378_8_gram8_run0 :=
  box26378_8_gram8_run0_eq

def box26378_8_gram8 : Tree 12 := .close 14 0x40a77495a075507470545041745054977495745074a5705353415041
private theorem box26378_8_gram8_checked : box26378_8_gram8.checkToFrom row26378Orientation.signs (fun _ => false) box26378_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box26378_8_gram8_run (by decide +kernel)

def box26378_8_gram0 : Tree 12 := .split 15 0x3210a2977395a041b39892a7a29773a5a04354a15461b26152615061a341 4 5 (129464795569416) box26378_8_gram1 box26378_8_gram8
private theorem box26378_8_gram0_checked : box26378_8_gram0.checkToFrom row26378Orientation.signs (fun _ => false) box26378_8_start = true :=
  Tree.checkToFrom_split_eq box26378_8_gram0_run box26378_8_gram0_left_eq box26378_8_gram0_right_eq box26378_8_gram1_checked box26378_8_gram8_checked

def box26378_8 : CoherenceTree 12 := .box box26378_8_gram0

theorem box26378_8_checked : box26378_8.withAngles row26378Pattern row26378Orientation.signs row26378Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26378Pattern) (s := row26378Orientation.signs) (cuts := row26378Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box26378_8_gram0)
    box26378_8_start_eq box26378_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
