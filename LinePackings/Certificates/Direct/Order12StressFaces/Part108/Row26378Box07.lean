module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26378Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26378Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26378 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26378_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26378Pattern row26378Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box26378_7_start : Option (Grid 12) := box26378_7_startRows.map Grid.ofRows
private theorem box26378_7_start_eq : (some (angleStart row26378Pattern row26378Cuts (207851678114774, 208221114021707))) = box26378_7_start := by decide +kernel

private def box26378_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_7_start.bind (run row26378Orientation.signs 17 0xa29792a7a29770a3321092a7739550a1a0412160b398a29773a571a5a0435461a341))).map Grid.toRows)
private def box26378_7_gram0_run0 : Option (Grid 12) := box26378_7_gram0_run0Rows.map Grid.ofRows
private theorem box26378_7_gram0_run0_eq : (box26378_7_start.bind (run row26378Orientation.signs 17 0xa29792a7a29770a3321092a7739550a1a0412160b398a29773a571a5a0435461a341)) = box26378_7_gram0_run0 := by decide +kernel

private theorem box26378_7_gram0_run : box26378_7_start.bind (run row26378Orientation.signs 17 0xa29792a7a29770a3321092a7739550a1a0412160b398a29773a571a5a0435461a341) = box26378_7_gram0_run0 :=
  box26378_7_gram0_run0_eq

private def box26378_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_7_gram0_run0 0 0 4 5 (129474129431759) false).map Grid.toRows)
private def box26378_7_gram0_left : Option (Grid 12) := box26378_7_gram0_leftRows.map Grid.ofRows
private theorem box26378_7_gram0_left_eq : splitChild? row26378Orientation.signs box26378_7_gram0_run0 0 0 4 5 (129474129431759) false = box26378_7_gram0_left := by decide +kernel

private def box26378_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_7_gram0_run0 0 0 4 5 (129474129431759) true).map Grid.toRows)
private def box26378_7_gram0_right : Option (Grid 12) := box26378_7_gram0_rightRows.map Grid.ofRows
private theorem box26378_7_gram0_right_eq : splitChild? row26378Orientation.signs box26378_7_gram0_run0 0 0 4 5 (129474129431759) true = box26378_7_gram0_right := by decide +kernel

private def box26378_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_7_gram0_left.bind (run row26378Orientation.signs 1 0x9154))).map Grid.toRows)
private def box26378_7_gram1_run0 : Option (Grid 12) := box26378_7_gram1_run0Rows.map Grid.ofRows
private theorem box26378_7_gram1_run0_eq : (box26378_7_gram0_left.bind (run row26378Orientation.signs 1 0x9154)) = box26378_7_gram1_run0 := by decide +kernel

private theorem box26378_7_gram1_run : box26378_7_gram0_left.bind (run row26378Orientation.signs 1 0x9154) = box26378_7_gram1_run0 :=
  box26378_7_gram1_run0_eq

private def box26378_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_7_gram1_run0 0 0 4 5 (91906655816543) false).map Grid.toRows)
private def box26378_7_gram1_left : Option (Grid 12) := box26378_7_gram1_leftRows.map Grid.ofRows
private theorem box26378_7_gram1_left_eq : splitChild? row26378Orientation.signs box26378_7_gram1_run0 0 0 4 5 (91906655816543) false = box26378_7_gram1_left := by decide +kernel

private def box26378_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_7_gram1_run0 0 0 4 5 (91906655816543) true).map Grid.toRows)
private def box26378_7_gram1_right : Option (Grid 12) := box26378_7_gram1_rightRows.map Grid.ofRows
private theorem box26378_7_gram1_right_eq : splitChild? row26378Orientation.signs box26378_7_gram1_run0 0 0 4 5 (91906655816543) true = box26378_7_gram1_right := by decide +kernel

private def box26378_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_7_gram1_left.bind (run row26378Orientation.signs 28 0x527332a0739593547354a05487a154a1a271b261a3415341a0412160a4957495a1957195609496549154905454a15210a195915490515041))).map Grid.toRows)
private def box26378_7_gram2_run0 : Option (Grid 12) := box26378_7_gram2_run0Rows.map Grid.ofRows
private theorem box26378_7_gram2_run0_eq : (box26378_7_gram1_left.bind (run row26378Orientation.signs 28 0x527332a0739593547354a05487a154a1a271b261a3415341a0412160a4957495a1957195609496549154905454a15210a195915490515041)) = box26378_7_gram2_run0 := by decide +kernel

private theorem box26378_7_gram2_run : box26378_7_gram1_left.bind (run row26378Orientation.signs 28 0x527332a0739593547354a05487a154a1a271b261a3415341a0412160a4957495a1957195609496549154905454a15210a195915490515041) = box26378_7_gram2_run0 :=
  box26378_7_gram2_run0_eq

private def box26378_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_7_gram2_run0 0 0 4 5 (75268874786845) false).map Grid.toRows)
private def box26378_7_gram2_left : Option (Grid 12) := box26378_7_gram2_leftRows.map Grid.ofRows
private theorem box26378_7_gram2_left_eq : splitChild? row26378Orientation.signs box26378_7_gram2_run0 0 0 4 5 (75268874786845) false = box26378_7_gram2_left := by decide +kernel

private def box26378_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_7_gram2_run0 0 0 4 5 (75268874786845) true).map Grid.toRows)
private def box26378_7_gram2_right : Option (Grid 12) := box26378_7_gram2_rightRows.map Grid.ofRows
private theorem box26378_7_gram2_right_eq : splitChild? row26378Orientation.signs box26378_7_gram2_run0 0 0 4 5 (75268874786845) true = box26378_7_gram2_right := by decide +kernel

private def box26378_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_7_gram2_left.bind (run row26378Orientation.signs 8 0xa42042b6a054b453b253a45153415041))).map Grid.toRows)
private def box26378_7_gram3_run0 : Option (Grid 12) := box26378_7_gram3_run0Rows.map Grid.ofRows
private theorem box26378_7_gram3_run0_eq : (box26378_7_gram2_left.bind (run row26378Orientation.signs 8 0xa42042b6a054b453b253a45153415041)) = box26378_7_gram3_run0 := by decide +kernel

private theorem box26378_7_gram3_run : box26378_7_gram2_left.bind (run row26378Orientation.signs 8 0xa42042b6a054b453b253a45153415041) = box26378_7_gram3_run0 :=
  box26378_7_gram3_run0_eq

def box26378_7_gram3 : Tree 12 := .close 8 0xa42042b6a054b453b253a45153415041
private theorem box26378_7_gram3_checked : box26378_7_gram3.checkToFrom row26378Orientation.signs (fun _ => false) box26378_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box26378_7_gram3_run (by decide +kernel)

private def box26378_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_7_gram2_right.bind (run row26378Orientation.signs 27 0x60b56574b0536072b052764270427681705142a0a2405240b39842b6a495749571959154a054b0935273b953b453b253b05353415041))).map Grid.toRows)
private def box26378_7_gram4_run0 : Option (Grid 12) := box26378_7_gram4_run0Rows.map Grid.ofRows
private theorem box26378_7_gram4_run0_eq : (box26378_7_gram2_right.bind (run row26378Orientation.signs 27 0x60b56574b0536072b052764270427681705142a0a2405240b39842b6a495749571959154a054b0935273b953b453b253b05353415041)) = box26378_7_gram4_run0 := by decide +kernel

private theorem box26378_7_gram4_run : box26378_7_gram2_right.bind (run row26378Orientation.signs 27 0x60b56574b0536072b052764270427681705142a0a2405240b39842b6a495749571959154a054b0935273b953b453b253b05353415041) = box26378_7_gram4_run0 :=
  box26378_7_gram4_run0_eq

def box26378_7_gram4 : Tree 12 := .close 27 0x60b56574b0536072b052764270427681705142a0a2405240b39842b6a495749571959154a054b0935273b953b453b253b05353415041
private theorem box26378_7_gram4_checked : box26378_7_gram4.checkToFrom row26378Orientation.signs (fun _ => false) box26378_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box26378_7_gram4_run (by decide +kernel)

def box26378_7_gram2 : Tree 12 := .split 28 0x527332a0739593547354a05487a154a1a271b261a3415341a0412160a4957495a1957195609496549154905454a15210a195915490515041 4 5 (75268874786845) box26378_7_gram3 box26378_7_gram4
private theorem box26378_7_gram2_checked : box26378_7_gram2.checkToFrom row26378Orientation.signs (fun _ => false) box26378_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box26378_7_gram2_run box26378_7_gram2_left_eq box26378_7_gram2_right_eq box26378_7_gram3_checked box26378_7_gram4_checked

private def box26378_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_7_gram1_right.bind (run row26378Orientation.signs 21 0x32502130521032502130521032502130527332505273735032505273ba5370535210a395739553415041))).map Grid.toRows)
private def box26378_7_gram5_run0 : Option (Grid 12) := box26378_7_gram5_run0Rows.map Grid.ofRows
private theorem box26378_7_gram5_run0_eq : (box26378_7_gram1_right.bind (run row26378Orientation.signs 21 0x32502130521032502130521032502130527332505273735032505273ba5370535210a395739553415041)) = box26378_7_gram5_run0 := by decide +kernel

private theorem box26378_7_gram5_run : box26378_7_gram1_right.bind (run row26378Orientation.signs 21 0x32502130521032502130521032502130527332505273735032505273ba5370535210a395739553415041) = box26378_7_gram5_run0 :=
  box26378_7_gram5_run0_eq

private def box26378_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_7_gram5_run0 0 0 4 5 (110690392624151) false).map Grid.toRows)
private def box26378_7_gram5_left : Option (Grid 12) := box26378_7_gram5_leftRows.map Grid.ofRows
private theorem box26378_7_gram5_left_eq : splitChild? row26378Orientation.signs box26378_7_gram5_run0 0 0 4 5 (110690392624151) false = box26378_7_gram5_left := by decide +kernel

private def box26378_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_7_gram5_run0 0 0 4 5 (110690392624151) true).map Grid.toRows)
private def box26378_7_gram5_right : Option (Grid 12) := box26378_7_gram5_rightRows.map Grid.ofRows
private theorem box26378_7_gram5_right_eq : splitChild? row26378Orientation.signs box26378_7_gram5_run0 0 0 4 5 (110690392624151) true = box26378_7_gram5_right := by decide +kernel

private def box26378_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_7_gram5_left.bind (run row26378Orientation.signs 22 0x542042b6b4a5ba7552b3b753b253b732735032505210b3a8a39593545273b753b25353415041325021305210))).map Grid.toRows)
private def box26378_7_gram6_run0 : Option (Grid 12) := box26378_7_gram6_run0Rows.map Grid.ofRows
private theorem box26378_7_gram6_run0_eq : (box26378_7_gram5_left.bind (run row26378Orientation.signs 22 0x542042b6b4a5ba7552b3b753b253b732735032505210b3a8a39593545273b753b25353415041325021305210)) = box26378_7_gram6_run0 := by decide +kernel

private theorem box26378_7_gram6_run : box26378_7_gram5_left.bind (run row26378Orientation.signs 22 0x542042b6b4a5ba7552b3b753b253b732735032505210b3a8a39593545273b753b25353415041325021305210) = box26378_7_gram6_run0 :=
  box26378_7_gram6_run0_eq

def box26378_7_gram6 : Tree 12 := .close 22 0x542042b6b4a5ba7552b3b753b253b732735032505210b3a8a39593545273b753b25353415041325021305210
private theorem box26378_7_gram6_checked : box26378_7_gram6.checkToFrom row26378Orientation.signs (fun _ => false) box26378_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box26378_7_gram6_run (by decide +kernel)

private def box26378_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_7_gram5_right.bind (run row26378Orientation.signs 4 0x5470745074955041))).map Grid.toRows)
private def box26378_7_gram7_run0 : Option (Grid 12) := box26378_7_gram7_run0Rows.map Grid.ofRows
private theorem box26378_7_gram7_run0_eq : (box26378_7_gram5_right.bind (run row26378Orientation.signs 4 0x5470745074955041)) = box26378_7_gram7_run0 := by decide +kernel

private theorem box26378_7_gram7_run : box26378_7_gram5_right.bind (run row26378Orientation.signs 4 0x5470745074955041) = box26378_7_gram7_run0 :=
  box26378_7_gram7_run0_eq

def box26378_7_gram7 : Tree 12 := .close 4 0x5470745074955041
private theorem box26378_7_gram7_checked : box26378_7_gram7.checkToFrom row26378Orientation.signs (fun _ => false) box26378_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box26378_7_gram7_run (by decide +kernel)

def box26378_7_gram5 : Tree 12 := .split 21 0x32502130521032502130521032502130527332505273735032505273ba5370535210a395739553415041 4 5 (110690392624151) box26378_7_gram6 box26378_7_gram7
private theorem box26378_7_gram5_checked : box26378_7_gram5.checkToFrom row26378Orientation.signs (fun _ => false) box26378_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box26378_7_gram5_run box26378_7_gram5_left_eq box26378_7_gram5_right_eq box26378_7_gram6_checked box26378_7_gram7_checked

def box26378_7_gram1 : Tree 12 := .split 1 0x9154 4 5 (91906655816543) box26378_7_gram2 box26378_7_gram5
private theorem box26378_7_gram1_checked : box26378_7_gram1.checkToFrom row26378Orientation.signs (fun _ => false) box26378_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box26378_7_gram1_run box26378_7_gram1_left_eq box26378_7_gram1_right_eq box26378_7_gram2_checked box26378_7_gram5_checked

private def box26378_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_7_gram0_right.bind (run row26378Orientation.signs 9 0x50745041745054977495745074a570535041))).map Grid.toRows)
private def box26378_7_gram8_run0 : Option (Grid 12) := box26378_7_gram8_run0Rows.map Grid.ofRows
private theorem box26378_7_gram8_run0_eq : (box26378_7_gram0_right.bind (run row26378Orientation.signs 9 0x50745041745054977495745074a570535041)) = box26378_7_gram8_run0 := by decide +kernel

private theorem box26378_7_gram8_run : box26378_7_gram0_right.bind (run row26378Orientation.signs 9 0x50745041745054977495745074a570535041) = box26378_7_gram8_run0 :=
  box26378_7_gram8_run0_eq

def box26378_7_gram8 : Tree 12 := .close 9 0x50745041745054977495745074a570535041
private theorem box26378_7_gram8_checked : box26378_7_gram8.checkToFrom row26378Orientation.signs (fun _ => false) box26378_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box26378_7_gram8_run (by decide +kernel)

def box26378_7_gram0 : Tree 12 := .split 17 0xa29792a7a29770a3321092a7739550a1a0412160b398a29773a571a5a0435461a341 4 5 (129474129431759) box26378_7_gram1 box26378_7_gram8
private theorem box26378_7_gram0_checked : box26378_7_gram0.checkToFrom row26378Orientation.signs (fun _ => false) box26378_7_start = true :=
  Tree.checkToFrom_split_eq box26378_7_gram0_run box26378_7_gram0_left_eq box26378_7_gram0_right_eq box26378_7_gram1_checked box26378_7_gram8_checked

def box26378_7 : CoherenceTree 12 := .box box26378_7_gram0

theorem box26378_7_checked : box26378_7.withAngles row26378Pattern row26378Orientation.signs row26378Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26378Pattern) (s := row26378Orientation.signs) (cuts := row26378Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box26378_7_gram0)
    box26378_7_start_eq box26378_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
