module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26378Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26378Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26378 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26378_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26378Pattern row26378Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box26378_9_start : Option (Grid 12) := box26378_9_startRows.map Grid.ofRows
private theorem box26378_9_start_eq : (some (angleStart row26378Pattern row26378Cuts (208590549928640, 208959985835573))) = box26378_9_start := by decide +kernel

private def box26378_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_9_start.bind (run row26378Orientation.signs 13 0x3210a2977395b39892a7a29773a571a5b795b395a04354615261))).map Grid.toRows)
private def box26378_9_gram0_run0 : Option (Grid 12) := box26378_9_gram0_run0Rows.map Grid.ofRows
private theorem box26378_9_gram0_run0_eq : (box26378_9_start.bind (run row26378Orientation.signs 13 0x3210a2977395b39892a7a29773a571a5b795b395a04354615261)) = box26378_9_gram0_run0 := by decide +kernel

private theorem box26378_9_gram0_run : box26378_9_start.bind (run row26378Orientation.signs 13 0x3210a2977395b39892a7a29773a571a5b795b395a04354615261) = box26378_9_gram0_run0 :=
  box26378_9_gram0_run0_eq

private def box26378_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_9_gram0_run0 0 0 4 5 (129449587584145) false).map Grid.toRows)
private def box26378_9_gram0_left : Option (Grid 12) := box26378_9_gram0_leftRows.map Grid.ofRows
private theorem box26378_9_gram0_left_eq : splitChild? row26378Orientation.signs box26378_9_gram0_run0 0 0 4 5 (129449587584145) false = box26378_9_gram0_left := by decide +kernel

private def box26378_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_9_gram0_run0 0 0 4 5 (129449587584145) true).map Grid.toRows)
private def box26378_9_gram0_right : Option (Grid 12) := box26378_9_gram0_rightRows.map Grid.ofRows
private theorem box26378_9_gram0_right_eq : splitChild? row26378Orientation.signs box26378_9_gram0_run0 0 0 4 5 (129449587584145) true = box26378_9_gram0_right := by decide +kernel

private theorem box26378_9_gram1_run : box26378_9_gram0_left.bind (run row26378Orientation.signs 0 0x0) = box26378_9_gram0_left :=
  run_from_zero row26378Orientation.signs 0 box26378_9_gram0_left

private def box26378_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_9_gram0_left 0 0 4 5 (92805343770032) false).map Grid.toRows)
private def box26378_9_gram1_left : Option (Grid 12) := box26378_9_gram1_leftRows.map Grid.ofRows
private theorem box26378_9_gram1_left_eq : splitChild? row26378Orientation.signs box26378_9_gram0_left 0 0 4 5 (92805343770032) false = box26378_9_gram1_left := by decide +kernel

private def box26378_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_9_gram0_left 0 0 4 5 (92805343770032) true).map Grid.toRows)
private def box26378_9_gram1_right : Option (Grid 12) := box26378_9_gram1_rightRows.map Grid.ofRows
private theorem box26378_9_gram1_right_eq : splitChild? row26378Orientation.signs box26378_9_gram0_left 0 0 4 5 (92805343770032) true = box26378_9_gram1_right := by decide +kernel

private def box26378_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_9_gram1_left.bind (run row26378Orientation.signs 32 0x5273a271213032a0a271213032a0a27121607354a054b273ba53b75360727681a4957495a395739587a154a17051a3415341a041504132a0a495a195719593547354915454a1a341a0417495a1959154))).map Grid.toRows)
private def box26378_9_gram2_run0 : Option (Grid 12) := box26378_9_gram2_run0Rows.map Grid.ofRows
private theorem box26378_9_gram2_run0_eq : (box26378_9_gram1_left.bind (run row26378Orientation.signs 32 0x5273a271213032a0a271213032a0a27121607354a054b273ba53b75360727681a4957495a395739587a154a17051a3415341a041504132a0a495a195719593547354915454a1a341a0417495a1959154)) = box26378_9_gram2_run0 := by decide +kernel

private def box26378_9_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_9_gram2_run0.bind (run row26378Orientation.signs 8 0x5273a271213032a0a271213032a0a271))).map Grid.toRows)
private def box26378_9_gram2_run32 : Option (Grid 12) := box26378_9_gram2_run32Rows.map Grid.ofRows
private theorem box26378_9_gram2_run32_eq : (box26378_9_gram2_run0.bind (run row26378Orientation.signs 8 0x5273a271213032a0a271213032a0a271)) = box26378_9_gram2_run32 := by decide +kernel

private theorem box26378_9_gram2_run : box26378_9_gram1_left.bind (run row26378Orientation.signs 40 0x5273a271213032a0a271213032a0a27121607354a054b273ba53b75360727681a4957495a395739587a154a17051a3415341a041504132a0a495a195719593547354915454a1a341a0417495a1959154) = box26378_9_gram2_run32 :=
  run_from_eq row26378Orientation.signs 32 8 0x5273a271213032a0a271213032a0a27121607354a054b273ba53b75360727681a4957495a395739587a154a17051a3415341a041504132a0a495a195719593547354915454a1a341a0417495a1959154 box26378_9_gram2_run0_eq (box26378_9_gram2_run32_eq)

private def box26378_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_9_gram2_run32 0 0 4 5 (76784227379504) false).map Grid.toRows)
private def box26378_9_gram2_left : Option (Grid 12) := box26378_9_gram2_leftRows.map Grid.ofRows
private theorem box26378_9_gram2_left_eq : splitChild? row26378Orientation.signs box26378_9_gram2_run32 0 0 4 5 (76784227379504) false = box26378_9_gram2_left := by decide +kernel

private def box26378_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_9_gram2_run32 0 0 4 5 (76784227379504) true).map Grid.toRows)
private def box26378_9_gram2_right : Option (Grid 12) := box26378_9_gram2_rightRows.map Grid.ofRows
private theorem box26378_9_gram2_right_eq : splitChild? row26378Orientation.signs box26378_9_gram2_run32 0 0 4 5 (76784227379504) true = box26378_9_gram2_right := by decide +kernel

private def box26378_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_9_gram2_left.bind (run row26378Orientation.signs 8 0xa42042b6b4a5a054b253a45153415041))).map Grid.toRows)
private def box26378_9_gram3_run0 : Option (Grid 12) := box26378_9_gram3_run0Rows.map Grid.ofRows
private theorem box26378_9_gram3_run0_eq : (box26378_9_gram2_left.bind (run row26378Orientation.signs 8 0xa42042b6b4a5a054b253a45153415041)) = box26378_9_gram3_run0 := by decide +kernel

private theorem box26378_9_gram3_run : box26378_9_gram2_left.bind (run row26378Orientation.signs 8 0xa42042b6b4a5a054b253a45153415041) = box26378_9_gram3_run0 :=
  box26378_9_gram3_run0_eq

def box26378_9_gram3 : Tree 12 := .close 8 0xa42042b6b4a5a054b253a45153415041
private theorem box26378_9_gram3_checked : box26378_9_gram3.checkToFrom row26378Orientation.signs (fun _ => false) box26378_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box26378_9_gram3_run (by decide +kernel)

private def box26378_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_9_gram2_right.bind (run row26378Orientation.signs 29 0xa42042b6b4a5ba75a274b764a054ba53b453b253764242a03250b39842b6b4a5a4957495a395ba75a0545273b953b753b453b2535341504132a0))).map Grid.toRows)
private def box26378_9_gram4_run0 : Option (Grid 12) := box26378_9_gram4_run0Rows.map Grid.ofRows
private theorem box26378_9_gram4_run0_eq : (box26378_9_gram2_right.bind (run row26378Orientation.signs 29 0xa42042b6b4a5ba75a274b764a054ba53b453b253764242a03250b39842b6b4a5a4957495a395ba75a0545273b953b753b453b2535341504132a0)) = box26378_9_gram4_run0 := by decide +kernel

private theorem box26378_9_gram4_run : box26378_9_gram2_right.bind (run row26378Orientation.signs 29 0xa42042b6b4a5ba75a274b764a054ba53b453b253764242a03250b39842b6b4a5a4957495a395ba75a0545273b953b753b453b2535341504132a0) = box26378_9_gram4_run0 :=
  box26378_9_gram4_run0_eq

def box26378_9_gram4 : Tree 12 := .close 29 0xa42042b6b4a5ba75a274b764a054ba53b453b253764242a03250b39842b6b4a5a4957495a395ba75a0545273b953b753b453b2535341504132a0
private theorem box26378_9_gram4_checked : box26378_9_gram4.checkToFrom row26378Orientation.signs (fun _ => false) box26378_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box26378_9_gram4_run (by decide +kernel)

def box26378_9_gram2 : Tree 12 := .split 40 0x5273a271213032a0a271213032a0a27121607354a054b273ba53b75360727681a4957495a395739587a154a17051a3415341a041504132a0a495a195719593547354915454a1a341a0417495a1959154 4 5 (76784227379504) box26378_9_gram3 box26378_9_gram4
private theorem box26378_9_gram2_checked : box26378_9_gram2.checkToFrom row26378Orientation.signs (fun _ => false) box26378_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box26378_9_gram2_run box26378_9_gram2_left_eq box26378_9_gram2_right_eq box26378_9_gram3_checked box26378_9_gram4_checked

private def box26378_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_9_gram1_right.bind (run row26378Orientation.signs 19 0x32502130521032502130527373503250521070545273ba5321607495a3957395605153415041))).map Grid.toRows)
private def box26378_9_gram5_run0 : Option (Grid 12) := box26378_9_gram5_run0Rows.map Grid.ofRows
private theorem box26378_9_gram5_run0_eq : (box26378_9_gram1_right.bind (run row26378Orientation.signs 19 0x32502130521032502130527373503250521070545273ba5321607495a3957395605153415041)) = box26378_9_gram5_run0 := by decide +kernel

private theorem box26378_9_gram5_run : box26378_9_gram1_right.bind (run row26378Orientation.signs 19 0x32502130521032502130527373503250521070545273ba5321607495a3957395605153415041) = box26378_9_gram5_run0 :=
  box26378_9_gram5_run0_eq

private def box26378_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_9_gram5_run0 0 0 4 5 (111127465677088) false).map Grid.toRows)
private def box26378_9_gram5_left : Option (Grid 12) := box26378_9_gram5_leftRows.map Grid.ofRows
private theorem box26378_9_gram5_left_eq : splitChild? row26378Orientation.signs box26378_9_gram5_run0 0 0 4 5 (111127465677088) false = box26378_9_gram5_left := by decide +kernel

private def box26378_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_9_gram5_run0 0 0 4 5 (111127465677088) true).map Grid.toRows)
private def box26378_9_gram5_right : Option (Grid 12) := box26378_9_gram5_rightRows.map Grid.ofRows
private theorem box26378_9_gram5_right_eq : splitChild? row26378Orientation.signs box26378_9_gram5_run0 0 0 4 5 (111127465677088) true = box26378_9_gram5_right := by decide +kernel

private def box26378_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_9_gram5_left.bind (run row26378Orientation.signs 32 0xb35232505240b3a842b6b4a5ba7552b3b253b7323250b3a8ba7552a473545273ba53b753b25342a032505210b3a8a4957495a3957395a2749354a0544253534150412130))).map Grid.toRows)
private def box26378_9_gram6_run0 : Option (Grid 12) := box26378_9_gram6_run0Rows.map Grid.ofRows
private theorem box26378_9_gram6_run0_eq : (box26378_9_gram5_left.bind (run row26378Orientation.signs 32 0xb35232505240b3a842b6b4a5ba7552b3b253b7323250b3a8ba7552a473545273ba53b753b25342a032505210b3a8a4957495a3957395a2749354a0544253534150412130)) = box26378_9_gram6_run0 := by decide +kernel

private def box26378_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_9_gram6_run0.bind (run row26378Orientation.signs 2 0xb3523250))).map Grid.toRows)
private def box26378_9_gram6_run32 : Option (Grid 12) := box26378_9_gram6_run32Rows.map Grid.ofRows
private theorem box26378_9_gram6_run32_eq : (box26378_9_gram6_run0.bind (run row26378Orientation.signs 2 0xb3523250)) = box26378_9_gram6_run32 := by decide +kernel

private theorem box26378_9_gram6_run : box26378_9_gram5_left.bind (run row26378Orientation.signs 34 0xb35232505240b3a842b6b4a5ba7552b3b253b7323250b3a8ba7552a473545273ba53b753b25342a032505210b3a8a4957495a3957395a2749354a0544253534150412130) = box26378_9_gram6_run32 :=
  run_from_eq row26378Orientation.signs 32 2 0xb35232505240b3a842b6b4a5ba7552b3b253b7323250b3a8ba7552a473545273ba53b753b25342a032505210b3a8a4957495a3957395a2749354a0544253534150412130 box26378_9_gram6_run0_eq (box26378_9_gram6_run32_eq)

def box26378_9_gram6 : Tree 12 := .close 34 0xb35232505240b3a842b6b4a5ba7552b3b253b7323250b3a8ba7552a473545273ba53b753b25342a032505210b3a8a4957495a3957395a2749354a0544253534150412130
private theorem box26378_9_gram6_checked : box26378_9_gram6.checkToFrom row26378Orientation.signs (fun _ => false) box26378_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box26378_9_gram6_run (by decide +kernel)

private def box26378_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_9_gram5_right.bind (run row26378Orientation.signs 25 0xb3a8a395ba75b3759354b753b732534154707450735032505210b3a87495a395739593545273b753b2535341504121305210))).map Grid.toRows)
private def box26378_9_gram7_run0 : Option (Grid 12) := box26378_9_gram7_run0Rows.map Grid.ofRows
private theorem box26378_9_gram7_run0_eq : (box26378_9_gram5_right.bind (run row26378Orientation.signs 25 0xb3a8a395ba75b3759354b753b732534154707450735032505210b3a87495a395739593545273b753b2535341504121305210)) = box26378_9_gram7_run0 := by decide +kernel

private theorem box26378_9_gram7_run : box26378_9_gram5_right.bind (run row26378Orientation.signs 25 0xb3a8a395ba75b3759354b753b732534154707450735032505210b3a87495a395739593545273b753b2535341504121305210) = box26378_9_gram7_run0 :=
  box26378_9_gram7_run0_eq

def box26378_9_gram7 : Tree 12 := .close 25 0xb3a8a395ba75b3759354b753b732534154707450735032505210b3a87495a395739593545273b753b2535341504121305210
private theorem box26378_9_gram7_checked : box26378_9_gram7.checkToFrom row26378Orientation.signs (fun _ => false) box26378_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box26378_9_gram7_run (by decide +kernel)

def box26378_9_gram5 : Tree 12 := .split 19 0x32502130521032502130527373503250521070545273ba5321607495a3957395605153415041 4 5 (111127465677088) box26378_9_gram6 box26378_9_gram7
private theorem box26378_9_gram5_checked : box26378_9_gram5.checkToFrom row26378Orientation.signs (fun _ => false) box26378_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box26378_9_gram5_run box26378_9_gram5_left_eq box26378_9_gram5_right_eq box26378_9_gram6_checked box26378_9_gram7_checked

def box26378_9_gram1 : Tree 12 := .split 0 0x0 4 5 (92805343770032) box26378_9_gram2 box26378_9_gram5
private theorem box26378_9_gram1_checked : box26378_9_gram1.checkToFrom row26378Orientation.signs (fun _ => false) box26378_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box26378_9_gram1_run box26378_9_gram1_left_eq box26378_9_gram1_right_eq box26378_9_gram2_checked box26378_9_gram5_checked

private def box26378_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_9_gram0_right.bind (run row26378Orientation.signs 13 0x75405497749570545041745054977495745074a5705353415041))).map Grid.toRows)
private def box26378_9_gram8_run0 : Option (Grid 12) := box26378_9_gram8_run0Rows.map Grid.ofRows
private theorem box26378_9_gram8_run0_eq : (box26378_9_gram0_right.bind (run row26378Orientation.signs 13 0x75405497749570545041745054977495745074a5705353415041)) = box26378_9_gram8_run0 := by decide +kernel

private theorem box26378_9_gram8_run : box26378_9_gram0_right.bind (run row26378Orientation.signs 13 0x75405497749570545041745054977495745074a5705353415041) = box26378_9_gram8_run0 :=
  box26378_9_gram8_run0_eq

def box26378_9_gram8 : Tree 12 := .close 13 0x75405497749570545041745054977495745074a5705353415041
private theorem box26378_9_gram8_checked : box26378_9_gram8.checkToFrom row26378Orientation.signs (fun _ => false) box26378_9_gram0_right = true :=
  Tree.checkToFrom_close_eq box26378_9_gram8_run (by decide +kernel)

def box26378_9_gram0 : Tree 12 := .split 13 0x3210a2977395b39892a7a29773a571a5b795b395a04354615261 4 5 (129449587584145) box26378_9_gram1 box26378_9_gram8
private theorem box26378_9_gram0_checked : box26378_9_gram0.checkToFrom row26378Orientation.signs (fun _ => false) box26378_9_start = true :=
  Tree.checkToFrom_split_eq box26378_9_gram0_run box26378_9_gram0_left_eq box26378_9_gram0_right_eq box26378_9_gram1_checked box26378_9_gram8_checked

def box26378_9 : CoherenceTree 12 := .box box26378_9_gram0

theorem box26378_9_checked : box26378_9.withAngles row26378Pattern row26378Orientation.signs row26378Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26378Pattern) (s := row26378Orientation.signs) (cuts := row26378Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box26378_9_gram0)
    box26378_9_start_eq box26378_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
