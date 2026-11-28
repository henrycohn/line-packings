module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26378Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26378Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26378 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26378_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26378Pattern row26378Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box26378_10_start : Option (Grid 12) := box26378_10_startRows.map Grid.ofRows
private theorem box26378_10_start_eq : (some (angleStart row26378Pattern row26378Cuts (208959985835573, 209329421742506))) = box26378_10_start := by decide +kernel

private def box26378_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_10_start.bind (run row26378Orientation.signs 13 0xa29752a93210b39892a773a5b795b395a04354a1546152615061))).map Grid.toRows)
private def box26378_10_gram0_run0 : Option (Grid 12) := box26378_10_gram0_run0Rows.map Grid.ofRows
private theorem box26378_10_gram0_run0_eq : (box26378_10_start.bind (run row26378Orientation.signs 13 0xa29752a93210b39892a773a5b795b395a04354a1546152615061)) = box26378_10_gram0_run0 := by decide +kernel

private theorem box26378_10_gram0_run : box26378_10_start.bind (run row26378Orientation.signs 13 0xa29752a93210b39892a773a5b795b395a04354a1546152615061) = box26378_10_gram0_run0 :=
  box26378_10_gram0_run0_eq

private def box26378_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_10_gram0_run0 0 0 4 5 (129428356423446) false).map Grid.toRows)
private def box26378_10_gram0_left : Option (Grid 12) := box26378_10_gram0_leftRows.map Grid.ofRows
private theorem box26378_10_gram0_left_eq : splitChild? row26378Orientation.signs box26378_10_gram0_run0 0 0 4 5 (129428356423446) false = box26378_10_gram0_left := by decide +kernel

private def box26378_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_10_gram0_run0 0 0 4 5 (129428356423446) true).map Grid.toRows)
private def box26378_10_gram0_right : Option (Grid 12) := box26378_10_gram0_rightRows.map Grid.ofRows
private theorem box26378_10_gram0_right_eq : splitChild? row26378Orientation.signs box26378_10_gram0_run0 0 0 4 5 (129428356423446) true = box26378_10_gram0_right := by decide +kernel

private def box26378_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_10_gram0_left.bind (run row26378Orientation.signs 1 0x7495))).map Grid.toRows)
private def box26378_10_gram1_run0 : Option (Grid 12) := box26378_10_gram1_run0Rows.map Grid.ofRows
private theorem box26378_10_gram1_run0_eq : (box26378_10_gram0_left.bind (run row26378Orientation.signs 1 0x7495)) = box26378_10_gram1_run0 := by decide +kernel

private theorem box26378_10_gram1_run : box26378_10_gram0_left.bind (run row26378Orientation.signs 1 0x7495) = box26378_10_gram1_run0 :=
  box26378_10_gram1_run0_eq

private def box26378_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_10_gram1_run0 0 0 4 5 (93251511405726) false).map Grid.toRows)
private def box26378_10_gram1_left : Option (Grid 12) := box26378_10_gram1_leftRows.map Grid.ofRows
private theorem box26378_10_gram1_left_eq : splitChild? row26378Orientation.signs box26378_10_gram1_run0 0 0 4 5 (93251511405726) false = box26378_10_gram1_left := by decide +kernel

private def box26378_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_10_gram1_run0 0 0 4 5 (93251511405726) true).map Grid.toRows)
private def box26378_10_gram1_right : Option (Grid 12) := box26378_10_gram1_rightRows.map Grid.ofRows
private theorem box26378_10_gram1_right_eq : splitChild? row26378Orientation.signs box26378_10_gram1_run0 0 0 4 5 (93251511405726) true = box26378_10_gram1_right := by decide +kernel

private def box26378_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_10_gram1_left.bind (run row26378Orientation.signs 32 0x527332a0a271213032a0a2712130ba5332a0a2715341a0412160a495a3957395a195719573549154a054b273b753607254a17681a27387a17051a3415341504132a0a49574957395a1957195935473549154a05454a1a341a0417495a19571949154a45153415041))).map Grid.toRows)
private def box26378_10_gram2_run0 : Option (Grid 12) := box26378_10_gram2_run0Rows.map Grid.ofRows
private theorem box26378_10_gram2_run0_eq : (box26378_10_gram1_left.bind (run row26378Orientation.signs 32 0x527332a0a271213032a0a2712130ba5332a0a2715341a0412160a495a3957395a195719573549154a054b273b753607254a17681a27387a17051a3415341504132a0a49574957395a1957195935473549154a05454a1a341a0417495a19571949154a45153415041)) = box26378_10_gram2_run0 := by decide +kernel

private def box26378_10_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_10_gram2_run0.bind (run row26378Orientation.signs 20 0x527332a0a271213032a0a2712130ba5332a0a2715341a0412160a495a3957395a195719573549154))).map Grid.toRows)
private def box26378_10_gram2_run32 : Option (Grid 12) := box26378_10_gram2_run32Rows.map Grid.ofRows
private theorem box26378_10_gram2_run32_eq : (box26378_10_gram2_run0.bind (run row26378Orientation.signs 20 0x527332a0a271213032a0a2712130ba5332a0a2715341a0412160a495a3957395a195719573549154)) = box26378_10_gram2_run32 := by decide +kernel

private theorem box26378_10_gram2_run : box26378_10_gram1_left.bind (run row26378Orientation.signs 52 0x527332a0a271213032a0a2712130ba5332a0a2715341a0412160a495a3957395a195719573549154a054b273b753607254a17681a27387a17051a3415341504132a0a49574957395a1957195935473549154a05454a1a341a0417495a19571949154a45153415041) = box26378_10_gram2_run32 :=
  run_from_eq row26378Orientation.signs 32 20 0x527332a0a271213032a0a2712130ba5332a0a2715341a0412160a495a3957395a195719573549154a054b273b753607254a17681a27387a17051a3415341504132a0a49574957395a1957195935473549154a05454a1a341a0417495a19571949154a45153415041 box26378_10_gram2_run0_eq (box26378_10_gram2_run32_eq)

private def box26378_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_10_gram2_run32 0 0 4 5 (77545112096363) false).map Grid.toRows)
private def box26378_10_gram2_left : Option (Grid 12) := box26378_10_gram2_leftRows.map Grid.ofRows
private theorem box26378_10_gram2_left_eq : splitChild? row26378Orientation.signs box26378_10_gram2_run32 0 0 4 5 (77545112096363) false = box26378_10_gram2_left := by decide +kernel

private def box26378_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_10_gram2_run32 0 0 4 5 (77545112096363) true).map Grid.toRows)
private def box26378_10_gram2_right : Option (Grid 12) := box26378_10_gram2_rightRows.map Grid.ofRows
private theorem box26378_10_gram2_right_eq : splitChild? row26378Orientation.signs box26378_10_gram2_run32 0 0 4 5 (77545112096363) true = box26378_10_gram2_right := by decide +kernel

private def box26378_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_10_gram2_left.bind (run row26378Orientation.signs 22 0x7532527132a021a0a240524042b6b4a5a3957395a195719553945094a3549154a054b253a451905153415041))).map Grid.toRows)
private def box26378_10_gram3_run0 : Option (Grid 12) := box26378_10_gram3_run0Rows.map Grid.ofRows
private theorem box26378_10_gram3_run0_eq : (box26378_10_gram2_left.bind (run row26378Orientation.signs 22 0x7532527132a021a0a240524042b6b4a5a3957395a195719553945094a3549154a054b253a451905153415041)) = box26378_10_gram3_run0 := by decide +kernel

private theorem box26378_10_gram3_run : box26378_10_gram2_left.bind (run row26378Orientation.signs 22 0x7532527132a021a0a240524042b6b4a5a3957395a195719553945094a3549154a054b253a451905153415041) = box26378_10_gram3_run0 :=
  box26378_10_gram3_run0_eq

def box26378_10_gram3 : Tree 12 := .close 22 0x7532527132a021a0a240524042b6b4a5a3957395a195719553945094a3549154a054b253a451905153415041
private theorem box26378_10_gram3_checked : box26378_10_gram3.checkToFrom row26378Orientation.signs (fun _ => false) box26378_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box26378_10_gram3_run (by decide +kernel)

private def box26378_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_10_gram2_right.bind (run row26378Orientation.signs 19 0x52b352403240b3a842b6b4a5ba75ba53b753b25342a03250b3a8a495a3957395527353415041))).map Grid.toRows)
private def box26378_10_gram4_run0 : Option (Grid 12) := box26378_10_gram4_run0Rows.map Grid.ofRows
private theorem box26378_10_gram4_run0_eq : (box26378_10_gram2_right.bind (run row26378Orientation.signs 19 0x52b352403240b3a842b6b4a5ba75ba53b753b25342a03250b3a8a495a3957395527353415041)) = box26378_10_gram4_run0 := by decide +kernel

private theorem box26378_10_gram4_run : box26378_10_gram2_right.bind (run row26378Orientation.signs 19 0x52b352403240b3a842b6b4a5ba75ba53b753b25342a03250b3a8a495a3957395527353415041) = box26378_10_gram4_run0 :=
  box26378_10_gram4_run0_eq

def box26378_10_gram4 : Tree 12 := .close 19 0x52b352403240b3a842b6b4a5ba75ba53b753b25342a03250b3a8a495a3957395527353415041
private theorem box26378_10_gram4_checked : box26378_10_gram4.checkToFrom row26378Orientation.signs (fun _ => false) box26378_10_gram2_right = true :=
  Tree.checkToFrom_close_eq box26378_10_gram4_run (by decide +kernel)

def box26378_10_gram2 : Tree 12 := .split 52 0x527332a0a271213032a0a2712130ba5332a0a2715341a0412160a495a3957395a195719573549154a054b273b753607254a17681a27387a17051a3415341504132a0a49574957395a1957195935473549154a05454a1a341a0417495a19571949154a45153415041 4 5 (77545112096363) box26378_10_gram3 box26378_10_gram4
private theorem box26378_10_gram2_checked : box26378_10_gram2.checkToFrom row26378Orientation.signs (fun _ => false) box26378_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box26378_10_gram2_run box26378_10_gram2_left_eq box26378_10_gram2_right_eq box26378_10_gram3_checked box26378_10_gram4_checked

private def box26378_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_10_gram1_right.bind (run row26378Orientation.signs 17 0x2130325052102130325052105273ba5321603250a4957495a3957395605153415041))).map Grid.toRows)
private def box26378_10_gram5_run0 : Option (Grid 12) := box26378_10_gram5_run0Rows.map Grid.ofRows
private theorem box26378_10_gram5_run0_eq : (box26378_10_gram1_right.bind (run row26378Orientation.signs 17 0x2130325052102130325052105273ba5321603250a4957495a3957395605153415041)) = box26378_10_gram5_run0 := by decide +kernel

private theorem box26378_10_gram5_run : box26378_10_gram1_right.bind (run row26378Orientation.signs 17 0x2130325052102130325052105273ba5321603250a4957495a3957395605153415041) = box26378_10_gram5_run0 :=
  box26378_10_gram5_run0_eq

private def box26378_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_10_gram5_run0 0 0 4 5 (111339933914586) false).map Grid.toRows)
private def box26378_10_gram5_left : Option (Grid 12) := box26378_10_gram5_leftRows.map Grid.ofRows
private theorem box26378_10_gram5_left_eq : splitChild? row26378Orientation.signs box26378_10_gram5_run0 0 0 4 5 (111339933914586) false = box26378_10_gram5_left := by decide +kernel

private def box26378_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_10_gram5_run0 0 0 4 5 (111339933914586) true).map Grid.toRows)
private def box26378_10_gram5_right : Option (Grid 12) := box26378_10_gram5_rightRows.map Grid.ofRows
private theorem box26378_10_gram5_right_eq : splitChild? row26378Orientation.signs box26378_10_gram5_run0 0 0 4 5 (111339933914586) true = box26378_10_gram5_right := by decide +kernel

private def box26378_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_10_gram5_left.bind (run row26378Orientation.signs 32 0x52b332505240b3a842b6b4a5ba7552b3b253b7323250b3a8ba7552a473545273ba53b753b25342a032505210b3a8a4957495a3957395a2749354a0545273425353415041))).map Grid.toRows)
private def box26378_10_gram6_run0 : Option (Grid 12) := box26378_10_gram6_run0Rows.map Grid.ofRows
private theorem box26378_10_gram6_run0_eq : (box26378_10_gram5_left.bind (run row26378Orientation.signs 32 0x52b332505240b3a842b6b4a5ba7552b3b253b7323250b3a8ba7552a473545273ba53b753b25342a032505210b3a8a4957495a3957395a2749354a0545273425353415041)) = box26378_10_gram6_run0 := by decide +kernel

private def box26378_10_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_10_gram6_run0.bind (run row26378Orientation.signs 2 0x52b33250))).map Grid.toRows)
private def box26378_10_gram6_run32 : Option (Grid 12) := box26378_10_gram6_run32Rows.map Grid.ofRows
private theorem box26378_10_gram6_run32_eq : (box26378_10_gram6_run0.bind (run row26378Orientation.signs 2 0x52b33250)) = box26378_10_gram6_run32 := by decide +kernel

private theorem box26378_10_gram6_run : box26378_10_gram5_left.bind (run row26378Orientation.signs 34 0x52b332505240b3a842b6b4a5ba7552b3b253b7323250b3a8ba7552a473545273ba53b753b25342a032505210b3a8a4957495a3957395a2749354a0545273425353415041) = box26378_10_gram6_run32 :=
  run_from_eq row26378Orientation.signs 32 2 0x52b332505240b3a842b6b4a5ba7552b3b253b7323250b3a8ba7552a473545273ba53b753b25342a032505210b3a8a4957495a3957395a2749354a0545273425353415041 box26378_10_gram6_run0_eq (box26378_10_gram6_run32_eq)

def box26378_10_gram6 : Tree 12 := .close 34 0x52b332505240b3a842b6b4a5ba7552b3b253b7323250b3a8ba7552a473545273ba53b753b25342a032505210b3a8a4957495a3957395a2749354a0545273425353415041
private theorem box26378_10_gram6_checked : box26378_10_gram6.checkToFrom row26378Orientation.signs (fun _ => false) box26378_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box26378_10_gram6_run (by decide +kernel)

private def box26378_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_10_gram5_right.bind (run row26378Orientation.signs 25 0xb753b7323250b3a8ba7552b3b2735273b753b732735032505210b3a8a3957395935470545273b753b2535341504132505210))).map Grid.toRows)
private def box26378_10_gram7_run0 : Option (Grid 12) := box26378_10_gram7_run0Rows.map Grid.ofRows
private theorem box26378_10_gram7_run0_eq : (box26378_10_gram5_right.bind (run row26378Orientation.signs 25 0xb753b7323250b3a8ba7552b3b2735273b753b732735032505210b3a8a3957395935470545273b753b2535341504132505210)) = box26378_10_gram7_run0 := by decide +kernel

private theorem box26378_10_gram7_run : box26378_10_gram5_right.bind (run row26378Orientation.signs 25 0xb753b7323250b3a8ba7552b3b2735273b753b732735032505210b3a8a3957395935470545273b753b2535341504132505210) = box26378_10_gram7_run0 :=
  box26378_10_gram7_run0_eq

def box26378_10_gram7 : Tree 12 := .close 25 0xb753b7323250b3a8ba7552b3b2735273b753b732735032505210b3a8a3957395935470545273b753b2535341504132505210
private theorem box26378_10_gram7_checked : box26378_10_gram7.checkToFrom row26378Orientation.signs (fun _ => false) box26378_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box26378_10_gram7_run (by decide +kernel)

def box26378_10_gram5 : Tree 12 := .split 17 0x2130325052102130325052105273ba5321603250a4957495a3957395605153415041 4 5 (111339933914586) box26378_10_gram6 box26378_10_gram7
private theorem box26378_10_gram5_checked : box26378_10_gram5.checkToFrom row26378Orientation.signs (fun _ => false) box26378_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box26378_10_gram5_run box26378_10_gram5_left_eq box26378_10_gram5_right_eq box26378_10_gram6_checked box26378_10_gram7_checked

def box26378_10_gram1 : Tree 12 := .split 1 0x7495 4 5 (93251511405726) box26378_10_gram2 box26378_10_gram5
private theorem box26378_10_gram1_checked : box26378_10_gram1.checkToFrom row26378Orientation.signs (fun _ => false) box26378_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box26378_10_gram1_run box26378_10_gram1_left_eq box26378_10_gram1_right_eq box26378_10_gram2_checked box26378_10_gram5_checked

private def box26378_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_10_gram0_right.bind (run row26378Orientation.signs 26 0x507470325041745073503250521054977495739550747053534150417450549774955273705321607450325074a5739552a45041))).map Grid.toRows)
private def box26378_10_gram8_run0 : Option (Grid 12) := box26378_10_gram8_run0Rows.map Grid.ofRows
private theorem box26378_10_gram8_run0_eq : (box26378_10_gram0_right.bind (run row26378Orientation.signs 26 0x507470325041745073503250521054977495739550747053534150417450549774955273705321607450325074a5739552a45041)) = box26378_10_gram8_run0 := by decide +kernel

private theorem box26378_10_gram8_run : box26378_10_gram0_right.bind (run row26378Orientation.signs 26 0x507470325041745073503250521054977495739550747053534150417450549774955273705321607450325074a5739552a45041) = box26378_10_gram8_run0 :=
  box26378_10_gram8_run0_eq

def box26378_10_gram8 : Tree 12 := .close 26 0x507470325041745073503250521054977495739550747053534150417450549774955273705321607450325074a5739552a45041
private theorem box26378_10_gram8_checked : box26378_10_gram8.checkToFrom row26378Orientation.signs (fun _ => false) box26378_10_gram0_right = true :=
  Tree.checkToFrom_close_eq box26378_10_gram8_run (by decide +kernel)

def box26378_10_gram0 : Tree 12 := .split 13 0xa29752a93210b39892a773a5b795b395a04354a1546152615061 4 5 (129428356423446) box26378_10_gram1 box26378_10_gram8
private theorem box26378_10_gram0_checked : box26378_10_gram0.checkToFrom row26378Orientation.signs (fun _ => false) box26378_10_start = true :=
  Tree.checkToFrom_split_eq box26378_10_gram0_run box26378_10_gram0_left_eq box26378_10_gram0_right_eq box26378_10_gram1_checked box26378_10_gram8_checked

def box26378_10 : CoherenceTree 12 := .box box26378_10_gram0

theorem box26378_10_checked : box26378_10.withAngles row26378Pattern row26378Orientation.signs row26378Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26378Pattern) (s := row26378Orientation.signs) (cuts := row26378Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box26378_10_gram0)
    box26378_10_start_eq box26378_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
