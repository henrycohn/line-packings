module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9447Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9447Box10.Bounds

/-! # Gram checks for row 9447 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box9447_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_10_gram0_left.bind (run row9447Orientation.signs 9 0x324021404310403143104031431040314310))).map Grid.toRows)
private def box9447_10_gram1_run0 : Option (Grid 12) := box9447_10_gram1_run0Rows.map Grid.ofRows
private theorem box9447_10_gram1_run0_eq : (box9447_10_gram0_left.bind (run row9447Orientation.signs 9 0x324021404310403143104031431040314310)) = box9447_10_gram1_run0 := by decide +kernel

private theorem box9447_10_gram1_run : box9447_10_gram0_left.bind (run row9447Orientation.signs 9 0x324021404310403143104031431040314310) = box9447_10_gram1_run0 :=
  box9447_10_gram1_run0_eq

private def box9447_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_10_gram1_run0 0 0 6 7 (106676292843335) false).map Grid.toRows)
private def box9447_10_gram1_left : Option (Grid 12) := box9447_10_gram1_leftRows.map Grid.ofRows
private theorem box9447_10_gram1_left_eq : splitChild? row9447Orientation.signs box9447_10_gram1_run0 0 0 6 7 (106676292843335) false = box9447_10_gram1_left := by decide +kernel

private def box9447_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_10_gram1_run0 0 0 6 7 (106676292843335) true).map Grid.toRows)
private def box9447_10_gram1_right : Option (Grid 12) := box9447_10_gram1_rightRows.map Grid.ofRows
private theorem box9447_10_gram1_right_eq : splitChild? row9447Orientation.signs box9447_10_gram1_run0 0 0 6 7 (106676292843335) true = box9447_10_gram1_right := by decide +kernel

private theorem box9447_10_gram2_run : box9447_10_gram1_left.bind (run row9447Orientation.signs 0 0x0) = box9447_10_gram1_left :=
  run_from_zero row9447Orientation.signs 0 box9447_10_gram1_left

private def box9447_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_10_gram1_left 0 0 7 8 (74983650737726) false).map Grid.toRows)
private def box9447_10_gram2_left : Option (Grid 12) := box9447_10_gram2_leftRows.map Grid.ofRows
private theorem box9447_10_gram2_left_eq : splitChild? row9447Orientation.signs box9447_10_gram1_left 0 0 7 8 (74983650737726) false = box9447_10_gram2_left := by decide +kernel

private def box9447_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_10_gram1_left 0 0 7 8 (74983650737726) true).map Grid.toRows)
private def box9447_10_gram2_right : Option (Grid 12) := box9447_10_gram2_rightRows.map Grid.ofRows
private theorem box9447_10_gram2_right_eq : splitChild? row9447Orientation.signs box9447_10_gram1_left 0 0 7 8 (74983650737726) true = box9447_10_gram2_right := by decide +kernel

private def box9447_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_10_gram2_left.bind (run row9447Orientation.signs 32 0xa387b086608487a3a183a07340a1a480a38787a3a183a07340a1a480a38787a3a183a07340a1a480a38787a3324040a1a38787a3a183a073a38787a37230a38770838173))).map Grid.toRows)
private def box9447_10_gram3_run0 : Option (Grid 12) := box9447_10_gram3_run0Rows.map Grid.ofRows
private theorem box9447_10_gram3_run0_eq : (box9447_10_gram2_left.bind (run row9447Orientation.signs 32 0xa387b086608487a3a183a07340a1a480a38787a3a183a07340a1a480a38787a3a183a07340a1a480a38787a3324040a1a38787a3a183a073a38787a37230a38770838173)) = box9447_10_gram3_run0 := by decide +kernel

private def box9447_10_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_10_gram3_run0.bind (run row9447Orientation.signs 2 0xa387b086))).map Grid.toRows)
private def box9447_10_gram3_run32 : Option (Grid 12) := box9447_10_gram3_run32Rows.map Grid.ofRows
private theorem box9447_10_gram3_run32_eq : (box9447_10_gram3_run0.bind (run row9447Orientation.signs 2 0xa387b086)) = box9447_10_gram3_run32 := by decide +kernel

private theorem box9447_10_gram3_run : box9447_10_gram2_left.bind (run row9447Orientation.signs 34 0xa387b086608487a3a183a07340a1a480a38787a3a183a07340a1a480a38787a3a183a07340a1a480a38787a3324040a1a38787a3a183a073a38787a37230a38770838173) = box9447_10_gram3_run32 :=
  run_from_eq row9447Orientation.signs 32 2 0xa387b086608487a3a183a07340a1a480a38787a3a183a07340a1a480a38787a3a183a07340a1a480a38787a3324040a1a38787a3a183a073a38787a37230a38770838173 box9447_10_gram3_run0_eq (box9447_10_gram3_run32_eq)

private def box9447_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_10_gram3_run32 0 0 6 7 (67727327551022) false).map Grid.toRows)
private def box9447_10_gram3_left : Option (Grid 12) := box9447_10_gram3_leftRows.map Grid.ofRows
private theorem box9447_10_gram3_left_eq : splitChild? row9447Orientation.signs box9447_10_gram3_run32 0 0 6 7 (67727327551022) false = box9447_10_gram3_left := by decide +kernel

private def box9447_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_10_gram3_run32 0 0 6 7 (67727327551022) true).map Grid.toRows)
private def box9447_10_gram3_right : Option (Grid 12) := box9447_10_gram3_rightRows.map Grid.ofRows
private theorem box9447_10_gram3_right_eq : splitChild? row9447Orientation.signs box9447_10_gram3_run32 0 0 6 7 (67727327551022) true = box9447_10_gram3_right := by decide +kernel

private def box9447_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_10_gram3_left.bind (run row9447Orientation.signs 15 0x98b79742972192b8b28774b6748672864286827674838273726382406320))).map Grid.toRows)
private def box9447_10_gram4_run0 : Option (Grid 12) := box9447_10_gram4_run0Rows.map Grid.ofRows
private theorem box9447_10_gram4_run0_eq : (box9447_10_gram3_left.bind (run row9447Orientation.signs 15 0x98b79742972192b8b28774b6748672864286827674838273726382406320)) = box9447_10_gram4_run0 := by decide +kernel

private theorem box9447_10_gram4_run : box9447_10_gram3_left.bind (run row9447Orientation.signs 15 0x98b79742972192b8b28774b6748672864286827674838273726382406320) = box9447_10_gram4_run0 :=
  box9447_10_gram4_run0_eq

def box9447_10_gram4 : Tree 12 := .close 15 0x98b79742972192b8b28774b6748672864286827674838273726382406320
private theorem box9447_10_gram4_checked : box9447_10_gram4.checkToFrom row9447Orientation.signs (fun _ => false) box9447_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box9447_10_gram4_run (by decide +kernel)

private def box9447_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_10_gram3_right.bind (run row9447Orientation.signs 21 0xb486b876b47676b4768487a3b463b4324310b387a387638774b67486b876b37687a3748340a1b480a480))).map Grid.toRows)
private def box9447_10_gram5_run0 : Option (Grid 12) := box9447_10_gram5_run0Rows.map Grid.ofRows
private theorem box9447_10_gram5_run0_eq : (box9447_10_gram3_right.bind (run row9447Orientation.signs 21 0xb486b876b47676b4768487a3b463b4324310b387a387638774b67486b876b37687a3748340a1b480a480)) = box9447_10_gram5_run0 := by decide +kernel

private theorem box9447_10_gram5_run : box9447_10_gram3_right.bind (run row9447Orientation.signs 21 0xb486b876b47676b4768487a3b463b4324310b387a387638774b67486b876b37687a3748340a1b480a480) = box9447_10_gram5_run0 :=
  box9447_10_gram5_run0_eq

def box9447_10_gram5 : Tree 12 := .close 21 0xb486b876b47676b4768487a3b463b4324310b387a387638774b67486b876b37687a3748340a1b480a480
private theorem box9447_10_gram5_checked : box9447_10_gram5.checkToFrom row9447Orientation.signs (fun _ => false) box9447_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box9447_10_gram5_run (by decide +kernel)

def box9447_10_gram3 : Tree 12 := .split 34 0xa387b086608487a3a183a07340a1a480a38787a3a183a07340a1a480a38787a3a183a07340a1a480a38787a3324040a1a38787a3a183a073a38787a37230a38770838173 6 7 (67727327551022) box9447_10_gram4 box9447_10_gram5
private theorem box9447_10_gram3_checked : box9447_10_gram3.checkToFrom row9447Orientation.signs (fun _ => false) box9447_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box9447_10_gram3_run box9447_10_gram3_left_eq box9447_10_gram3_right_eq box9447_10_gram4_checked box9447_10_gram5_checked

private def box9447_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_10_gram2_right.bind (run row9447Orientation.signs 1 0x7483))).map Grid.toRows)
private def box9447_10_gram6_run0 : Option (Grid 12) := box9447_10_gram6_run0Rows.map Grid.ofRows
private theorem box9447_10_gram6_run0_eq : (box9447_10_gram2_right.bind (run row9447Orientation.signs 1 0x7483)) = box9447_10_gram6_run0 := by decide +kernel

private theorem box9447_10_gram6_run : box9447_10_gram2_right.bind (run row9447Orientation.signs 1 0x7483) = box9447_10_gram6_run0 :=
  box9447_10_gram6_run0_eq

private def box9447_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_10_gram6_run0 0 0 6 7 (67727327551022) false).map Grid.toRows)
private def box9447_10_gram6_left : Option (Grid 12) := box9447_10_gram6_leftRows.map Grid.ofRows
private theorem box9447_10_gram6_left_eq : splitChild? row9447Orientation.signs box9447_10_gram6_run0 0 0 6 7 (67727327551022) false = box9447_10_gram6_left := by decide +kernel

private def box9447_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_10_gram6_run0 0 0 6 7 (67727327551022) true).map Grid.toRows)
private def box9447_10_gram6_right : Option (Grid 12) := box9447_10_gram6_rightRows.map Grid.ofRows
private theorem box9447_10_gram6_right_eq : splitChild? row9447Orientation.signs box9447_10_gram6_run0 0 0 6 7 (67727327551022) true = box9447_10_gram6_right := by decide +kernel

private def box9447_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_10_gram6_left.bind (run row9447Orientation.signs 1 0x7486))).map Grid.toRows)
private def box9447_10_gram7_run0 : Option (Grid 12) := box9447_10_gram7_run0Rows.map Grid.ofRows
private theorem box9447_10_gram7_run0_eq : (box9447_10_gram6_left.bind (run row9447Orientation.signs 1 0x7486)) = box9447_10_gram7_run0 := by decide +kernel

private theorem box9447_10_gram7_run : box9447_10_gram6_left.bind (run row9447Orientation.signs 1 0x7486) = box9447_10_gram7_run0 :=
  box9447_10_gram7_run0_eq

private def box9447_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_10_gram7_run0 0 0 7 8 (96116716691252) false).map Grid.toRows)
private def box9447_10_gram7_left : Option (Grid 12) := box9447_10_gram7_leftRows.map Grid.ofRows
private theorem box9447_10_gram7_left_eq : splitChild? row9447Orientation.signs box9447_10_gram7_run0 0 0 7 8 (96116716691252) false = box9447_10_gram7_left := by decide +kernel

private def box9447_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_10_gram7_run0 0 0 7 8 (96116716691252) true).map Grid.toRows)
private def box9447_10_gram7_right : Option (Grid 12) := box9447_10_gram7_rightRows.map Grid.ofRows
private theorem box9447_10_gram7_right_eq : splitChild? row9447Orientation.signs box9447_10_gram7_run0 0 0 7 8 (96116716691252) true = box9447_10_gram7_right := by decide +kernel

private def box9447_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_10_gram7_left.bind (run row9447Orientation.signs 1 0x7486))).map Grid.toRows)
private def box9447_10_gram8_run0 : Option (Grid 12) := box9447_10_gram8_run0Rows.map Grid.ofRows
private theorem box9447_10_gram8_run0_eq : (box9447_10_gram7_left.bind (run row9447Orientation.signs 1 0x7486)) = box9447_10_gram8_run0 := by decide +kernel

private theorem box9447_10_gram8_run : box9447_10_gram7_left.bind (run row9447Orientation.signs 1 0x7486) = box9447_10_gram8_run0 :=
  box9447_10_gram8_run0_eq

private def box9447_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_10_gram8_run0 0 0 6 7 (48252844904866) false).map Grid.toRows)
private def box9447_10_gram8_left : Option (Grid 12) := box9447_10_gram8_leftRows.map Grid.ofRows
private theorem box9447_10_gram8_left_eq : splitChild? row9447Orientation.signs box9447_10_gram8_run0 0 0 6 7 (48252844904866) false = box9447_10_gram8_left := by decide +kernel

private def box9447_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_10_gram8_run0 0 0 6 7 (48252844904866) true).map Grid.toRows)
private def box9447_10_gram8_right : Option (Grid 12) := box9447_10_gram8_rightRows.map Grid.ofRows
private theorem box9447_10_gram8_right_eq : splitChild? row9447Orientation.signs box9447_10_gram8_run0 0 0 6 7 (48252844904866) true = box9447_10_gram8_right := by decide +kernel

private def box9447_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_10_gram8_left.bind (run row9447Orientation.signs 8 0x876474b997b89764978474b67486b476))).map Grid.toRows)
private def box9447_10_gram9_run0 : Option (Grid 12) := box9447_10_gram9_run0Rows.map Grid.ofRows
private theorem box9447_10_gram9_run0_eq : (box9447_10_gram8_left.bind (run row9447Orientation.signs 8 0x876474b997b89764978474b67486b476)) = box9447_10_gram9_run0 := by decide +kernel

private theorem box9447_10_gram9_run : box9447_10_gram8_left.bind (run row9447Orientation.signs 8 0x876474b997b89764978474b67486b476) = box9447_10_gram9_run0 :=
  box9447_10_gram9_run0_eq

def box9447_10_gram9 : Tree 12 := .close 8 0x876474b997b89764978474b67486b476
private theorem box9447_10_gram9_checked : box9447_10_gram9.checkToFrom row9447Orientation.signs (fun _ => false) box9447_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box9447_10_gram9_run (by decide +kernel)

private def box9447_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_10_gram8_right.bind (run row9447Orientation.signs 3 0x74b67486b476))).map Grid.toRows)
private def box9447_10_gram10_run0 : Option (Grid 12) := box9447_10_gram10_run0Rows.map Grid.ofRows
private theorem box9447_10_gram10_run0_eq : (box9447_10_gram8_right.bind (run row9447Orientation.signs 3 0x74b67486b476)) = box9447_10_gram10_run0 := by decide +kernel

private theorem box9447_10_gram10_run : box9447_10_gram8_right.bind (run row9447Orientation.signs 3 0x74b67486b476) = box9447_10_gram10_run0 :=
  box9447_10_gram10_run0_eq

def box9447_10_gram10 : Tree 12 := .close 3 0x74b67486b476
private theorem box9447_10_gram10_checked : box9447_10_gram10.checkToFrom row9447Orientation.signs (fun _ => false) box9447_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box9447_10_gram10_run (by decide +kernel)

def box9447_10_gram8 : Tree 12 := .split 1 0x7486 6 7 (48252844904866) box9447_10_gram9 box9447_10_gram10
private theorem box9447_10_gram8_checked : box9447_10_gram8.checkToFrom row9447Orientation.signs (fun _ => false) box9447_10_gram7_left = true :=
  Tree.checkToFrom_split_eq box9447_10_gram8_run box9447_10_gram8_left_eq box9447_10_gram8_right_eq box9447_10_gram9_checked box9447_10_gram10_checked

private def box9447_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_10_gram7_right.bind (run row9447Orientation.signs 1 0xa387))).map Grid.toRows)
private def box9447_10_gram11_run0 : Option (Grid 12) := box9447_10_gram11_run0Rows.map Grid.ofRows
private theorem box9447_10_gram11_run0_eq : (box9447_10_gram7_right.bind (run row9447Orientation.signs 1 0xa387)) = box9447_10_gram11_run0 := by decide +kernel

private theorem box9447_10_gram11_run : box9447_10_gram7_right.bind (run row9447Orientation.signs 1 0xa387) = box9447_10_gram11_run0 :=
  box9447_10_gram11_run0_eq

private def box9447_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_10_gram11_run0 0 0 6 7 (48252844904866) false).map Grid.toRows)
private def box9447_10_gram11_left : Option (Grid 12) := box9447_10_gram11_leftRows.map Grid.ofRows
private theorem box9447_10_gram11_left_eq : splitChild? row9447Orientation.signs box9447_10_gram11_run0 0 0 6 7 (48252844904866) false = box9447_10_gram11_left := by decide +kernel

private def box9447_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_10_gram11_run0 0 0 6 7 (48252844904866) true).map Grid.toRows)
private def box9447_10_gram11_right : Option (Grid 12) := box9447_10_gram11_rightRows.map Grid.ofRows
private theorem box9447_10_gram11_right_eq : splitChild? row9447Orientation.signs box9447_10_gram11_run0 0 0 6 7 (48252844904866) true = box9447_10_gram11_right := by decide +kernel

private def box9447_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_10_gram11_left.bind (run row9447Orientation.signs 32 0x63a82163a6712130321063a8a18371632163b1326132a6712130321063a8b1868164a1834263716321636132a67143212130321063a88164a183716321636132a6712130321063a897648164a1834263716321636132a67143612130321063a88164a18371632163b4326132a67143612130321063a88164716321636132a6712130321063a8216397b26132a67172612130321063a8b286b376b2768276427692637263716321636132a671934121303210216391422130321063a8a183a673716321632130321063a8a68774b67486b17681762176ba64a67372637163))).map Grid.toRows)
private def box9447_10_gram12_run0 : Option (Grid 12) := box9447_10_gram12_run0Rows.map Grid.ofRows
private theorem box9447_10_gram12_run0_eq : (box9447_10_gram11_left.bind (run row9447Orientation.signs 32 0x63a82163a6712130321063a8a18371632163b1326132a6712130321063a8b1868164a1834263716321636132a67143212130321063a88164a183716321636132a6712130321063a897648164a1834263716321636132a67143612130321063a88164a18371632163b4326132a67143612130321063a88164716321636132a6712130321063a8216397b26132a67172612130321063a8b286b376b2768276427692637263716321636132a671934121303210216391422130321063a8a183a673716321632130321063a8a68774b67486b17681762176ba64a67372637163)) = box9447_10_gram12_run0 := by decide +kernel

private def box9447_10_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_10_gram12_run0.bind (run row9447Orientation.signs 32 0x63a82163a6712130321063a8a18371632163b1326132a6712130321063a8b1868164a1834263716321636132a67143212130321063a88164a183716321636132a6712130321063a897648164a1834263716321636132a67143612130321063a88164a18371632163b4326132a67143612130321063a88164716321636132a6712130321063a8216397b26132a67172612130321063a8b286b376b2768276))).map Grid.toRows)
private def box9447_10_gram12_run32 : Option (Grid 12) := box9447_10_gram12_run32Rows.map Grid.ofRows
private theorem box9447_10_gram12_run32_eq : (box9447_10_gram12_run0.bind (run row9447Orientation.signs 32 0x63a82163a6712130321063a8a18371632163b1326132a6712130321063a8b1868164a1834263716321636132a67143212130321063a88164a183716321636132a6712130321063a897648164a1834263716321636132a67143612130321063a88164a18371632163b4326132a67143612130321063a88164716321636132a6712130321063a8216397b26132a67172612130321063a8b286b376b2768276)) = box9447_10_gram12_run32 := by decide +kernel

private def box9447_10_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_10_gram12_run32.bind (run row9447Orientation.signs 32 0x63a82163a6712130321063a8a18371632163b1326132a6712130321063a8b1868164a1834263716321636132a67143212130321063a88164a183716321636132a6712130321063a897648164a1834263716321636132a671436121303210))).map Grid.toRows)
private def box9447_10_gram12_run64 : Option (Grid 12) := box9447_10_gram12_run64Rows.map Grid.ofRows
private theorem box9447_10_gram12_run64_eq : (box9447_10_gram12_run32.bind (run row9447Orientation.signs 32 0x63a82163a6712130321063a8a18371632163b1326132a6712130321063a8b1868164a1834263716321636132a67143212130321063a88164a183716321636132a6712130321063a897648164a1834263716321636132a671436121303210)) = box9447_10_gram12_run64 := by decide +kernel

private def box9447_10_gram12_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_10_gram12_run64.bind (run row9447Orientation.signs 15 0x63a82163a6712130321063a8a18371632163b1326132a6712130321063a8))).map Grid.toRows)
private def box9447_10_gram12_run96 : Option (Grid 12) := box9447_10_gram12_run96Rows.map Grid.ofRows
private theorem box9447_10_gram12_run96_eq : (box9447_10_gram12_run64.bind (run row9447Orientation.signs 15 0x63a82163a6712130321063a8a18371632163b1326132a6712130321063a8)) = box9447_10_gram12_run96 := by decide +kernel

private theorem box9447_10_gram12_run : box9447_10_gram11_left.bind (run row9447Orientation.signs 111 0x63a82163a6712130321063a8a18371632163b1326132a6712130321063a8b1868164a1834263716321636132a67143212130321063a88164a183716321636132a6712130321063a897648164a1834263716321636132a67143612130321063a88164a18371632163b4326132a67143612130321063a88164716321636132a6712130321063a8216397b26132a67172612130321063a8b286b376b2768276427692637263716321636132a671934121303210216391422130321063a8a183a673716321632130321063a8a68774b67486b17681762176ba64a67372637163) = box9447_10_gram12_run96 :=
  run_from_eq row9447Orientation.signs 32 79 0x63a82163a6712130321063a8a18371632163b1326132a6712130321063a8b1868164a1834263716321636132a67143212130321063a88164a183716321636132a6712130321063a897648164a1834263716321636132a67143612130321063a88164a18371632163b4326132a67143612130321063a88164716321636132a6712130321063a8216397b26132a67172612130321063a8b286b376b2768276427692637263716321636132a671934121303210216391422130321063a8a183a673716321632130321063a8a68774b67486b17681762176ba64a67372637163 box9447_10_gram12_run0_eq (run_from_eq row9447Orientation.signs 32 47 0x63a82163a6712130321063a8a18371632163b1326132a6712130321063a8b1868164a1834263716321636132a67143212130321063a88164a183716321636132a6712130321063a897648164a1834263716321636132a67143612130321063a88164a18371632163b4326132a67143612130321063a88164716321636132a6712130321063a8216397b26132a67172612130321063a8b286b376b2768276 box9447_10_gram12_run32_eq (run_from_eq row9447Orientation.signs 32 15 0x63a82163a6712130321063a8a18371632163b1326132a6712130321063a8b1868164a1834263716321636132a67143212130321063a88164a183716321636132a6712130321063a897648164a1834263716321636132a671436121303210 box9447_10_gram12_run64_eq (box9447_10_gram12_run96_eq)))

private def box9447_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_10_gram12_run96 0 0 7 8 (106683249668015) false).map Grid.toRows)
private def box9447_10_gram12_left : Option (Grid 12) := box9447_10_gram12_leftRows.map Grid.ofRows
private theorem box9447_10_gram12_left_eq : splitChild? row9447Orientation.signs box9447_10_gram12_run96 0 0 7 8 (106683249668015) false = box9447_10_gram12_left := by decide +kernel

private def box9447_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_10_gram12_run96 0 0 7 8 (106683249668015) true).map Grid.toRows)
private def box9447_10_gram12_right : Option (Grid 12) := box9447_10_gram12_rightRows.map Grid.ofRows
private theorem box9447_10_gram12_right_eq : splitChild? row9447Orientation.signs box9447_10_gram12_run96 0 0 7 8 (106683249668015) true = box9447_10_gram12_right := by decide +kernel

private def box9447_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_10_gram12_left.bind (run row9447Orientation.signs 32 0x329692a5a2959684986496b3a27392637263964393424321a9402130321090b898b793b7b387b0879087a48692a59764a273a073807342632163b06370639632603140314321a9b8b3a863a8ba87a687a38774869364708390426032ba71))).map Grid.toRows)
private def box9447_10_gram13_run0 : Option (Grid 12) := box9447_10_gram13_run0Rows.map Grid.ofRows
private theorem box9447_10_gram13_run0_eq : (box9447_10_gram12_left.bind (run row9447Orientation.signs 32 0x329692a5a2959684986496b3a27392637263964393424321a9402130321090b898b793b7b387b0879087a48692a59764a273a073807342632163b06370639632603140314321a9b8b3a863a8ba87a687a38774869364708390426032ba71)) = box9447_10_gram13_run0 := by decide +kernel

private def box9447_10_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_10_gram13_run0.bind (run row9447Orientation.signs 15 0x329692a5a2959684986496b3a27392637263964393424321a94021303210))).map Grid.toRows)
private def box9447_10_gram13_run32 : Option (Grid 12) := box9447_10_gram13_run32Rows.map Grid.ofRows
private theorem box9447_10_gram13_run32_eq : (box9447_10_gram13_run0.bind (run row9447Orientation.signs 15 0x329692a5a2959684986496b3a27392637263964393424321a94021303210)) = box9447_10_gram13_run32 := by decide +kernel

private theorem box9447_10_gram13_run : box9447_10_gram12_left.bind (run row9447Orientation.signs 47 0x329692a5a2959684986496b3a27392637263964393424321a9402130321090b898b793b7b387b0879087a48692a59764a273a073807342632163b06370639632603140314321a9b8b3a863a8ba87a687a38774869364708390426032ba71) = box9447_10_gram13_run32 :=
  run_from_eq row9447Orientation.signs 32 15 0x329692a5a2959684986496b3a27392637263964393424321a9402130321090b898b793b7b387b0879087a48692a59764a273a073807342632163b06370639632603140314321a9b8b3a863a8ba87a687a38774869364708390426032ba71 box9447_10_gram13_run0_eq (box9447_10_gram13_run32_eq)

def box9447_10_gram13 : Tree 12 := .close 47 0x329692a5a2959684986496b3a27392637263964393424321a9402130321090b898b793b7b387b0879087a48692a59764a273a073807342632163b06370639632603140314321a9b8b3a863a8ba87a687a38774869364708390426032ba71
private theorem box9447_10_gram13_checked : box9447_10_gram13.checkToFrom row9447Orientation.signs (fun _ => false) box9447_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box9447_10_gram13_run (by decide +kernel)

private def box9447_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_10_gram12_right.bind (run row9447Orientation.signs 32 0x96739763964343929342963243212130321063a893b7b387b37692a5a295b364a67392634263216396439342a6714361432121303210a9b863a8a9b793b7a187b37692a5b3648164a673a2734263716321636132ba71a6714361a941432121303210a9b863a891b7ba87a187b1648164a183a673b4634263b163716321636132ba7143612130321063a8a687a387a187b376b3647183216361324361432121303210))).map Grid.toRows)
private def box9447_10_gram14_run0 : Option (Grid 12) := box9447_10_gram14_run0Rows.map Grid.ofRows
private theorem box9447_10_gram14_run0_eq : (box9447_10_gram12_right.bind (run row9447Orientation.signs 32 0x96739763964343929342963243212130321063a893b7b387b37692a5a295b364a67392634263216396439342a6714361432121303210a9b863a8a9b793b7a187b37692a5b3648164a673a2734263716321636132ba71a6714361a941432121303210a9b863a891b7ba87a187b1648164a183a673b4634263b163716321636132ba7143612130321063a8a687a387a187b376b3647183216361324361432121303210)) = box9447_10_gram14_run0 := by decide +kernel

private def box9447_10_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_10_gram14_run0.bind (run row9447Orientation.signs 32 0x96739763964343929342963243212130321063a893b7b387b37692a5a295b364a67392634263216396439342a6714361432121303210a9b863a8a9b793b7a187b37692a5b3648164a673a2734263716321636132ba71a6714361a941432121303210))).map Grid.toRows)
private def box9447_10_gram14_run32 : Option (Grid 12) := box9447_10_gram14_run32Rows.map Grid.ofRows
private theorem box9447_10_gram14_run32_eq : (box9447_10_gram14_run0.bind (run row9447Orientation.signs 32 0x96739763964343929342963243212130321063a893b7b387b37692a5a295b364a67392634263216396439342a6714361432121303210a9b863a8a9b793b7a187b37692a5b3648164a673a2734263716321636132ba71a6714361a941432121303210)) = box9447_10_gram14_run32 := by decide +kernel

private def box9447_10_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_10_gram14_run32.bind (run row9447Orientation.signs 17 0x96739763964343929342963243212130321063a893b7b387b37692a5a295b364a673))).map Grid.toRows)
private def box9447_10_gram14_run64 : Option (Grid 12) := box9447_10_gram14_run64Rows.map Grid.ofRows
private theorem box9447_10_gram14_run64_eq : (box9447_10_gram14_run32.bind (run row9447Orientation.signs 17 0x96739763964343929342963243212130321063a893b7b387b37692a5a295b364a673)) = box9447_10_gram14_run64 := by decide +kernel

private theorem box9447_10_gram14_run : box9447_10_gram12_right.bind (run row9447Orientation.signs 81 0x96739763964343929342963243212130321063a893b7b387b37692a5a295b364a67392634263216396439342a6714361432121303210a9b863a8a9b793b7a187b37692a5b3648164a673a2734263716321636132ba71a6714361a941432121303210a9b863a891b7ba87a187b1648164a183a673b4634263b163716321636132ba7143612130321063a8a687a387a187b376b3647183216361324361432121303210) = box9447_10_gram14_run64 :=
  run_from_eq row9447Orientation.signs 32 49 0x96739763964343929342963243212130321063a893b7b387b37692a5a295b364a67392634263216396439342a6714361432121303210a9b863a8a9b793b7a187b37692a5b3648164a673a2734263716321636132ba71a6714361a941432121303210a9b863a891b7ba87a187b1648164a183a673b4634263b163716321636132ba7143612130321063a8a687a387a187b376b3647183216361324361432121303210 box9447_10_gram14_run0_eq (run_from_eq row9447Orientation.signs 32 17 0x96739763964343929342963243212130321063a893b7b387b37692a5a295b364a67392634263216396439342a6714361432121303210a9b863a8a9b793b7a187b37692a5b3648164a673a2734263716321636132ba71a6714361a941432121303210 box9447_10_gram14_run32_eq (box9447_10_gram14_run64_eq))

def box9447_10_gram14 : Tree 12 := .close 81 0x96739763964343929342963243212130321063a893b7b387b37692a5a295b364a67392634263216396439342a6714361432121303210a9b863a8a9b793b7a187b37692a5b3648164a673a2734263716321636132ba71a6714361a941432121303210a9b863a891b7ba87a187b1648164a183a673b4634263b163716321636132ba7143612130321063a8a687a387a187b376b3647183216361324361432121303210
private theorem box9447_10_gram14_checked : box9447_10_gram14.checkToFrom row9447Orientation.signs (fun _ => false) box9447_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box9447_10_gram14_run (by decide +kernel)

def box9447_10_gram12 : Tree 12 := .split 111 0x63a82163a6712130321063a8a18371632163b1326132a6712130321063a8b1868164a1834263716321636132a67143212130321063a88164a183716321636132a6712130321063a897648164a1834263716321636132a67143612130321063a88164a18371632163b4326132a67143612130321063a88164716321636132a6712130321063a8216397b26132a67172612130321063a8b286b376b2768276427692637263716321636132a671934121303210216391422130321063a8a183a673716321632130321063a8a68774b67486b17681762176ba64a67372637163 7 8 (106683249668015) box9447_10_gram13 box9447_10_gram14
private theorem box9447_10_gram12_checked : box9447_10_gram12.checkToFrom row9447Orientation.signs (fun _ => false) box9447_10_gram11_left = true :=
  Tree.checkToFrom_split_eq box9447_10_gram12_run box9447_10_gram12_left_eq box9447_10_gram12_right_eq box9447_10_gram13_checked box9447_10_gram14_checked

private def box9447_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_10_gram11_right.bind (run row9447Orientation.signs 32 0x6321213032102176618481747183814321304310321074b643762176618481748143b432403121304310321074b64376b43240312130321074b6b3764376b276427621767263b4323210638774b67486b476b376b27621767263))).map Grid.toRows)
private def box9447_10_gram15_run0 : Option (Grid 12) := box9447_10_gram15_run0Rows.map Grid.ofRows
private theorem box9447_10_gram15_run0_eq : (box9447_10_gram11_right.bind (run row9447Orientation.signs 32 0x6321213032102176618481747183814321304310321074b643762176618481748143b432403121304310321074b64376b43240312130321074b6b3764376b276427621767263b4323210638774b67486b476b376b27621767263)) = box9447_10_gram15_run0 := by decide +kernel

private def box9447_10_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_10_gram15_run0.bind (run row9447Orientation.signs 13 0x6321213032102176618481747183814321304310321074b64376))).map Grid.toRows)
private def box9447_10_gram15_run32 : Option (Grid 12) := box9447_10_gram15_run32Rows.map Grid.ofRows
private theorem box9447_10_gram15_run32_eq : (box9447_10_gram15_run0.bind (run row9447Orientation.signs 13 0x6321213032102176618481747183814321304310321074b64376)) = box9447_10_gram15_run32 := by decide +kernel

private theorem box9447_10_gram15_run : box9447_10_gram11_right.bind (run row9447Orientation.signs 45 0x6321213032102176618481747183814321304310321074b643762176618481748143b432403121304310321074b64376b43240312130321074b6b3764376b276427621767263b4323210638774b67486b476b376b27621767263) = box9447_10_gram15_run32 :=
  run_from_eq row9447Orientation.signs 32 13 0x6321213032102176618481747183814321304310321074b643762176618481748143b432403121304310321074b64376b43240312130321074b6b3764376b276427621767263b4323210638774b67486b476b376b27621767263 box9447_10_gram15_run0_eq (box9447_10_gram15_run32_eq)

def box9447_10_gram15 : Tree 12 := .close 45 0x6321213032102176618481747183814321304310321074b643762176618481748143b432403121304310321074b64376b43240312130321074b6b3764376b276427621767263b4323210638774b67486b476b376b27621767263
private theorem box9447_10_gram15_checked : box9447_10_gram15.checkToFrom row9447Orientation.signs (fun _ => false) box9447_10_gram11_right = true :=
  Tree.checkToFrom_close_eq box9447_10_gram15_run (by decide +kernel)

def box9447_10_gram11 : Tree 12 := .split 1 0xa387 6 7 (48252844904866) box9447_10_gram12 box9447_10_gram15
private theorem box9447_10_gram11_checked : box9447_10_gram11.checkToFrom row9447Orientation.signs (fun _ => false) box9447_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box9447_10_gram11_run box9447_10_gram11_left_eq box9447_10_gram11_right_eq box9447_10_gram12_checked box9447_10_gram15_checked

def box9447_10_gram7 : Tree 12 := .split 1 0x7486 7 8 (96116716691252) box9447_10_gram8 box9447_10_gram11
private theorem box9447_10_gram7_checked : box9447_10_gram7.checkToFrom row9447Orientation.signs (fun _ => false) box9447_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box9447_10_gram7_run box9447_10_gram7_left_eq box9447_10_gram7_right_eq box9447_10_gram8_checked box9447_10_gram11_checked

private theorem box9447_10_gram16_run : box9447_10_gram6_right.bind (run row9447Orientation.signs 0 0x0) = box9447_10_gram6_right :=
  run_from_zero row9447Orientation.signs 0 box9447_10_gram6_right

private def box9447_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_10_gram6_right 0 0 7 8 (96116716691252) false).map Grid.toRows)
private def box9447_10_gram16_left : Option (Grid 12) := box9447_10_gram16_leftRows.map Grid.ofRows
private theorem box9447_10_gram16_left_eq : splitChild? row9447Orientation.signs box9447_10_gram6_right 0 0 7 8 (96116716691252) false = box9447_10_gram16_left := by decide +kernel

private def box9447_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_10_gram6_right 0 0 7 8 (96116716691252) true).map Grid.toRows)
private def box9447_10_gram16_right : Option (Grid 12) := box9447_10_gram16_rightRows.map Grid.ofRows
private theorem box9447_10_gram16_right_eq : splitChild? row9447Orientation.signs box9447_10_gram6_right 0 0 7 8 (96116716691252) true = box9447_10_gram16_right := by decide +kernel

private def box9447_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_10_gram16_left.bind (run row9447Orientation.signs 1 0xa387))).map Grid.toRows)
private def box9447_10_gram17_run0 : Option (Grid 12) := box9447_10_gram17_run0Rows.map Grid.ofRows
private theorem box9447_10_gram17_run0_eq : (box9447_10_gram16_left.bind (run row9447Orientation.signs 1 0xa387)) = box9447_10_gram17_run0 := by decide +kernel

private theorem box9447_10_gram17_run : box9447_10_gram16_left.bind (run row9447Orientation.signs 1 0xa387) = box9447_10_gram17_run0 :=
  box9447_10_gram17_run0_eq

private def box9447_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_10_gram17_run0 0 0 6 7 (87201810197178) false).map Grid.toRows)
private def box9447_10_gram17_left : Option (Grid 12) := box9447_10_gram17_leftRows.map Grid.ofRows
private theorem box9447_10_gram17_left_eq : splitChild? row9447Orientation.signs box9447_10_gram17_run0 0 0 6 7 (87201810197178) false = box9447_10_gram17_left := by decide +kernel

private def box9447_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_10_gram17_run0 0 0 6 7 (87201810197178) true).map Grid.toRows)
private def box9447_10_gram17_right : Option (Grid 12) := box9447_10_gram17_rightRows.map Grid.ofRows
private theorem box9447_10_gram17_right_eq : splitChild? row9447Orientation.signs box9447_10_gram17_run0 0 0 6 7 (87201810197178) true = box9447_10_gram17_right := by decide +kernel

private def box9447_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_10_gram17_left.bind (run row9447Orientation.signs 5 0x648774b6b4867486b876))).map Grid.toRows)
private def box9447_10_gram18_run0 : Option (Grid 12) := box9447_10_gram18_run0Rows.map Grid.ofRows
private theorem box9447_10_gram18_run0_eq : (box9447_10_gram17_left.bind (run row9447Orientation.signs 5 0x648774b6b4867486b876)) = box9447_10_gram18_run0 := by decide +kernel

private theorem box9447_10_gram18_run : box9447_10_gram17_left.bind (run row9447Orientation.signs 5 0x648774b6b4867486b876) = box9447_10_gram18_run0 :=
  box9447_10_gram18_run0_eq

def box9447_10_gram18 : Tree 12 := .close 5 0x648774b6b4867486b876
private theorem box9447_10_gram18_checked : box9447_10_gram18.checkToFrom row9447Orientation.signs (fun _ => false) box9447_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box9447_10_gram18_run (by decide +kernel)

private def box9447_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_10_gram17_right.bind (run row9447Orientation.signs 13 0x4310438774b6b4837483403143a774b6b432b387b376b2767263))).map Grid.toRows)
private def box9447_10_gram19_run0 : Option (Grid 12) := box9447_10_gram19_run0Rows.map Grid.ofRows
private theorem box9447_10_gram19_run0_eq : (box9447_10_gram17_right.bind (run row9447Orientation.signs 13 0x4310438774b6b4837483403143a774b6b432b387b376b2767263)) = box9447_10_gram19_run0 := by decide +kernel

private theorem box9447_10_gram19_run : box9447_10_gram17_right.bind (run row9447Orientation.signs 13 0x4310438774b6b4837483403143a774b6b432b387b376b2767263) = box9447_10_gram19_run0 :=
  box9447_10_gram19_run0_eq

def box9447_10_gram19 : Tree 12 := .close 13 0x4310438774b6b4837483403143a774b6b432b387b376b2767263
private theorem box9447_10_gram19_checked : box9447_10_gram19.checkToFrom row9447Orientation.signs (fun _ => false) box9447_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box9447_10_gram19_run (by decide +kernel)

def box9447_10_gram17 : Tree 12 := .split 1 0xa387 6 7 (87201810197178) box9447_10_gram18 box9447_10_gram19
private theorem box9447_10_gram17_checked : box9447_10_gram17.checkToFrom row9447Orientation.signs (fun _ => false) box9447_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box9447_10_gram17_run box9447_10_gram17_left_eq box9447_10_gram17_right_eq box9447_10_gram18_checked box9447_10_gram19_checked

private def box9447_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_10_gram16_right.bind (run row9447Orientation.signs 1 0xa387))).map Grid.toRows)
private def box9447_10_gram20_run0 : Option (Grid 12) := box9447_10_gram20_run0Rows.map Grid.ofRows
private theorem box9447_10_gram20_run0_eq : (box9447_10_gram16_right.bind (run row9447Orientation.signs 1 0xa387)) = box9447_10_gram20_run0 := by decide +kernel

private theorem box9447_10_gram20_run : box9447_10_gram16_right.bind (run row9447Orientation.signs 1 0xa387) = box9447_10_gram20_run0 :=
  box9447_10_gram20_run0_eq

private def box9447_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_10_gram20_run0 0 0 6 7 (87201810197178) false).map Grid.toRows)
private def box9447_10_gram20_left : Option (Grid 12) := box9447_10_gram20_leftRows.map Grid.ofRows
private theorem box9447_10_gram20_left_eq : splitChild? row9447Orientation.signs box9447_10_gram20_run0 0 0 6 7 (87201810197178) false = box9447_10_gram20_left := by decide +kernel

private def box9447_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_10_gram20_run0 0 0 6 7 (87201810197178) true).map Grid.toRows)
private def box9447_10_gram20_right : Option (Grid 12) := box9447_10_gram20_rightRows.map Grid.ofRows
private theorem box9447_10_gram20_right_eq : splitChild? row9447Orientation.signs box9447_10_gram20_run0 0 0 6 7 (87201810197178) true = box9447_10_gram20_right := by decide +kernel

private def box9447_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_10_gram20_left.bind (run row9447Orientation.signs 16 0x438663747483431074b643767483b4324031324043a774b6b432b376b2767263))).map Grid.toRows)
private def box9447_10_gram21_run0 : Option (Grid 12) := box9447_10_gram21_run0Rows.map Grid.ofRows
private theorem box9447_10_gram21_run0_eq : (box9447_10_gram20_left.bind (run row9447Orientation.signs 16 0x438663747483431074b643767483b4324031324043a774b6b432b376b2767263)) = box9447_10_gram21_run0 := by decide +kernel

private theorem box9447_10_gram21_run : box9447_10_gram20_left.bind (run row9447Orientation.signs 16 0x438663747483431074b643767483b4324031324043a774b6b432b376b2767263) = box9447_10_gram21_run0 :=
  box9447_10_gram21_run0_eq

def box9447_10_gram21 : Tree 12 := .close 16 0x438663747483431074b643767483b4324031324043a774b6b432b376b2767263
private theorem box9447_10_gram21_checked : box9447_10_gram21.checkToFrom row9447Orientation.signs (fun _ => false) box9447_10_gram20_left = true :=
  Tree.checkToFrom_close_eq box9447_10_gram21_run (by decide +kernel)

private def box9447_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_10_gram20_right.bind (run row9447Orientation.signs 11 0x3041438774b6b483748343a774b6b432b376b2767263))).map Grid.toRows)
private def box9447_10_gram22_run0 : Option (Grid 12) := box9447_10_gram22_run0Rows.map Grid.ofRows
private theorem box9447_10_gram22_run0_eq : (box9447_10_gram20_right.bind (run row9447Orientation.signs 11 0x3041438774b6b483748343a774b6b432b376b2767263)) = box9447_10_gram22_run0 := by decide +kernel

private theorem box9447_10_gram22_run : box9447_10_gram20_right.bind (run row9447Orientation.signs 11 0x3041438774b6b483748343a774b6b432b376b2767263) = box9447_10_gram22_run0 :=
  box9447_10_gram22_run0_eq

def box9447_10_gram22 : Tree 12 := .close 11 0x3041438774b6b483748343a774b6b432b376b2767263
private theorem box9447_10_gram22_checked : box9447_10_gram22.checkToFrom row9447Orientation.signs (fun _ => false) box9447_10_gram20_right = true :=
  Tree.checkToFrom_close_eq box9447_10_gram22_run (by decide +kernel)

def box9447_10_gram20 : Tree 12 := .split 1 0xa387 6 7 (87201810197178) box9447_10_gram21 box9447_10_gram22
private theorem box9447_10_gram20_checked : box9447_10_gram20.checkToFrom row9447Orientation.signs (fun _ => false) box9447_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box9447_10_gram20_run box9447_10_gram20_left_eq box9447_10_gram20_right_eq box9447_10_gram21_checked box9447_10_gram22_checked

def box9447_10_gram16 : Tree 12 := .split 0 0x0 7 8 (96116716691252) box9447_10_gram17 box9447_10_gram20
private theorem box9447_10_gram16_checked : box9447_10_gram16.checkToFrom row9447Orientation.signs (fun _ => false) box9447_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box9447_10_gram16_run box9447_10_gram16_left_eq box9447_10_gram16_right_eq box9447_10_gram17_checked box9447_10_gram20_checked

def box9447_10_gram6 : Tree 12 := .split 1 0x7483 6 7 (67727327551022) box9447_10_gram7 box9447_10_gram16
private theorem box9447_10_gram6_checked : box9447_10_gram6.checkToFrom row9447Orientation.signs (fun _ => false) box9447_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box9447_10_gram6_run box9447_10_gram6_left_eq box9447_10_gram6_right_eq box9447_10_gram7_checked box9447_10_gram16_checked

def box9447_10_gram2 : Tree 12 := .split 0 0x0 7 8 (74983650737726) box9447_10_gram3 box9447_10_gram6
private theorem box9447_10_gram2_checked : box9447_10_gram2.checkToFrom row9447Orientation.signs (fun _ => false) box9447_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box9447_10_gram2_run box9447_10_gram2_left_eq box9447_10_gram2_right_eq box9447_10_gram3_checked box9447_10_gram6_checked

private def box9447_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_10_gram1_right.bind (run row9447Orientation.signs 32 0x63b7b364b43243212130321043a6b286b376b276a67342632163a64376a1a361a6418231723143212130321043a6a1648164a1834263a1632163a643613243212130321043a6a3768164a18342632163a6436132213043103210a3642163403121304310321043a62163a6438143403121303210a38743a6a673216363b77263))).map Grid.toRows)
private def box9447_10_gram23_run0 : Option (Grid 12) := box9447_10_gram23_run0Rows.map Grid.ofRows
private theorem box9447_10_gram23_run0_eq : (box9447_10_gram1_right.bind (run row9447Orientation.signs 32 0x63b7b364b43243212130321043a6b286b376b276a67342632163a64376a1a361a6418231723143212130321043a6a1648164a1834263a1632163a643613243212130321043a6a3768164a18342632163a6436132213043103210a3642163403121304310321043a62163a6438143403121303210a38743a6a673216363b77263)) = box9447_10_gram23_run0 := by decide +kernel

private def box9447_10_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_10_gram23_run0.bind (run row9447Orientation.signs 32 0x63b7b364b43243212130321043a6b286b376b276a67342632163a64376a1a361a6418231723143212130321043a6a1648164a1834263a1632163a64361324321))).map Grid.toRows)
private def box9447_10_gram23_run32 : Option (Grid 12) := box9447_10_gram23_run32Rows.map Grid.ofRows
private theorem box9447_10_gram23_run32_eq : (box9447_10_gram23_run0.bind (run row9447Orientation.signs 32 0x63b7b364b43243212130321043a6b286b376b276a67342632163a64376a1a361a6418231723143212130321043a6a1648164a1834263a1632163a64361324321)) = box9447_10_gram23_run32 := by decide +kernel

private theorem box9447_10_gram23_run : box9447_10_gram1_right.bind (run row9447Orientation.signs 64 0x63b7b364b43243212130321043a6b286b376b276a67342632163a64376a1a361a6418231723143212130321043a6a1648164a1834263a1632163a643613243212130321043a6a3768164a18342632163a6436132213043103210a3642163403121304310321043a62163a6438143403121303210a38743a6a673216363b77263) = box9447_10_gram23_run32 :=
  run_from_eq row9447Orientation.signs 32 32 0x63b7b364b43243212130321043a6b286b376b276a67342632163a64376a1a361a6418231723143212130321043a6a1648164a1834263a1632163a643613243212130321043a6a3768164a18342632163a6436132213043103210a3642163403121304310321043a62163a6438143403121303210a38743a6a673216363b77263 box9447_10_gram23_run0_eq (box9447_10_gram23_run32_eq)

def box9447_10_gram23 : Tree 12 := .close 64 0x63b7b364b43243212130321043a6b286b376b276a67342632163a64376a1a361a6418231723143212130321043a6a1648164a1834263a1632163a643613243212130321043a6a3768164a18342632163a6436132213043103210a3642163403121304310321043a62163a6438143403121303210a38743a6a673216363b77263
private theorem box9447_10_gram23_checked : box9447_10_gram23.checkToFrom row9447Orientation.signs (fun _ => false) box9447_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box9447_10_gram23_run (by decide +kernel)

def box9447_10_gram1 : Tree 12 := .split 9 0x324021404310403143104031431040314310 6 7 (106676292843335) box9447_10_gram2 box9447_10_gram23
theorem box9447_10_gram1_checked : box9447_10_gram1.checkToFrom row9447Orientation.signs (fun _ => false) box9447_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box9447_10_gram1_run box9447_10_gram1_left_eq box9447_10_gram1_right_eq box9447_10_gram2_checked box9447_10_gram23_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
