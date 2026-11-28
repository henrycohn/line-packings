module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9447Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9447Box09.Bounds

/-! # Gram checks for row 9447 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box9447_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_9_gram0_left.bind (run row9447Orientation.signs 5 0x32404310403121404310))).map Grid.toRows)
private def box9447_9_gram1_run0 : Option (Grid 12) := box9447_9_gram1_run0Rows.map Grid.ofRows
private theorem box9447_9_gram1_run0_eq : (box9447_9_gram0_left.bind (run row9447Orientation.signs 5 0x32404310403121404310)) = box9447_9_gram1_run0 := by decide +kernel

private theorem box9447_9_gram1_run : box9447_9_gram0_left.bind (run row9447Orientation.signs 5 0x32404310403121404310) = box9447_9_gram1_run0 :=
  box9447_9_gram1_run0_eq

private def box9447_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_9_gram1_run0 0 0 6 7 (106522001055765) false).map Grid.toRows)
private def box9447_9_gram1_left : Option (Grid 12) := box9447_9_gram1_leftRows.map Grid.ofRows
private theorem box9447_9_gram1_left_eq : splitChild? row9447Orientation.signs box9447_9_gram1_run0 0 0 6 7 (106522001055765) false = box9447_9_gram1_left := by decide +kernel

private def box9447_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_9_gram1_run0 0 0 6 7 (106522001055765) true).map Grid.toRows)
private def box9447_9_gram1_right : Option (Grid 12) := box9447_9_gram1_rightRows.map Grid.ofRows
private theorem box9447_9_gram1_right_eq : splitChild? row9447Orientation.signs box9447_9_gram1_run0 0 0 6 7 (106522001055765) true = box9447_9_gram1_right := by decide +kernel

private theorem box9447_9_gram2_run : box9447_9_gram1_left.bind (run row9447Orientation.signs 0 0x0) = box9447_9_gram1_left :=
  run_from_zero row9447Orientation.signs 0 box9447_9_gram1_left

private def box9447_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_9_gram1_left 0 0 7 8 (74447340409643) false).map Grid.toRows)
private def box9447_9_gram2_left : Option (Grid 12) := box9447_9_gram2_leftRows.map Grid.ofRows
private theorem box9447_9_gram2_left_eq : splitChild? row9447Orientation.signs box9447_9_gram1_left 0 0 7 8 (74447340409643) false = box9447_9_gram2_left := by decide +kernel

private def box9447_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_9_gram1_left 0 0 7 8 (74447340409643) true).map Grid.toRows)
private def box9447_9_gram2_right : Option (Grid 12) := box9447_9_gram2_rightRows.map Grid.ofRows
private theorem box9447_9_gram2_right_eq : splitChild? row9447Orientation.signs box9447_9_gram1_left 0 0 7 8 (74447340409643) true = box9447_9_gram2_right := by decide +kernel

private def box9447_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_9_gram2_left.bind (run row9447Orientation.signs 32 0xa387b086608487a3216340a1a4802130632032106084a183216340a1a480213063203210a387608487a3a183a073216340a1a480213063203210a387608487a3a183216340a1a480213063203210a387608487a3a183a073216340a1a48040a1a480324021304310a38787a3a183a07340a1a48032404310a38787a3a183a07340a1a480a38787a3a183a0737230a38770838173))).map Grid.toRows)
private def box9447_9_gram3_run0 : Option (Grid 12) := box9447_9_gram3_run0Rows.map Grid.ofRows
private theorem box9447_9_gram3_run0_eq : (box9447_9_gram2_left.bind (run row9447Orientation.signs 32 0xa387b086608487a3216340a1a4802130632032106084a183216340a1a480213063203210a387608487a3a183a073216340a1a480213063203210a387608487a3a183216340a1a480213063203210a387608487a3a183a073216340a1a48040a1a480324021304310a38787a3a183a07340a1a48032404310a38787a3a183a07340a1a480a38787a3a183a0737230a38770838173)) = box9447_9_gram3_run0 := by decide +kernel

private def box9447_9_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_9_gram3_run0.bind (run row9447Orientation.signs 32 0xa387b086608487a3216340a1a4802130632032106084a183216340a1a480213063203210a387608487a3a183a073216340a1a480213063203210a387608487a3a183216340a1a480213063203210a387608487a3))).map Grid.toRows)
private def box9447_9_gram3_run32 : Option (Grid 12) := box9447_9_gram3_run32Rows.map Grid.ofRows
private theorem box9447_9_gram3_run32_eq : (box9447_9_gram3_run0.bind (run row9447Orientation.signs 32 0xa387b086608487a3216340a1a4802130632032106084a183216340a1a480213063203210a387608487a3a183a073216340a1a480213063203210a387608487a3a183216340a1a480213063203210a387608487a3)) = box9447_9_gram3_run32 := by decide +kernel

private def box9447_9_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_9_gram3_run32.bind (run row9447Orientation.signs 10 0xa387b086608487a3216340a1a480213063203210))).map Grid.toRows)
private def box9447_9_gram3_run64 : Option (Grid 12) := box9447_9_gram3_run64Rows.map Grid.ofRows
private theorem box9447_9_gram3_run64_eq : (box9447_9_gram3_run32.bind (run row9447Orientation.signs 10 0xa387b086608487a3216340a1a480213063203210)) = box9447_9_gram3_run64 := by decide +kernel

private theorem box9447_9_gram3_run : box9447_9_gram2_left.bind (run row9447Orientation.signs 74 0xa387b086608487a3216340a1a4802130632032106084a183216340a1a480213063203210a387608487a3a183a073216340a1a480213063203210a387608487a3a183216340a1a480213063203210a387608487a3a183a073216340a1a48040a1a480324021304310a38787a3a183a07340a1a48032404310a38787a3a183a07340a1a480a38787a3a183a0737230a38770838173) = box9447_9_gram3_run64 :=
  run_from_eq row9447Orientation.signs 32 42 0xa387b086608487a3216340a1a4802130632032106084a183216340a1a480213063203210a387608487a3a183a073216340a1a480213063203210a387608487a3a183216340a1a480213063203210a387608487a3a183a073216340a1a48040a1a480324021304310a38787a3a183a07340a1a48032404310a38787a3a183a07340a1a480a38787a3a183a0737230a38770838173 box9447_9_gram3_run0_eq (run_from_eq row9447Orientation.signs 32 10 0xa387b086608487a3216340a1a4802130632032106084a183216340a1a480213063203210a387608487a3a183a073216340a1a480213063203210a387608487a3a183216340a1a480213063203210a387608487a3 box9447_9_gram3_run32_eq (box9447_9_gram3_run64_eq))

private def box9447_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_9_gram3_run64 0 0 6 7 (67102146579046) false).map Grid.toRows)
private def box9447_9_gram3_left : Option (Grid 12) := box9447_9_gram3_leftRows.map Grid.ofRows
private theorem box9447_9_gram3_left_eq : splitChild? row9447Orientation.signs box9447_9_gram3_run64 0 0 6 7 (67102146579046) false = box9447_9_gram3_left := by decide +kernel

private def box9447_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_9_gram3_run64 0 0 6 7 (67102146579046) true).map Grid.toRows)
private def box9447_9_gram3_right : Option (Grid 12) := box9447_9_gram3_rightRows.map Grid.ofRows
private theorem box9447_9_gram3_right_eq : splitChild? row9447Orientation.signs box9447_9_gram3_run64 0 0 6 7 (67102146579046) true = box9447_9_gram3_right := by decide +kernel

private def box9447_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_9_gram3_left.bind (run row9447Orientation.signs 22 0xa3b7b38787a3b873b362321063a8a687a387b2877286b376b2768276217687a37263a6718240213063203210))).map Grid.toRows)
private def box9447_9_gram4_run0 : Option (Grid 12) := box9447_9_gram4_run0Rows.map Grid.ofRows
private theorem box9447_9_gram4_run0_eq : (box9447_9_gram3_left.bind (run row9447Orientation.signs 22 0xa3b7b38787a3b873b362321063a8a687a387b2877286b376b2768276217687a37263a6718240213063203210)) = box9447_9_gram4_run0 := by decide +kernel

private theorem box9447_9_gram4_run : box9447_9_gram3_left.bind (run row9447Orientation.signs 22 0xa3b7b38787a3b873b362321063a8a687a387b2877286b376b2768276217687a37263a6718240213063203210) = box9447_9_gram4_run0 :=
  box9447_9_gram4_run0_eq

def box9447_9_gram4 : Tree 12 := .close 22 0xa3b7b38787a3b873b362321063a8a687a387b2877286b376b2768276217687a37263a6718240213063203210
private theorem box9447_9_gram4_checked : box9447_9_gram4.checkToFrom row9447Orientation.signs (fun _ => false) box9447_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box9447_9_gram4_run (by decide +kernel)

private def box9447_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_9_gram3_right.bind (run row9447Orientation.signs 12 0xb486b876b4767684b463b432b38774b67486b3767483b480))).map Grid.toRows)
private def box9447_9_gram5_run0 : Option (Grid 12) := box9447_9_gram5_run0Rows.map Grid.ofRows
private theorem box9447_9_gram5_run0_eq : (box9447_9_gram3_right.bind (run row9447Orientation.signs 12 0xb486b876b4767684b463b432b38774b67486b3767483b480)) = box9447_9_gram5_run0 := by decide +kernel

private theorem box9447_9_gram5_run : box9447_9_gram3_right.bind (run row9447Orientation.signs 12 0xb486b876b4767684b463b432b38774b67486b3767483b480) = box9447_9_gram5_run0 :=
  box9447_9_gram5_run0_eq

def box9447_9_gram5 : Tree 12 := .close 12 0xb486b876b4767684b463b432b38774b67486b3767483b480
private theorem box9447_9_gram5_checked : box9447_9_gram5.checkToFrom row9447Orientation.signs (fun _ => false) box9447_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box9447_9_gram5_run (by decide +kernel)

def box9447_9_gram3 : Tree 12 := .split 74 0xa387b086608487a3216340a1a4802130632032106084a183216340a1a480213063203210a387608487a3a183a073216340a1a480213063203210a387608487a3a183216340a1a480213063203210a387608487a3a183a073216340a1a48040a1a480324021304310a38787a3a183a07340a1a48032404310a38787a3a183a07340a1a480a38787a3a183a0737230a38770838173 6 7 (67102146579046) box9447_9_gram4 box9447_9_gram5
private theorem box9447_9_gram3_checked : box9447_9_gram3.checkToFrom row9447Orientation.signs (fun _ => false) box9447_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box9447_9_gram3_run box9447_9_gram3_left_eq box9447_9_gram3_right_eq box9447_9_gram4_checked box9447_9_gram5_checked

private def box9447_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_9_gram2_right.bind (run row9447Orientation.signs 1 0x7483))).map Grid.toRows)
private def box9447_9_gram6_run0 : Option (Grid 12) := box9447_9_gram6_run0Rows.map Grid.ofRows
private theorem box9447_9_gram6_run0_eq : (box9447_9_gram2_right.bind (run row9447Orientation.signs 1 0x7483)) = box9447_9_gram6_run0 := by decide +kernel

private theorem box9447_9_gram6_run : box9447_9_gram2_right.bind (run row9447Orientation.signs 1 0x7483) = box9447_9_gram6_run0 :=
  box9447_9_gram6_run0_eq

private def box9447_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_9_gram6_run0 0 0 6 7 (67102146579046) false).map Grid.toRows)
private def box9447_9_gram6_left : Option (Grid 12) := box9447_9_gram6_leftRows.map Grid.ofRows
private theorem box9447_9_gram6_left_eq : splitChild? row9447Orientation.signs box9447_9_gram6_run0 0 0 6 7 (67102146579046) false = box9447_9_gram6_left := by decide +kernel

private def box9447_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_9_gram6_run0 0 0 6 7 (67102146579046) true).map Grid.toRows)
private def box9447_9_gram6_right : Option (Grid 12) := box9447_9_gram6_rightRows.map Grid.ofRows
private theorem box9447_9_gram6_right_eq : splitChild? row9447Orientation.signs box9447_9_gram6_run0 0 0 6 7 (67102146579046) true = box9447_9_gram6_right := by decide +kernel

private def box9447_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_9_gram6_left.bind (run row9447Orientation.signs 1 0x7486))).map Grid.toRows)
private def box9447_9_gram7_run0 : Option (Grid 12) := box9447_9_gram7_run0Rows.map Grid.ofRows
private theorem box9447_9_gram7_run0_eq : (box9447_9_gram6_left.bind (run row9447Orientation.signs 1 0x7486)) = box9447_9_gram7_run0 := by decide +kernel

private theorem box9447_9_gram7_run : box9447_9_gram6_left.bind (run row9447Orientation.signs 1 0x7486) = box9447_9_gram7_run0 :=
  box9447_9_gram7_run0_eq

private def box9447_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_9_gram7_run0 0 0 7 8 (95829129543431) false).map Grid.toRows)
private def box9447_9_gram7_left : Option (Grid 12) := box9447_9_gram7_leftRows.map Grid.ofRows
private theorem box9447_9_gram7_left_eq : splitChild? row9447Orientation.signs box9447_9_gram7_run0 0 0 7 8 (95829129543431) false = box9447_9_gram7_left := by decide +kernel

private def box9447_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_9_gram7_run0 0 0 7 8 (95829129543431) true).map Grid.toRows)
private def box9447_9_gram7_right : Option (Grid 12) := box9447_9_gram7_rightRows.map Grid.ofRows
private theorem box9447_9_gram7_right_eq : splitChild? row9447Orientation.signs box9447_9_gram7_run0 0 0 7 8 (95829129543431) true = box9447_9_gram7_right := by decide +kernel

private theorem box9447_9_gram8_run : box9447_9_gram7_left.bind (run row9447Orientation.signs 0 0x0) = box9447_9_gram7_left :=
  run_from_zero row9447Orientation.signs 0 box9447_9_gram7_left

private def box9447_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_9_gram7_left 0 0 6 7 (47392219340687) false).map Grid.toRows)
private def box9447_9_gram8_left : Option (Grid 12) := box9447_9_gram8_leftRows.map Grid.ofRows
private theorem box9447_9_gram8_left_eq : splitChild? row9447Orientation.signs box9447_9_gram7_left 0 0 6 7 (47392219340687) false = box9447_9_gram8_left := by decide +kernel

private def box9447_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_9_gram7_left 0 0 6 7 (47392219340687) true).map Grid.toRows)
private def box9447_9_gram8_right : Option (Grid 12) := box9447_9_gram8_rightRows.map Grid.ofRows
private theorem box9447_9_gram8_right_eq : splitChild? row9447Orientation.signs box9447_9_gram7_left 0 0 6 7 (47392219340687) true = box9447_9_gram8_right := by decide +kernel

private def box9447_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_9_gram8_left.bind (run row9447Orientation.signs 8 0x876474b997b89764b476978474b67486))).map Grid.toRows)
private def box9447_9_gram9_run0 : Option (Grid 12) := box9447_9_gram9_run0Rows.map Grid.ofRows
private theorem box9447_9_gram9_run0_eq : (box9447_9_gram8_left.bind (run row9447Orientation.signs 8 0x876474b997b89764b476978474b67486)) = box9447_9_gram9_run0 := by decide +kernel

private theorem box9447_9_gram9_run : box9447_9_gram8_left.bind (run row9447Orientation.signs 8 0x876474b997b89764b476978474b67486) = box9447_9_gram9_run0 :=
  box9447_9_gram9_run0_eq

def box9447_9_gram9 : Tree 12 := .close 8 0x876474b997b89764b476978474b67486
private theorem box9447_9_gram9_checked : box9447_9_gram9.checkToFrom row9447Orientation.signs (fun _ => false) box9447_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box9447_9_gram9_run (by decide +kernel)

private def box9447_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_9_gram8_right.bind (run row9447Orientation.signs 5 0x74b6b4867486b876b476))).map Grid.toRows)
private def box9447_9_gram10_run0 : Option (Grid 12) := box9447_9_gram10_run0Rows.map Grid.ofRows
private theorem box9447_9_gram10_run0_eq : (box9447_9_gram8_right.bind (run row9447Orientation.signs 5 0x74b6b4867486b876b476)) = box9447_9_gram10_run0 := by decide +kernel

private theorem box9447_9_gram10_run : box9447_9_gram8_right.bind (run row9447Orientation.signs 5 0x74b6b4867486b876b476) = box9447_9_gram10_run0 :=
  box9447_9_gram10_run0_eq

def box9447_9_gram10 : Tree 12 := .close 5 0x74b6b4867486b876b476
private theorem box9447_9_gram10_checked : box9447_9_gram10.checkToFrom row9447Orientation.signs (fun _ => false) box9447_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box9447_9_gram10_run (by decide +kernel)

def box9447_9_gram8 : Tree 12 := .split 0 0x0 6 7 (47392219340687) box9447_9_gram9 box9447_9_gram10
private theorem box9447_9_gram8_checked : box9447_9_gram8.checkToFrom row9447Orientation.signs (fun _ => false) box9447_9_gram7_left = true :=
  Tree.checkToFrom_split_eq box9447_9_gram8_run box9447_9_gram8_left_eq box9447_9_gram8_right_eq box9447_9_gram9_checked box9447_9_gram10_checked

private def box9447_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_9_gram7_right.bind (run row9447Orientation.signs 1 0xa387))).map Grid.toRows)
private def box9447_9_gram11_run0 : Option (Grid 12) := box9447_9_gram11_run0Rows.map Grid.ofRows
private theorem box9447_9_gram11_run0_eq : (box9447_9_gram7_right.bind (run row9447Orientation.signs 1 0xa387)) = box9447_9_gram11_run0 := by decide +kernel

private theorem box9447_9_gram11_run : box9447_9_gram7_right.bind (run row9447Orientation.signs 1 0xa387) = box9447_9_gram11_run0 :=
  box9447_9_gram11_run0_eq

private def box9447_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_9_gram11_run0 0 0 6 7 (47392219340687) false).map Grid.toRows)
private def box9447_9_gram11_left : Option (Grid 12) := box9447_9_gram11_leftRows.map Grid.ofRows
private theorem box9447_9_gram11_left_eq : splitChild? row9447Orientation.signs box9447_9_gram11_run0 0 0 6 7 (47392219340687) false = box9447_9_gram11_left := by decide +kernel

private def box9447_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_9_gram11_run0 0 0 6 7 (47392219340687) true).map Grid.toRows)
private def box9447_9_gram11_right : Option (Grid 12) := box9447_9_gram11_rightRows.map Grid.ofRows
private theorem box9447_9_gram11_right_eq : splitChild? row9447Orientation.signs box9447_9_gram11_run0 0 0 6 7 (47392219340687) true = box9447_9_gram11_right := by decide +kernel

private def box9447_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_9_gram11_left.bind (run row9447Orientation.signs 32 0x63a893b7b37692a5a295b364a27392634263716321639643a04390439342a042904296326132a671726140314321a9402130321063a893b7b376437692a5b364426371632163a0439043a04290426132a671436140314321a9402130321074b997b863a893b7b37692a5b364a183a273b4637263426371632163a043904397429342a04290426132a6714361726190414031432121303210a9b863a893b791b7b37692a5b3648164a183a2734263716321636132ba71a6714361432121303210a9b863a88164a183426371632163b1326132ba71a67143212130321063a8b1648164a183a073b463426371632163b1326132a671436143212130321063a8b186b376b2769764b3648164a1834263716321636132a6714361726143212130321063a88164a183426371632163b4326132a67143212130321063a8427681647163216397b26132a671436172612130321063a8b286b376b2768276716321636132a67172612130321063a86184a183a6737263716321632130321063a8a68774b67486b17681762176a67372637163))).map Grid.toRows)
private def box9447_9_gram12_run0 : Option (Grid 12) := box9447_9_gram12_run0Rows.map Grid.ofRows
private theorem box9447_9_gram12_run0_eq : (box9447_9_gram11_left.bind (run row9447Orientation.signs 32 0x63a893b7b37692a5a295b364a27392634263716321639643a04390439342a042904296326132a671726140314321a9402130321063a893b7b376437692a5b364426371632163a0439043a04290426132a671436140314321a9402130321074b997b863a893b7b37692a5b364a183a273b4637263426371632163a043904397429342a04290426132a6714361726190414031432121303210a9b863a893b791b7b37692a5b3648164a183a2734263716321636132ba71a6714361432121303210a9b863a88164a183426371632163b1326132ba71a67143212130321063a8b1648164a183a073b463426371632163b1326132a671436143212130321063a8b186b376b2769764b3648164a1834263716321636132a6714361726143212130321063a88164a183426371632163b4326132a67143212130321063a8427681647163216397b26132a671436172612130321063a8b286b376b2768276716321636132a67172612130321063a86184a183a6737263716321632130321063a8a68774b67486b17681762176a67372637163)) = box9447_9_gram12_run0 := by decide +kernel

private def box9447_9_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_9_gram12_run0.bind (run row9447Orientation.signs 32 0x63a893b7b37692a5a295b364a27392634263716321639643a04390439342a042904296326132a671726140314321a9402130321063a893b7b376437692a5b364426371632163a0439043a04290426132a671436140314321a9402130321074b997b863a893b7b37692a5b364a183a273b4637263426371632163a043904397429342a04290426132a6714361726190414031432121303210a9b863a893b791b7b37692a5b3648164a183a2734263716321636132ba71a6714361432121303210a9b863a88164a183426371632163b1326132ba71a67143212130321063a8b1648164a183a073b463426371632163b1326132a671436143212130321063a8b186b376b2769764b3648164a1834263716321636132a6714361726143212130321063a88164a183426371632163b4326132a67143212130321063a8427681647163216397b26132a671436172612130))).map Grid.toRows)
private def box9447_9_gram12_run32 : Option (Grid 12) := box9447_9_gram12_run32Rows.map Grid.ofRows
private theorem box9447_9_gram12_run32_eq : (box9447_9_gram12_run0.bind (run row9447Orientation.signs 32 0x63a893b7b37692a5a295b364a27392634263716321639643a04390439342a042904296326132a671726140314321a9402130321063a893b7b376437692a5b364426371632163a0439043a04290426132a671436140314321a9402130321074b997b863a893b7b37692a5b364a183a273b4637263426371632163a043904397429342a04290426132a6714361726190414031432121303210a9b863a893b791b7b37692a5b3648164a183a2734263716321636132ba71a6714361432121303210a9b863a88164a183426371632163b1326132ba71a67143212130321063a8b1648164a183a073b463426371632163b1326132a671436143212130321063a8b186b376b2769764b3648164a1834263716321636132a6714361726143212130321063a88164a183426371632163b4326132a67143212130321063a8427681647163216397b26132a671436172612130)) = box9447_9_gram12_run32 := by decide +kernel

private def box9447_9_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_9_gram12_run32.bind (run row9447Orientation.signs 32 0x63a893b7b37692a5a295b364a27392634263716321639643a04390439342a042904296326132a671726140314321a9402130321063a893b7b376437692a5b364426371632163a0439043a04290426132a671436140314321a9402130321074b997b863a893b7b37692a5b364a183a273b4637263426371632163a043904397429342a04290426132a6714361726190414031432121303210a9b863a893b791b7b37692a5b3648164a183a2734263716321636132ba71a6714361432121303210a9b863a88164a183426371632163b1326132ba71a67143212130321063a8b1648164a183a073b463426371632163b1326132a671436143212130321063a8b186b376b2769764b3648164a1834263))).map Grid.toRows)
private def box9447_9_gram12_run64 : Option (Grid 12) := box9447_9_gram12_run64Rows.map Grid.ofRows
private theorem box9447_9_gram12_run64_eq : (box9447_9_gram12_run32.bind (run row9447Orientation.signs 32 0x63a893b7b37692a5a295b364a27392634263716321639643a04390439342a042904296326132a671726140314321a9402130321063a893b7b376437692a5b364426371632163a0439043a04290426132a671436140314321a9402130321074b997b863a893b7b37692a5b364a183a273b4637263426371632163a043904397429342a04290426132a6714361726190414031432121303210a9b863a893b791b7b37692a5b3648164a183a2734263716321636132ba71a6714361432121303210a9b863a88164a183426371632163b1326132ba71a67143212130321063a8b1648164a183a073b463426371632163b1326132a671436143212130321063a8b186b376b2769764b3648164a1834263)) = box9447_9_gram12_run64 := by decide +kernel

private def box9447_9_gram12_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_9_gram12_run64.bind (run row9447Orientation.signs 32 0x63a893b7b37692a5a295b364a27392634263716321639643a04390439342a042904296326132a671726140314321a9402130321063a893b7b376437692a5b364426371632163a0439043a04290426132a671436140314321a9402130321074b997b863a893b7b37692a5b364a183a273b4637263426371632163a043904397429342a04290426132a6714361726190414031432121303210a9b863a893b791b7b37692a5b3648164a183a2734263716321636132ba71a6714361432121303210a9b863a88164a183426371632163))).map Grid.toRows)
private def box9447_9_gram12_run96 : Option (Grid 12) := box9447_9_gram12_run96Rows.map Grid.ofRows
private theorem box9447_9_gram12_run96_eq : (box9447_9_gram12_run64.bind (run row9447Orientation.signs 32 0x63a893b7b37692a5a295b364a27392634263716321639643a04390439342a042904296326132a671726140314321a9402130321063a893b7b376437692a5b364426371632163a0439043a04290426132a671436140314321a9402130321074b997b863a893b7b37692a5b364a183a273b4637263426371632163a043904397429342a04290426132a6714361726190414031432121303210a9b863a893b791b7b37692a5b3648164a183a2734263716321636132ba71a6714361432121303210a9b863a88164a183426371632163)) = box9447_9_gram12_run96 := by decide +kernel

private def box9447_9_gram12_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_9_gram12_run96.bind (run row9447Orientation.signs 32 0x63a893b7b37692a5a295b364a27392634263716321639643a04390439342a042904296326132a671726140314321a9402130321063a893b7b376437692a5b364426371632163a0439043a04290426132a671436140314321a9402130321074b997b863a893b7b37692a5b364a183a273b4637263426371632163a043904397429342a04290426132a67143617261))).map Grid.toRows)
private def box9447_9_gram12_run128 : Option (Grid 12) := box9447_9_gram12_run128Rows.map Grid.ofRows
private theorem box9447_9_gram12_run128_eq : (box9447_9_gram12_run96.bind (run row9447Orientation.signs 32 0x63a893b7b37692a5a295b364a27392634263716321639643a04390439342a042904296326132a671726140314321a9402130321063a893b7b376437692a5b364426371632163a0439043a04290426132a671436140314321a9402130321074b997b863a893b7b37692a5b364a183a273b4637263426371632163a043904397429342a04290426132a67143617261)) = box9447_9_gram12_run128 := by decide +kernel

private def box9447_9_gram12_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_9_gram12_run128.bind (run row9447Orientation.signs 32 0x63a893b7b37692a5a295b364a27392634263716321639643a04390439342a042904296326132a671726140314321a9402130321063a893b7b376437692a5b364426371632163a0439043a0429042))).map Grid.toRows)
private def box9447_9_gram12_run160 : Option (Grid 12) := box9447_9_gram12_run160Rows.map Grid.ofRows
private theorem box9447_9_gram12_run160_eq : (box9447_9_gram12_run128.bind (run row9447Orientation.signs 32 0x63a893b7b37692a5a295b364a27392634263716321639643a04390439342a042904296326132a671726140314321a9402130321063a893b7b376437692a5b364426371632163a0439043a0429042)) = box9447_9_gram12_run160 := by decide +kernel

private def box9447_9_gram12_run192Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_9_gram12_run160.bind (run row9447Orientation.signs 7 0x63a893b7b37692a5a295b364a273))).map Grid.toRows)
private def box9447_9_gram12_run192 : Option (Grid 12) := box9447_9_gram12_run192Rows.map Grid.ofRows
private theorem box9447_9_gram12_run192_eq : (box9447_9_gram12_run160.bind (run row9447Orientation.signs 7 0x63a893b7b37692a5a295b364a273)) = box9447_9_gram12_run192 := by decide +kernel

private theorem box9447_9_gram12_run : box9447_9_gram11_left.bind (run row9447Orientation.signs 199 0x63a893b7b37692a5a295b364a27392634263716321639643a04390439342a042904296326132a671726140314321a9402130321063a893b7b376437692a5b364426371632163a0439043a04290426132a671436140314321a9402130321074b997b863a893b7b37692a5b364a183a273b4637263426371632163a043904397429342a04290426132a6714361726190414031432121303210a9b863a893b791b7b37692a5b3648164a183a2734263716321636132ba71a6714361432121303210a9b863a88164a183426371632163b1326132ba71a67143212130321063a8b1648164a183a073b463426371632163b1326132a671436143212130321063a8b186b376b2769764b3648164a1834263716321636132a6714361726143212130321063a88164a183426371632163b4326132a67143212130321063a8427681647163216397b26132a671436172612130321063a8b286b376b2768276716321636132a67172612130321063a86184a183a6737263716321632130321063a8a68774b67486b17681762176a67372637163) = box9447_9_gram12_run192 :=
  run_from_eq row9447Orientation.signs 32 167 0x63a893b7b37692a5a295b364a27392634263716321639643a04390439342a042904296326132a671726140314321a9402130321063a893b7b376437692a5b364426371632163a0439043a04290426132a671436140314321a9402130321074b997b863a893b7b37692a5b364a183a273b4637263426371632163a043904397429342a04290426132a6714361726190414031432121303210a9b863a893b791b7b37692a5b3648164a183a2734263716321636132ba71a6714361432121303210a9b863a88164a183426371632163b1326132ba71a67143212130321063a8b1648164a183a073b463426371632163b1326132a671436143212130321063a8b186b376b2769764b3648164a1834263716321636132a6714361726143212130321063a88164a183426371632163b4326132a67143212130321063a8427681647163216397b26132a671436172612130321063a8b286b376b2768276716321636132a67172612130321063a86184a183a6737263716321632130321063a8a68774b67486b17681762176a67372637163 box9447_9_gram12_run0_eq (run_from_eq row9447Orientation.signs 32 135 0x63a893b7b37692a5a295b364a27392634263716321639643a04390439342a042904296326132a671726140314321a9402130321063a893b7b376437692a5b364426371632163a0439043a04290426132a671436140314321a9402130321074b997b863a893b7b37692a5b364a183a273b4637263426371632163a043904397429342a04290426132a6714361726190414031432121303210a9b863a893b791b7b37692a5b3648164a183a2734263716321636132ba71a6714361432121303210a9b863a88164a183426371632163b1326132ba71a67143212130321063a8b1648164a183a073b463426371632163b1326132a671436143212130321063a8b186b376b2769764b3648164a1834263716321636132a6714361726143212130321063a88164a183426371632163b4326132a67143212130321063a8427681647163216397b26132a671436172612130 box9447_9_gram12_run32_eq (run_from_eq row9447Orientation.signs 32 103 0x63a893b7b37692a5a295b364a27392634263716321639643a04390439342a042904296326132a671726140314321a9402130321063a893b7b376437692a5b364426371632163a0439043a04290426132a671436140314321a9402130321074b997b863a893b7b37692a5b364a183a273b4637263426371632163a043904397429342a04290426132a6714361726190414031432121303210a9b863a893b791b7b37692a5b3648164a183a2734263716321636132ba71a6714361432121303210a9b863a88164a183426371632163b1326132ba71a67143212130321063a8b1648164a183a073b463426371632163b1326132a671436143212130321063a8b186b376b2769764b3648164a1834263 box9447_9_gram12_run64_eq (run_from_eq row9447Orientation.signs 32 71 0x63a893b7b37692a5a295b364a27392634263716321639643a04390439342a042904296326132a671726140314321a9402130321063a893b7b376437692a5b364426371632163a0439043a04290426132a671436140314321a9402130321074b997b863a893b7b37692a5b364a183a273b4637263426371632163a043904397429342a04290426132a6714361726190414031432121303210a9b863a893b791b7b37692a5b3648164a183a2734263716321636132ba71a6714361432121303210a9b863a88164a183426371632163 box9447_9_gram12_run96_eq (run_from_eq row9447Orientation.signs 32 39 0x63a893b7b37692a5a295b364a27392634263716321639643a04390439342a042904296326132a671726140314321a9402130321063a893b7b376437692a5b364426371632163a0439043a04290426132a671436140314321a9402130321074b997b863a893b7b37692a5b364a183a273b4637263426371632163a043904397429342a04290426132a67143617261 box9447_9_gram12_run128_eq (run_from_eq row9447Orientation.signs 32 7 0x63a893b7b37692a5a295b364a27392634263716321639643a04390439342a042904296326132a671726140314321a9402130321063a893b7b376437692a5b364426371632163a0439043a0429042 box9447_9_gram12_run160_eq (box9447_9_gram12_run192_eq))))))

private def box9447_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_9_gram12_run192 0 0 7 8 (106520024110325) false).map Grid.toRows)
private def box9447_9_gram12_left : Option (Grid 12) := box9447_9_gram12_leftRows.map Grid.ofRows
private theorem box9447_9_gram12_left_eq : splitChild? row9447Orientation.signs box9447_9_gram12_run192 0 0 7 8 (106520024110325) false = box9447_9_gram12_left := by decide +kernel

private def box9447_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_9_gram12_run192 0 0 7 8 (106520024110325) true).map Grid.toRows)
private def box9447_9_gram12_right : Option (Grid 12) := box9447_9_gram12_rightRows.map Grid.ofRows
private theorem box9447_9_gram12_right_eq : splitChild? row9447Orientation.signs box9447_9_gram12_run192 0 0 7 8 (106520024110325) true = box9447_9_gram12_right := by decide +kernel

private def box9447_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_9_gram12_left.bind (run row9447Orientation.signs 2 0x64877492))).map Grid.toRows)
private def box9447_9_gram13_run0 : Option (Grid 12) := box9447_9_gram13_run0Rows.map Grid.ofRows
private theorem box9447_9_gram13_run0_eq : (box9447_9_gram12_left.bind (run row9447Orientation.signs 2 0x64877492)) = box9447_9_gram13_run0 := by decide +kernel

private theorem box9447_9_gram13_run : box9447_9_gram12_left.bind (run row9447Orientation.signs 2 0x64877492) = box9447_9_gram13_run0 :=
  box9447_9_gram13_run0_eq

def box9447_9_gram13 : Tree 12 := .close 2 0x64877492
private theorem box9447_9_gram13_checked : box9447_9_gram13.checkToFrom row9447Orientation.signs (fun _ => false) box9447_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box9447_9_gram13_run (by decide +kernel)

private def box9447_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_9_gram12_right.bind (run row9447Orientation.signs 23 0x3120329893a782a7a987a387729692a5a2959864a2739763926396434392a9529342963272614321a94021303210))).map Grid.toRows)
private def box9447_9_gram14_run0 : Option (Grid 12) := box9447_9_gram14_run0Rows.map Grid.ofRows
private theorem box9447_9_gram14_run0_eq : (box9447_9_gram12_right.bind (run row9447Orientation.signs 23 0x3120329893a782a7a987a387729692a5a2959864a2739763926396434392a9529342963272614321a94021303210)) = box9447_9_gram14_run0 := by decide +kernel

private theorem box9447_9_gram14_run : box9447_9_gram12_right.bind (run row9447Orientation.signs 23 0x3120329893a782a7a987a387729692a5a2959864a2739763926396434392a9529342963272614321a94021303210) = box9447_9_gram14_run0 :=
  box9447_9_gram14_run0_eq

def box9447_9_gram14 : Tree 12 := .close 23 0x3120329893a782a7a987a387729692a5a2959864a2739763926396434392a9529342963272614321a94021303210
private theorem box9447_9_gram14_checked : box9447_9_gram14.checkToFrom row9447Orientation.signs (fun _ => false) box9447_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box9447_9_gram14_run (by decide +kernel)

def box9447_9_gram12 : Tree 12 := .split 199 0x63a893b7b37692a5a295b364a27392634263716321639643a04390439342a042904296326132a671726140314321a9402130321063a893b7b376437692a5b364426371632163a0439043a04290426132a671436140314321a9402130321074b997b863a893b7b37692a5b364a183a273b4637263426371632163a043904397429342a04290426132a6714361726190414031432121303210a9b863a893b791b7b37692a5b3648164a183a2734263716321636132ba71a6714361432121303210a9b863a88164a183426371632163b1326132ba71a67143212130321063a8b1648164a183a073b463426371632163b1326132a671436143212130321063a8b186b376b2769764b3648164a1834263716321636132a6714361726143212130321063a88164a183426371632163b4326132a67143212130321063a8427681647163216397b26132a671436172612130321063a8b286b376b2768276716321636132a67172612130321063a86184a183a6737263716321632130321063a8a68774b67486b17681762176a67372637163 7 8 (106520024110325) box9447_9_gram13 box9447_9_gram14
private theorem box9447_9_gram12_checked : box9447_9_gram12.checkToFrom row9447Orientation.signs (fun _ => false) box9447_9_gram11_left = true :=
  Tree.checkToFrom_split_eq box9447_9_gram12_run box9447_9_gram12_left_eq box9447_9_gram12_right_eq box9447_9_gram13_checked box9447_9_gram14_checked

private def box9447_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_9_gram11_right.bind (run row9447Orientation.signs 32 0x613232616321213032102176618481747183814321304310321074b6437681742163b43240312130321074b64376b27672632163b43221303210638774b67486b476b376b27621767263))).map Grid.toRows)
private def box9447_9_gram15_run0 : Option (Grid 12) := box9447_9_gram15_run0Rows.map Grid.ofRows
private theorem box9447_9_gram15_run0_eq : (box9447_9_gram11_right.bind (run row9447Orientation.signs 32 0x613232616321213032102176618481747183814321304310321074b6437681742163b43240312130321074b64376b27672632163b43221303210638774b67486b476b376b27621767263)) = box9447_9_gram15_run0 := by decide +kernel

private def box9447_9_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_9_gram15_run0.bind (run row9447Orientation.signs 5 0x61323261632121303210))).map Grid.toRows)
private def box9447_9_gram15_run32 : Option (Grid 12) := box9447_9_gram15_run32Rows.map Grid.ofRows
private theorem box9447_9_gram15_run32_eq : (box9447_9_gram15_run0.bind (run row9447Orientation.signs 5 0x61323261632121303210)) = box9447_9_gram15_run32 := by decide +kernel

private theorem box9447_9_gram15_run : box9447_9_gram11_right.bind (run row9447Orientation.signs 37 0x613232616321213032102176618481747183814321304310321074b6437681742163b43240312130321074b64376b27672632163b43221303210638774b67486b476b376b27621767263) = box9447_9_gram15_run32 :=
  run_from_eq row9447Orientation.signs 32 5 0x613232616321213032102176618481747183814321304310321074b6437681742163b43240312130321074b64376b27672632163b43221303210638774b67486b476b376b27621767263 box9447_9_gram15_run0_eq (box9447_9_gram15_run32_eq)

def box9447_9_gram15 : Tree 12 := .close 37 0x613232616321213032102176618481747183814321304310321074b6437681742163b43240312130321074b64376b27672632163b43221303210638774b67486b476b376b27621767263
private theorem box9447_9_gram15_checked : box9447_9_gram15.checkToFrom row9447Orientation.signs (fun _ => false) box9447_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box9447_9_gram15_run (by decide +kernel)

def box9447_9_gram11 : Tree 12 := .split 1 0xa387 6 7 (47392219340687) box9447_9_gram12 box9447_9_gram15
private theorem box9447_9_gram11_checked : box9447_9_gram11.checkToFrom row9447Orientation.signs (fun _ => false) box9447_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box9447_9_gram11_run box9447_9_gram11_left_eq box9447_9_gram11_right_eq box9447_9_gram12_checked box9447_9_gram15_checked

def box9447_9_gram7 : Tree 12 := .split 1 0x7486 7 8 (95829129543431) box9447_9_gram8 box9447_9_gram11
private theorem box9447_9_gram7_checked : box9447_9_gram7.checkToFrom row9447Orientation.signs (fun _ => false) box9447_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box9447_9_gram7_run box9447_9_gram7_left_eq box9447_9_gram7_right_eq box9447_9_gram8_checked box9447_9_gram11_checked

private theorem box9447_9_gram16_run : box9447_9_gram6_right.bind (run row9447Orientation.signs 0 0x0) = box9447_9_gram6_right :=
  run_from_zero row9447Orientation.signs 0 box9447_9_gram6_right

private def box9447_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_9_gram6_right 0 0 7 8 (95829129543431) false).map Grid.toRows)
private def box9447_9_gram16_left : Option (Grid 12) := box9447_9_gram16_leftRows.map Grid.ofRows
private theorem box9447_9_gram16_left_eq : splitChild? row9447Orientation.signs box9447_9_gram6_right 0 0 7 8 (95829129543431) false = box9447_9_gram16_left := by decide +kernel

private def box9447_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_9_gram6_right 0 0 7 8 (95829129543431) true).map Grid.toRows)
private def box9447_9_gram16_right : Option (Grid 12) := box9447_9_gram16_rightRows.map Grid.ofRows
private theorem box9447_9_gram16_right_eq : splitChild? row9447Orientation.signs box9447_9_gram6_right 0 0 7 8 (95829129543431) true = box9447_9_gram16_right := by decide +kernel

private def box9447_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_9_gram16_left.bind (run row9447Orientation.signs 1 0xa387))).map Grid.toRows)
private def box9447_9_gram17_run0 : Option (Grid 12) := box9447_9_gram17_run0Rows.map Grid.ofRows
private theorem box9447_9_gram17_run0_eq : (box9447_9_gram16_left.bind (run row9447Orientation.signs 1 0xa387)) = box9447_9_gram17_run0 := by decide +kernel

private theorem box9447_9_gram17_run : box9447_9_gram16_left.bind (run row9447Orientation.signs 1 0xa387) = box9447_9_gram17_run0 :=
  box9447_9_gram17_run0_eq

private def box9447_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_9_gram17_run0 0 0 6 7 (86812073817405) false).map Grid.toRows)
private def box9447_9_gram17_left : Option (Grid 12) := box9447_9_gram17_leftRows.map Grid.ofRows
private theorem box9447_9_gram17_left_eq : splitChild? row9447Orientation.signs box9447_9_gram17_run0 0 0 6 7 (86812073817405) false = box9447_9_gram17_left := by decide +kernel

private def box9447_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_9_gram17_run0 0 0 6 7 (86812073817405) true).map Grid.toRows)
private def box9447_9_gram17_right : Option (Grid 12) := box9447_9_gram17_rightRows.map Grid.ofRows
private theorem box9447_9_gram17_right_eq : splitChild? row9447Orientation.signs box9447_9_gram17_run0 0 0 6 7 (86812073817405) true = box9447_9_gram17_right := by decide +kernel

private def box9447_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_9_gram17_left.bind (run row9447Orientation.signs 5 0x648774b6b4867486b876))).map Grid.toRows)
private def box9447_9_gram18_run0 : Option (Grid 12) := box9447_9_gram18_run0Rows.map Grid.ofRows
private theorem box9447_9_gram18_run0_eq : (box9447_9_gram17_left.bind (run row9447Orientation.signs 5 0x648774b6b4867486b876)) = box9447_9_gram18_run0 := by decide +kernel

private theorem box9447_9_gram18_run : box9447_9_gram17_left.bind (run row9447Orientation.signs 5 0x648774b6b4867486b876) = box9447_9_gram18_run0 :=
  box9447_9_gram18_run0_eq

def box9447_9_gram18 : Tree 12 := .close 5 0x648774b6b4867486b876
private theorem box9447_9_gram18_checked : box9447_9_gram18.checkToFrom row9447Orientation.signs (fun _ => false) box9447_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box9447_9_gram18_run (by decide +kernel)

private def box9447_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_9_gram17_right.bind (run row9447Orientation.signs 8 0x304143a774b6b432b387b376b2767263))).map Grid.toRows)
private def box9447_9_gram19_run0 : Option (Grid 12) := box9447_9_gram19_run0Rows.map Grid.ofRows
private theorem box9447_9_gram19_run0_eq : (box9447_9_gram17_right.bind (run row9447Orientation.signs 8 0x304143a774b6b432b387b376b2767263)) = box9447_9_gram19_run0 := by decide +kernel

private theorem box9447_9_gram19_run : box9447_9_gram17_right.bind (run row9447Orientation.signs 8 0x304143a774b6b432b387b376b2767263) = box9447_9_gram19_run0 :=
  box9447_9_gram19_run0_eq

def box9447_9_gram19 : Tree 12 := .close 8 0x304143a774b6b432b387b376b2767263
private theorem box9447_9_gram19_checked : box9447_9_gram19.checkToFrom row9447Orientation.signs (fun _ => false) box9447_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box9447_9_gram19_run (by decide +kernel)

def box9447_9_gram17 : Tree 12 := .split 1 0xa387 6 7 (86812073817405) box9447_9_gram18 box9447_9_gram19
private theorem box9447_9_gram17_checked : box9447_9_gram17.checkToFrom row9447Orientation.signs (fun _ => false) box9447_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box9447_9_gram17_run box9447_9_gram17_left_eq box9447_9_gram17_right_eq box9447_9_gram18_checked box9447_9_gram19_checked

private def box9447_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_9_gram16_right.bind (run row9447Orientation.signs 1 0xa387))).map Grid.toRows)
private def box9447_9_gram20_run0 : Option (Grid 12) := box9447_9_gram20_run0Rows.map Grid.ofRows
private theorem box9447_9_gram20_run0_eq : (box9447_9_gram16_right.bind (run row9447Orientation.signs 1 0xa387)) = box9447_9_gram20_run0 := by decide +kernel

private theorem box9447_9_gram20_run : box9447_9_gram16_right.bind (run row9447Orientation.signs 1 0xa387) = box9447_9_gram20_run0 :=
  box9447_9_gram20_run0_eq

private def box9447_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_9_gram20_run0 0 0 6 7 (86812073817405) false).map Grid.toRows)
private def box9447_9_gram20_left : Option (Grid 12) := box9447_9_gram20_leftRows.map Grid.ofRows
private theorem box9447_9_gram20_left_eq : splitChild? row9447Orientation.signs box9447_9_gram20_run0 0 0 6 7 (86812073817405) false = box9447_9_gram20_left := by decide +kernel

private def box9447_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9447Orientation.signs box9447_9_gram20_run0 0 0 6 7 (86812073817405) true).map Grid.toRows)
private def box9447_9_gram20_right : Option (Grid 12) := box9447_9_gram20_rightRows.map Grid.ofRows
private theorem box9447_9_gram20_right_eq : splitChild? row9447Orientation.signs box9447_9_gram20_run0 0 0 6 7 (86812073817405) true = box9447_9_gram20_right := by decide +kernel

private def box9447_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_9_gram20_left.bind (run row9447Orientation.signs 9 0x30414387748343a774b6b432b376b2767263))).map Grid.toRows)
private def box9447_9_gram21_run0 : Option (Grid 12) := box9447_9_gram21_run0Rows.map Grid.ofRows
private theorem box9447_9_gram21_run0_eq : (box9447_9_gram20_left.bind (run row9447Orientation.signs 9 0x30414387748343a774b6b432b376b2767263)) = box9447_9_gram21_run0 := by decide +kernel

private theorem box9447_9_gram21_run : box9447_9_gram20_left.bind (run row9447Orientation.signs 9 0x30414387748343a774b6b432b376b2767263) = box9447_9_gram21_run0 :=
  box9447_9_gram21_run0_eq

def box9447_9_gram21 : Tree 12 := .close 9 0x30414387748343a774b6b432b376b2767263
private theorem box9447_9_gram21_checked : box9447_9_gram21.checkToFrom row9447Orientation.signs (fun _ => false) box9447_9_gram20_left = true :=
  Tree.checkToFrom_close_eq box9447_9_gram21_run (by decide +kernel)

private def box9447_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_9_gram20_right.bind (run row9447Orientation.signs 9 0x30414387748343a774b6b432b376b2767263))).map Grid.toRows)
private def box9447_9_gram22_run0 : Option (Grid 12) := box9447_9_gram22_run0Rows.map Grid.ofRows
private theorem box9447_9_gram22_run0_eq : (box9447_9_gram20_right.bind (run row9447Orientation.signs 9 0x30414387748343a774b6b432b376b2767263)) = box9447_9_gram22_run0 := by decide +kernel

private theorem box9447_9_gram22_run : box9447_9_gram20_right.bind (run row9447Orientation.signs 9 0x30414387748343a774b6b432b376b2767263) = box9447_9_gram22_run0 :=
  box9447_9_gram22_run0_eq

def box9447_9_gram22 : Tree 12 := .close 9 0x30414387748343a774b6b432b376b2767263
private theorem box9447_9_gram22_checked : box9447_9_gram22.checkToFrom row9447Orientation.signs (fun _ => false) box9447_9_gram20_right = true :=
  Tree.checkToFrom_close_eq box9447_9_gram22_run (by decide +kernel)

def box9447_9_gram20 : Tree 12 := .split 1 0xa387 6 7 (86812073817405) box9447_9_gram21 box9447_9_gram22
private theorem box9447_9_gram20_checked : box9447_9_gram20.checkToFrom row9447Orientation.signs (fun _ => false) box9447_9_gram16_right = true :=
  Tree.checkToFrom_split_eq box9447_9_gram20_run box9447_9_gram20_left_eq box9447_9_gram20_right_eq box9447_9_gram21_checked box9447_9_gram22_checked

def box9447_9_gram16 : Tree 12 := .split 0 0x0 7 8 (95829129543431) box9447_9_gram17 box9447_9_gram20
private theorem box9447_9_gram16_checked : box9447_9_gram16.checkToFrom row9447Orientation.signs (fun _ => false) box9447_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box9447_9_gram16_run box9447_9_gram16_left_eq box9447_9_gram16_right_eq box9447_9_gram17_checked box9447_9_gram20_checked

def box9447_9_gram6 : Tree 12 := .split 1 0x7483 6 7 (67102146579046) box9447_9_gram7 box9447_9_gram16
private theorem box9447_9_gram6_checked : box9447_9_gram6.checkToFrom row9447Orientation.signs (fun _ => false) box9447_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box9447_9_gram6_run box9447_9_gram6_left_eq box9447_9_gram6_right_eq box9447_9_gram7_checked box9447_9_gram16_checked

def box9447_9_gram2 : Tree 12 := .split 0 0x0 7 8 (74447340409643) box9447_9_gram3 box9447_9_gram6
private theorem box9447_9_gram2_checked : box9447_9_gram2.checkToFrom row9447Orientation.signs (fun _ => false) box9447_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box9447_9_gram2_run box9447_9_gram2_left_eq box9447_9_gram2_right_eq box9447_9_gram3_checked box9447_9_gram6_checked

private def box9447_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_9_gram1_right.bind (run row9447Orientation.signs 32 0x63b7b364b432632143212130321043a6b286b376b276426376a1a6718231723143212130321081644263a1632163a6436132432121303210a376a183426321632130431032102163213032102163814340312130321043a6a673216363b77263))).map Grid.toRows)
private def box9447_9_gram23_run0 : Option (Grid 12) := box9447_9_gram23_run0Rows.map Grid.ofRows
private theorem box9447_9_gram23_run0_eq : (box9447_9_gram1_right.bind (run row9447Orientation.signs 32 0x63b7b364b432632143212130321043a6b286b376b276426376a1a6718231723143212130321081644263a1632163a6436132432121303210a376a183426321632130431032102163213032102163814340312130321043a6a673216363b77263)) = box9447_9_gram23_run0 := by decide +kernel

private def box9447_9_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9447_9_gram23_run0.bind (run row9447Orientation.signs 16 0x63b7b364b432632143212130321043a6b286b376b276426376a1a67182317231))).map Grid.toRows)
private def box9447_9_gram23_run32 : Option (Grid 12) := box9447_9_gram23_run32Rows.map Grid.ofRows
private theorem box9447_9_gram23_run32_eq : (box9447_9_gram23_run0.bind (run row9447Orientation.signs 16 0x63b7b364b432632143212130321043a6b286b376b276426376a1a67182317231)) = box9447_9_gram23_run32 := by decide +kernel

private theorem box9447_9_gram23_run : box9447_9_gram1_right.bind (run row9447Orientation.signs 48 0x63b7b364b432632143212130321043a6b286b376b276426376a1a6718231723143212130321081644263a1632163a6436132432121303210a376a183426321632130431032102163213032102163814340312130321043a6a673216363b77263) = box9447_9_gram23_run32 :=
  run_from_eq row9447Orientation.signs 32 16 0x63b7b364b432632143212130321043a6b286b376b276426376a1a6718231723143212130321081644263a1632163a6436132432121303210a376a183426321632130431032102163213032102163814340312130321043a6a673216363b77263 box9447_9_gram23_run0_eq (box9447_9_gram23_run32_eq)

def box9447_9_gram23 : Tree 12 := .close 48 0x63b7b364b432632143212130321043a6b286b376b276426376a1a6718231723143212130321081644263a1632163a6436132432121303210a376a183426321632130431032102163213032102163814340312130321043a6a673216363b77263
private theorem box9447_9_gram23_checked : box9447_9_gram23.checkToFrom row9447Orientation.signs (fun _ => false) box9447_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box9447_9_gram23_run (by decide +kernel)

def box9447_9_gram1 : Tree 12 := .split 5 0x32404310403121404310 6 7 (106522001055765) box9447_9_gram2 box9447_9_gram23
theorem box9447_9_gram1_checked : box9447_9_gram1.checkToFrom row9447Orientation.signs (fun _ => false) box9447_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box9447_9_gram1_run box9447_9_gram1_left_eq box9447_9_gram1_right_eq box9447_9_gram2_checked box9447_9_gram23_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
