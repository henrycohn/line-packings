module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22836Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22836Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22836 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22836_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22836Pattern row22836Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box22836_3_start : Option (Grid 12) := box22836_3_startRows.map Grid.ofRows
private theorem box22836_3_start_eq : (some (angleStart row22836Pattern row22836Cuts (206373934487043, 206743370393976))) = box22836_3_start := by decide +kernel

private def box22836_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_3_start.bind (run row22836Orientation.signs 16 0x215321303210215321303210215321303210215321303210b175215354817351))).map Grid.toRows)
private def box22836_3_gram0_run0 : Option (Grid 12) := box22836_3_gram0_run0Rows.map Grid.ofRows
private theorem box22836_3_gram0_run0_eq : (box22836_3_start.bind (run row22836Orientation.signs 16 0x215321303210215321303210215321303210215321303210b175215354817351)) = box22836_3_gram0_run0 := by decide +kernel

private theorem box22836_3_gram0_run : box22836_3_start.bind (run row22836Orientation.signs 16 0x215321303210215321303210215321303210215321303210b175215354817351) = box22836_3_gram0_run0 :=
  box22836_3_gram0_run0_eq

private def box22836_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_3_gram0_run0 0 0 3 4 (136494224852046) false).map Grid.toRows)
private def box22836_3_gram0_left : Option (Grid 12) := box22836_3_gram0_leftRows.map Grid.ofRows
private theorem box22836_3_gram0_left_eq : splitChild? row22836Orientation.signs box22836_3_gram0_run0 0 0 3 4 (136494224852046) false = box22836_3_gram0_left := by decide +kernel

private def box22836_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_3_gram0_run0 0 0 3 4 (136494224852046) true).map Grid.toRows)
private def box22836_3_gram0_right : Option (Grid 12) := box22836_3_gram0_rightRows.map Grid.ofRows
private theorem box22836_3_gram0_right_eq : splitChild? row22836Orientation.signs box22836_3_gram0_run0 0 0 3 4 (136494224852046) true = box22836_3_gram0_right := by decide +kernel

private def box22836_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_3_gram0_left.bind (run row22836Orientation.signs 25 0xa3b8b3a8215321303210a3b8b3a8a3b8b375732076a47094976421536490654076a440315021649021303210438553415431))).map Grid.toRows)
private def box22836_3_gram1_run0 : Option (Grid 12) := box22836_3_gram1_run0Rows.map Grid.ofRows
private theorem box22836_3_gram1_run0_eq : (box22836_3_gram0_left.bind (run row22836Orientation.signs 25 0xa3b8b3a8215321303210a3b8b3a8a3b8b375732076a47094976421536490654076a440315021649021303210438553415431)) = box22836_3_gram1_run0 := by decide +kernel

private theorem box22836_3_gram1_run : box22836_3_gram0_left.bind (run row22836Orientation.signs 25 0xa3b8b3a8215321303210a3b8b3a8a3b8b375732076a47094976421536490654076a440315021649021303210438553415431) = box22836_3_gram1_run0 :=
  box22836_3_gram1_run0_eq

private def box22836_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_3_gram1_run0 0 0 3 10 (-55641565651255) false).map Grid.toRows)
private def box22836_3_gram1_left : Option (Grid 12) := box22836_3_gram1_leftRows.map Grid.ofRows
private theorem box22836_3_gram1_left_eq : splitChild? row22836Orientation.signs box22836_3_gram1_run0 0 0 3 10 (-55641565651255) false = box22836_3_gram1_left := by decide +kernel

private def box22836_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_3_gram1_run0 0 0 3 10 (-55641565651255) true).map Grid.toRows)
private def box22836_3_gram1_right : Option (Grid 12) := box22836_3_gram1_rightRows.map Grid.ofRows
private theorem box22836_3_gram1_right_eq : splitChild? row22836Orientation.signs box22836_3_gram1_run0 0 0 3 10 (-55641565651255) true = box22836_3_gram1_right := by decide +kernel

private def box22836_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_3_gram1_left.bind (run row22836Orientation.signs 5 0xb253b231b3a821303210))).map Grid.toRows)
private def box22836_3_gram2_run0 : Option (Grid 12) := box22836_3_gram2_run0Rows.map Grid.ofRows
private theorem box22836_3_gram2_run0_eq : (box22836_3_gram1_left.bind (run row22836Orientation.signs 5 0xb253b231b3a821303210)) = box22836_3_gram2_run0 := by decide +kernel

private theorem box22836_3_gram2_run : box22836_3_gram1_left.bind (run row22836Orientation.signs 5 0xb253b231b3a821303210) = box22836_3_gram2_run0 :=
  box22836_3_gram2_run0_eq

def box22836_3_gram2 : Tree 12 := .close 5 0xb253b231b3a821303210
private theorem box22836_3_gram2_checked : box22836_3_gram2.checkToFrom row22836Orientation.signs (fun _ => false) box22836_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box22836_3_gram2_run (by decide +kernel)

private def box22836_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_3_gram1_right.bind (run row22836Orientation.signs 32 0x643063a9a3b8b37573a464a36072753243606340732073b576a47094976464a36043753270324031649043606340732073b576a47094976464a360434031436063a9b3a863523210))).map Grid.toRows)
private def box22836_3_gram3_run0 : Option (Grid 12) := box22836_3_gram3_run0Rows.map Grid.ofRows
private theorem box22836_3_gram3_run0_eq : (box22836_3_gram1_right.bind (run row22836Orientation.signs 32 0x643063a9a3b8b37573a464a36072753243606340732073b576a47094976464a36043753270324031649043606340732073b576a47094976464a360434031436063a9b3a863523210)) = box22836_3_gram3_run0 := by decide +kernel

private def box22836_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_3_gram3_run0.bind (run row22836Orientation.signs 4 0x643063a9a3b8b375))).map Grid.toRows)
private def box22836_3_gram3_run32 : Option (Grid 12) := box22836_3_gram3_run32Rows.map Grid.ofRows
private theorem box22836_3_gram3_run32_eq : (box22836_3_gram3_run0.bind (run row22836Orientation.signs 4 0x643063a9a3b8b375)) = box22836_3_gram3_run32 := by decide +kernel

private theorem box22836_3_gram3_run : box22836_3_gram1_right.bind (run row22836Orientation.signs 36 0x643063a9a3b8b37573a464a36072753243606340732073b576a47094976464a36043753270324031649043606340732073b576a47094976464a360434031436063a9b3a863523210) = box22836_3_gram3_run32 :=
  run_from_eq row22836Orientation.signs 32 4 0x643063a9a3b8b37573a464a36072753243606340732073b576a47094976464a36043753270324031649043606340732073b576a47094976464a360434031436063a9b3a863523210 box22836_3_gram3_run0_eq (box22836_3_gram3_run32_eq)

def box22836_3_gram3 : Tree 12 := .close 36 0x643063a9a3b8b37573a464a36072753243606340732073b576a47094976464a36043753270324031649043606340732073b576a47094976464a360434031436063a9b3a863523210
private theorem box22836_3_gram3_checked : box22836_3_gram3.checkToFrom row22836Orientation.signs (fun _ => false) box22836_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box22836_3_gram3_run (by decide +kernel)

def box22836_3_gram1 : Tree 12 := .split 25 0xa3b8b3a8215321303210a3b8b3a8a3b8b375732076a47094976421536490654076a440315021649021303210438553415431 3 10 (-55641565651255) box22836_3_gram2 box22836_3_gram3
private theorem box22836_3_gram1_checked : box22836_3_gram1.checkToFrom row22836Orientation.signs (fun _ => false) box22836_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box22836_3_gram1_run box22836_3_gram1_left_eq box22836_3_gram1_right_eq box22836_3_gram2_checked box22836_3_gram3_checked

private def box22836_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_3_gram0_right.bind (run row22836Orientation.signs 32 0x42a7a274423150212130321042a7a274215342312130321042a7a274976421532130321042a776a4a274215364902130321042a7a39421534231403121303210))).map Grid.toRows)
private def box22836_3_gram4_run0 : Option (Grid 12) := box22836_3_gram4_run0Rows.map Grid.ofRows
private theorem box22836_3_gram4_run0_eq : (box22836_3_gram0_right.bind (run row22836Orientation.signs 32 0x42a7a274423150212130321042a7a274215342312130321042a7a274976421532130321042a776a4a274215364902130321042a7a39421534231403121303210)) = box22836_3_gram4_run0 := by decide +kernel

private theorem box22836_3_gram4_run : box22836_3_gram0_right.bind (run row22836Orientation.signs 32 0x42a7a274423150212130321042a7a274215342312130321042a7a274976421532130321042a776a4a274215364902130321042a7a39421534231403121303210) = box22836_3_gram4_run0 :=
  box22836_3_gram4_run0_eq

private def box22836_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_3_gram4_run0 0 0 3 10 (-64828242234226) false).map Grid.toRows)
private def box22836_3_gram4_left : Option (Grid 12) := box22836_3_gram4_leftRows.map Grid.ofRows
private theorem box22836_3_gram4_left_eq : splitChild? row22836Orientation.signs box22836_3_gram4_run0 0 0 3 10 (-64828242234226) false = box22836_3_gram4_left := by decide +kernel

private def box22836_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_3_gram4_run0 0 0 3 10 (-64828242234226) true).map Grid.toRows)
private def box22836_3_gram4_right : Option (Grid 12) := box22836_3_gram4_rightRows.map Grid.ofRows
private theorem box22836_3_gram4_right_eq : splitChild? row22836Orientation.signs box22836_3_gram4_run0 0 0 3 10 (-64828242234226) true = box22836_3_gram4_right := by decide +kernel

private def box22836_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_3_gram4_left.bind (run row22836Orientation.signs 4 0x53bab3a8a583a532))).map Grid.toRows)
private def box22836_3_gram5_run0 : Option (Grid 12) := box22836_3_gram5_run0Rows.map Grid.ofRows
private theorem box22836_3_gram5_run0_eq : (box22836_3_gram4_left.bind (run row22836Orientation.signs 4 0x53bab3a8a583a532)) = box22836_3_gram5_run0 := by decide +kernel

private theorem box22836_3_gram5_run : box22836_3_gram4_left.bind (run row22836Orientation.signs 4 0x53bab3a8a583a532) = box22836_3_gram5_run0 :=
  box22836_3_gram5_run0_eq

def box22836_3_gram5 : Tree 12 := .close 4 0x53bab3a8a583a532
private theorem box22836_3_gram5_checked : box22836_3_gram5.checkToFrom row22836Orientation.signs (fun _ => false) box22836_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box22836_3_gram5_run (by decide +kernel)

private def box22836_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_3_gram4_right.bind (run row22836Orientation.signs 8 0x635242a7a27465a3a53263a942a7a274))).map Grid.toRows)
private def box22836_3_gram6_run0 : Option (Grid 12) := box22836_3_gram6_run0Rows.map Grid.ofRows
private theorem box22836_3_gram6_run0_eq : (box22836_3_gram4_right.bind (run row22836Orientation.signs 8 0x635242a7a27465a3a53263a942a7a274)) = box22836_3_gram6_run0 := by decide +kernel

private theorem box22836_3_gram6_run : box22836_3_gram4_right.bind (run row22836Orientation.signs 8 0x635242a7a27465a3a53263a942a7a274) = box22836_3_gram6_run0 :=
  box22836_3_gram6_run0_eq

private def box22836_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_3_gram6_run0 0 0 3 4 (171618797623011) false).map Grid.toRows)
private def box22836_3_gram6_left : Option (Grid 12) := box22836_3_gram6_leftRows.map Grid.ofRows
private theorem box22836_3_gram6_left_eq : splitChild? row22836Orientation.signs box22836_3_gram6_run0 0 0 3 4 (171618797623011) false = box22836_3_gram6_left := by decide +kernel

private def box22836_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_3_gram6_run0 0 0 3 4 (171618797623011) true).map Grid.toRows)
private def box22836_3_gram6_right : Option (Grid 12) := box22836_3_gram6_rightRows.map Grid.ofRows
private theorem box22836_3_gram6_right_eq : splitChild? row22836Orientation.signs box22836_3_gram6_run0 0 0 3 4 (171618797623011) true = box22836_3_gram6_right := by decide +kernel

private def box22836_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_3_gram6_left.bind (run row22836Orientation.signs 26 0x409390634063604364726072635290427042423140316490324042a792a6439676a463947094a674a274a2646472764242314031))).map Grid.toRows)
private def box22836_3_gram7_run0 : Option (Grid 12) := box22836_3_gram7_run0Rows.map Grid.ofRows
private theorem box22836_3_gram7_run0_eq : (box22836_3_gram6_left.bind (run row22836Orientation.signs 26 0x409390634063604364726072635290427042423140316490324042a792a6439676a463947094a674a274a2646472764242314031)) = box22836_3_gram7_run0 := by decide +kernel

private theorem box22836_3_gram7_run : box22836_3_gram6_left.bind (run row22836Orientation.signs 26 0x409390634063604364726072635290427042423140316490324042a792a6439676a463947094a674a274a2646472764242314031) = box22836_3_gram7_run0 :=
  box22836_3_gram7_run0_eq

def box22836_3_gram7 : Tree 12 := .close 26 0x409390634063604364726072635290427042423140316490324042a792a6439676a463947094a674a274a2646472764242314031
private theorem box22836_3_gram7_checked : box22836_3_gram7.checkToFrom row22836Orientation.signs (fun _ => false) box22836_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box22836_3_gram7_run (by decide +kernel)

private def box22836_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_3_gram6_right.bind (run row22836Orientation.signs 32 0x436163a9a3b861b5b375b17571a4a164b17375627642653242317320651042a761b576a473a471a4a194709497a3a19361939183b1739843914343816490a2308130732063a9b3a873a4a3947094a04380434031))).map Grid.toRows)
private def box22836_3_gram8_run0 : Option (Grid 12) := box22836_3_gram8_run0Rows.map Grid.ofRows
private theorem box22836_3_gram8_run0_eq : (box22836_3_gram6_right.bind (run row22836Orientation.signs 32 0x436163a9a3b861b5b375b17571a4a164b17375627642653242317320651042a761b576a473a471a4a194709497a3a19361939183b1739843914343816490a2308130732063a9b3a873a4a3947094a04380434031)) = box22836_3_gram8_run0 := by decide +kernel

private def box22836_3_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_3_gram8_run0.bind (run row22836Orientation.signs 10 0x436163a9a3b861b5b375b17571a4a164b1737562))).map Grid.toRows)
private def box22836_3_gram8_run32 : Option (Grid 12) := box22836_3_gram8_run32Rows.map Grid.ofRows
private theorem box22836_3_gram8_run32_eq : (box22836_3_gram8_run0.bind (run row22836Orientation.signs 10 0x436163a9a3b861b5b375b17571a4a164b1737562)) = box22836_3_gram8_run32 := by decide +kernel

private theorem box22836_3_gram8_run : box22836_3_gram6_right.bind (run row22836Orientation.signs 42 0x436163a9a3b861b5b375b17571a4a164b17375627642653242317320651042a761b576a473a471a4a194709497a3a19361939183b1739843914343816490a2308130732063a9b3a873a4a3947094a04380434031) = box22836_3_gram8_run32 :=
  run_from_eq row22836Orientation.signs 32 10 0x436163a9a3b861b5b375b17571a4a164b17375627642653242317320651042a761b576a473a471a4a194709497a3a19361939183b1739843914343816490a2308130732063a9b3a873a4a3947094a04380434031 box22836_3_gram8_run0_eq (box22836_3_gram8_run32_eq)

def box22836_3_gram8 : Tree 12 := .close 42 0x436163a9a3b861b5b375b17571a4a164b17375627642653242317320651042a761b576a473a471a4a194709497a3a19361939183b1739843914343816490a2308130732063a9b3a873a4a3947094a04380434031
private theorem box22836_3_gram8_checked : box22836_3_gram8.checkToFrom row22836Orientation.signs (fun _ => false) box22836_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box22836_3_gram8_run (by decide +kernel)

def box22836_3_gram6 : Tree 12 := .split 8 0x635242a7a27465a3a53263a942a7a274 3 4 (171618797623011) box22836_3_gram7 box22836_3_gram8
private theorem box22836_3_gram6_checked : box22836_3_gram6.checkToFrom row22836Orientation.signs (fun _ => false) box22836_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box22836_3_gram6_run box22836_3_gram6_left_eq box22836_3_gram6_right_eq box22836_3_gram7_checked box22836_3_gram8_checked

def box22836_3_gram4 : Tree 12 := .split 32 0x42a7a274423150212130321042a7a274215342312130321042a7a274976421532130321042a776a4a274215364902130321042a7a39421534231403121303210 3 10 (-64828242234226) box22836_3_gram5 box22836_3_gram6
private theorem box22836_3_gram4_checked : box22836_3_gram4.checkToFrom row22836Orientation.signs (fun _ => false) box22836_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box22836_3_gram4_run box22836_3_gram4_left_eq box22836_3_gram4_right_eq box22836_3_gram5_checked box22836_3_gram6_checked

def box22836_3_gram0 : Tree 12 := .split 16 0x215321303210215321303210215321303210215321303210b175215354817351 3 4 (136494224852046) box22836_3_gram1 box22836_3_gram4
private theorem box22836_3_gram0_checked : box22836_3_gram0.checkToFrom row22836Orientation.signs (fun _ => false) box22836_3_start = true :=
  Tree.checkToFrom_split_eq box22836_3_gram0_run box22836_3_gram0_left_eq box22836_3_gram0_right_eq box22836_3_gram1_checked box22836_3_gram4_checked

def box22836_3 : CoherenceTree 12 := .box box22836_3_gram0

theorem box22836_3_checked : box22836_3.withAngles row22836Pattern row22836Orientation.signs row22836Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22836Pattern) (s := row22836Orientation.signs) (cuts := row22836Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box22836_3_gram0)
    box22836_3_start_eq box22836_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
