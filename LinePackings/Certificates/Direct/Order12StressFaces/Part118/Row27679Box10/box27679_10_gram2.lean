module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box10.Bounds

/-! # Gram checks for row 27679 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram1_left.bind (run row27679Orientation.signs 1 0x7541))).map Grid.toRows)
private def box27679_10_gram2_run0 : Option (Grid 12) := box27679_10_gram2_run0Rows.map Grid.ofRows
private theorem box27679_10_gram2_run0_eq : (box27679_10_gram1_left.bind (run row27679Orientation.signs 1 0x7541)) = box27679_10_gram2_run0 := by decide +kernel

private theorem box27679_10_gram2_run : box27679_10_gram1_left.bind (run row27679Orientation.signs 1 0x7541) = box27679_10_gram2_run0 :=
  box27679_10_gram2_run0_eq

private def box27679_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram2_run0 0 0 1 7 (-135750441265597) false).map Grid.toRows)
private def box27679_10_gram2_left : Option (Grid 12) := box27679_10_gram2_leftRows.map Grid.ofRows
private theorem box27679_10_gram2_left_eq : splitChild? row27679Orientation.signs box27679_10_gram2_run0 0 0 1 7 (-135750441265597) false = box27679_10_gram2_left := by decide +kernel

private def box27679_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram2_run0 0 0 1 7 (-135750441265597) true).map Grid.toRows)
private def box27679_10_gram2_right : Option (Grid 12) := box27679_10_gram2_rightRows.map Grid.ofRows
private theorem box27679_10_gram2_right_eq : splitChild? row27679Orientation.signs box27679_10_gram2_run0 0 0 1 7 (-135750441265597) true = box27679_10_gram2_right := by decide +kernel

private def box27679_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram2_left.bind (run row27679Orientation.signs 22 0x7321321021a771a5a17575637163a172617276327321632153212130321021a7a17561735263765332717541))).map Grid.toRows)
private def box27679_10_gram3_run0 : Option (Grid 12) := box27679_10_gram3_run0Rows.map Grid.ofRows
private theorem box27679_10_gram3_run0_eq : (box27679_10_gram2_left.bind (run row27679Orientation.signs 22 0x7321321021a771a5a17575637163a172617276327321632153212130321021a7a17561735263765332717541)) = box27679_10_gram3_run0 := by decide +kernel

private theorem box27679_10_gram3_run : box27679_10_gram2_left.bind (run row27679Orientation.signs 22 0x7321321021a771a5a17575637163a172617276327321632153212130321021a7a17561735263765332717541) = box27679_10_gram3_run0 :=
  box27679_10_gram3_run0_eq

def box27679_10_gram3 : Tree 12 := .close 22 0x7321321021a771a5a17575637163a172617276327321632153212130321021a7a17561735263765332717541
private theorem box27679_10_gram3_checked : box27679_10_gram3.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box27679_10_gram3_run (by decide +kernel)

private theorem box27679_10_gram4_run : box27679_10_gram2_right.bind (run row27679Orientation.signs 0 0x0) = box27679_10_gram2_right :=
  run_from_zero row27679Orientation.signs 0 box27679_10_gram2_right

private def box27679_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram2_right 0 0 3 4 (91518428542373) false).map Grid.toRows)
private def box27679_10_gram4_left : Option (Grid 12) := box27679_10_gram4_leftRows.map Grid.ofRows
private theorem box27679_10_gram4_left_eq : splitChild? row27679Orientation.signs box27679_10_gram2_right 0 0 3 4 (91518428542373) false = box27679_10_gram4_left := by decide +kernel

private def box27679_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram2_right 0 0 3 4 (91518428542373) true).map Grid.toRows)
private def box27679_10_gram4_right : Option (Grid 12) := box27679_10_gram4_rightRows.map Grid.ofRows
private theorem box27679_10_gram4_right_eq : splitChild? row27679Orientation.signs box27679_10_gram2_right 0 0 3 4 (91518428542373) true = box27679_10_gram4_right := by decide +kernel

private def box27679_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram4_left.bind (run row27679Orientation.signs 7 0x319663b46194b384b64391436431))).map Grid.toRows)
private def box27679_10_gram5_run0 : Option (Grid 12) := box27679_10_gram5_run0Rows.map Grid.ofRows
private theorem box27679_10_gram5_run0_eq : (box27679_10_gram4_left.bind (run row27679Orientation.signs 7 0x319663b46194b384b64391436431)) = box27679_10_gram5_run0 := by decide +kernel

private theorem box27679_10_gram5_run : box27679_10_gram4_left.bind (run row27679Orientation.signs 7 0x319663b46194b384b64391436431) = box27679_10_gram5_run0 :=
  box27679_10_gram5_run0_eq

def box27679_10_gram5 : Tree 12 := .close 7 0x319663b46194b384b64391436431
private theorem box27679_10_gram5_checked : box27679_10_gram5.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box27679_10_gram5_run (by decide +kernel)

private def box27679_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram4_right.bind (run row27679Orientation.signs 2 0xb3646493))).map Grid.toRows)
private def box27679_10_gram6_run0 : Option (Grid 12) := box27679_10_gram6_run0Rows.map Grid.ofRows
private theorem box27679_10_gram6_run0_eq : (box27679_10_gram4_right.bind (run row27679Orientation.signs 2 0xb3646493)) = box27679_10_gram6_run0 := by decide +kernel

private theorem box27679_10_gram6_run : box27679_10_gram4_right.bind (run row27679Orientation.signs 2 0xb3646493) = box27679_10_gram6_run0 :=
  box27679_10_gram6_run0_eq

private def box27679_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram6_run0 0 0 1 7 (-117192987532039) false).map Grid.toRows)
private def box27679_10_gram6_left : Option (Grid 12) := box27679_10_gram6_leftRows.map Grid.ofRows
private theorem box27679_10_gram6_left_eq : splitChild? row27679Orientation.signs box27679_10_gram6_run0 0 0 1 7 (-117192987532039) false = box27679_10_gram6_left := by decide +kernel

private def box27679_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram6_run0 0 0 1 7 (-117192987532039) true).map Grid.toRows)
private def box27679_10_gram6_right : Option (Grid 12) := box27679_10_gram6_rightRows.map Grid.ofRows
private theorem box27679_10_gram6_right_eq : splitChild? row27679Orientation.signs box27679_10_gram6_run0 0 0 1 7 (-117192987532039) true = box27679_10_gram6_right := by decide +kernel

private def box27679_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram6_left.bind (run row27679Orientation.signs 21 0x85a7547175635341a821213032105471756353415471a3412187a475a175756354718271327175417341))).map Grid.toRows)
private def box27679_10_gram7_run0 : Option (Grid 12) := box27679_10_gram7_run0Rows.map Grid.ofRows
private theorem box27679_10_gram7_run0_eq : (box27679_10_gram6_left.bind (run row27679Orientation.signs 21 0x85a7547175635341a821213032105471756353415471a3412187a475a175756354718271327175417341)) = box27679_10_gram7_run0 := by decide +kernel

private theorem box27679_10_gram7_run : box27679_10_gram6_left.bind (run row27679Orientation.signs 21 0x85a7547175635341a821213032105471756353415471a3412187a475a175756354718271327175417341) = box27679_10_gram7_run0 :=
  box27679_10_gram7_run0_eq

private def box27679_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram7_run0 0 0 3 4 (109216192060475) false).map Grid.toRows)
private def box27679_10_gram7_left : Option (Grid 12) := box27679_10_gram7_leftRows.map Grid.ofRows
private theorem box27679_10_gram7_left_eq : splitChild? row27679Orientation.signs box27679_10_gram7_run0 0 0 3 4 (109216192060475) false = box27679_10_gram7_left := by decide +kernel

private def box27679_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram7_run0 0 0 3 4 (109216192060475) true).map Grid.toRows)
private def box27679_10_gram7_right : Option (Grid 12) := box27679_10_gram7_rightRows.map Grid.ofRows
private theorem box27679_10_gram7_right_eq : splitChild? row27679Orientation.signs box27679_10_gram7_run0 0 0 3 4 (109216192060475) true = box27679_10_gram7_right := by decide +kernel

private def box27679_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram7_left.bind (run row27679Orientation.signs 10 0x7084807480548453854380435341704154314031))).map Grid.toRows)
private def box27679_10_gram8_run0 : Option (Grid 12) := box27679_10_gram8_run0Rows.map Grid.ofRows
private theorem box27679_10_gram8_run0_eq : (box27679_10_gram7_left.bind (run row27679Orientation.signs 10 0x7084807480548453854380435341704154314031)) = box27679_10_gram8_run0 := by decide +kernel

private theorem box27679_10_gram8_run : box27679_10_gram7_left.bind (run row27679Orientation.signs 10 0x7084807480548453854380435341704154314031) = box27679_10_gram8_run0 :=
  box27679_10_gram8_run0_eq

def box27679_10_gram8 : Tree 12 := .close 10 0x7084807480548453854380435341704154314031
private theorem box27679_10_gram8_checked : box27679_10_gram8.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box27679_10_gram8_run (by decide +kernel)

private def box27679_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram7_right.bind (run row27679Orientation.signs 9 0xa175a17475a3a45353a7a387a35475637341))).map Grid.toRows)
private def box27679_10_gram9_run0 : Option (Grid 12) := box27679_10_gram9_run0Rows.map Grid.ofRows
private theorem box27679_10_gram9_run0_eq : (box27679_10_gram7_right.bind (run row27679Orientation.signs 9 0xa175a17475a3a45353a7a387a35475637341)) = box27679_10_gram9_run0 := by decide +kernel

private theorem box27679_10_gram9_run : box27679_10_gram7_right.bind (run row27679Orientation.signs 9 0xa175a17475a3a45353a7a387a35475637341) = box27679_10_gram9_run0 :=
  box27679_10_gram9_run0_eq

def box27679_10_gram9 : Tree 12 := .close 9 0xa175a17475a3a45353a7a387a35475637341
private theorem box27679_10_gram9_checked : box27679_10_gram9.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box27679_10_gram9_run (by decide +kernel)

def box27679_10_gram7 : Tree 12 := .split 21 0x85a7547175635341a821213032105471756353415471a3412187a475a175756354718271327175417341 3 4 (109216192060475) box27679_10_gram8 box27679_10_gram9
private theorem box27679_10_gram7_checked : box27679_10_gram7.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box27679_10_gram7_run box27679_10_gram7_left_eq box27679_10_gram7_right_eq box27679_10_gram8_checked box27679_10_gram9_checked

private def box27679_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram6_right.bind (run row27679Orientation.signs 5 0x75635341547175637341))).map Grid.toRows)
private def box27679_10_gram10_run0 : Option (Grid 12) := box27679_10_gram10_run0Rows.map Grid.ofRows
private theorem box27679_10_gram10_run0_eq : (box27679_10_gram6_right.bind (run row27679Orientation.signs 5 0x75635341547175637341)) = box27679_10_gram10_run0 := by decide +kernel

private theorem box27679_10_gram10_run : box27679_10_gram6_right.bind (run row27679Orientation.signs 5 0x75635341547175637341) = box27679_10_gram10_run0 :=
  box27679_10_gram10_run0_eq

private def box27679_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram10_run0 0 0 3 4 (109216192060475) false).map Grid.toRows)
private def box27679_10_gram10_left : Option (Grid 12) := box27679_10_gram10_leftRows.map Grid.ofRows
private theorem box27679_10_gram10_left_eq : splitChild? row27679Orientation.signs box27679_10_gram10_run0 0 0 3 4 (109216192060475) false = box27679_10_gram10_left := by decide +kernel

private def box27679_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram10_run0 0 0 3 4 (109216192060475) true).map Grid.toRows)
private def box27679_10_gram10_right : Option (Grid 12) := box27679_10_gram10_rightRows.map Grid.ofRows
private theorem box27679_10_gram10_right_eq : splitChild? row27679Orientation.signs box27679_10_gram10_run0 0 0 3 4 (109216192060475) true = box27679_10_gram10_right := by decide +kernel

private def box27679_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram10_left.bind (run row27679Orientation.signs 32 0x80418431803181a7a187a175a8548193756398438543a47154715341984063b985a7a175b384b36464937563b6439143804354718541754173415341643154314031))).map Grid.toRows)
private def box27679_10_gram11_run0 : Option (Grid 12) := box27679_10_gram11_run0Rows.map Grid.ofRows
private theorem box27679_10_gram11_run0_eq : (box27679_10_gram10_left.bind (run row27679Orientation.signs 32 0x80418431803181a7a187a175a8548193756398438543a47154715341984063b985a7a175b384b36464937563b6439143804354718541754173415341643154314031)) = box27679_10_gram11_run0 := by decide +kernel

private def box27679_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram11_run0.bind (run row27679Orientation.signs 1 0x8041))).map Grid.toRows)
private def box27679_10_gram11_run32 : Option (Grid 12) := box27679_10_gram11_run32Rows.map Grid.ofRows
private theorem box27679_10_gram11_run32_eq : (box27679_10_gram11_run0.bind (run row27679Orientation.signs 1 0x8041)) = box27679_10_gram11_run32 := by decide +kernel

private theorem box27679_10_gram11_run : box27679_10_gram10_left.bind (run row27679Orientation.signs 33 0x80418431803181a7a187a175a8548193756398438543a47154715341984063b985a7a175b384b36464937563b6439143804354718541754173415341643154314031) = box27679_10_gram11_run32 :=
  run_from_eq row27679Orientation.signs 32 1 0x80418431803181a7a187a175a8548193756398438543a47154715341984063b985a7a175b384b36464937563b6439143804354718541754173415341643154314031 box27679_10_gram11_run0_eq (box27679_10_gram11_run32_eq)

def box27679_10_gram11 : Tree 12 := .close 33 0x80418431803181a7a187a175a8548193756398438543a47154715341984063b985a7a175b384b36464937563b6439143804354718541754173415341643154314031
private theorem box27679_10_gram11_checked : box27679_10_gram11.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box27679_10_gram11_run (by decide +kernel)

private def box27679_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram10_right.bind (run row27679Orientation.signs 19 0xa8212130321021303210a1757563534121303210547121303210a39797417563914332717341))).map Grid.toRows)
private def box27679_10_gram12_run0 : Option (Grid 12) := box27679_10_gram12_run0Rows.map Grid.ofRows
private theorem box27679_10_gram12_run0_eq : (box27679_10_gram10_right.bind (run row27679Orientation.signs 19 0xa8212130321021303210a1757563534121303210547121303210a39797417563914332717341)) = box27679_10_gram12_run0 := by decide +kernel

private theorem box27679_10_gram12_run : box27679_10_gram10_right.bind (run row27679Orientation.signs 19 0xa8212130321021303210a1757563534121303210547121303210a39797417563914332717341) = box27679_10_gram12_run0 :=
  box27679_10_gram12_run0_eq

private def box27679_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram12_run0 0 0 1 7 (-107914260665260) false).map Grid.toRows)
private def box27679_10_gram12_left : Option (Grid 12) := box27679_10_gram12_leftRows.map Grid.ofRows
private theorem box27679_10_gram12_left_eq : splitChild? row27679Orientation.signs box27679_10_gram12_run0 0 0 1 7 (-107914260665260) false = box27679_10_gram12_left := by decide +kernel

private def box27679_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram12_run0 0 0 1 7 (-107914260665260) true).map Grid.toRows)
private def box27679_10_gram12_right : Option (Grid 12) := box27679_10_gram12_rightRows.map Grid.ofRows
private theorem box27679_10_gram12_right_eq : splitChild? row27679Orientation.signs box27679_10_gram12_run0 0 0 1 7 (-107914260665260) true = box27679_10_gram12_right := by decide +kernel

private def box27679_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram12_left.bind (run row27679Orientation.signs 17 0xa38773a5a37575a35341a821a32121303210a387a175827375635471327175417341))).map Grid.toRows)
private def box27679_10_gram13_run0 : Option (Grid 12) := box27679_10_gram13_run0Rows.map Grid.ofRows
private theorem box27679_10_gram13_run0_eq : (box27679_10_gram12_left.bind (run row27679Orientation.signs 17 0xa38773a5a37575a35341a821a32121303210a387a175827375635471327175417341)) = box27679_10_gram13_run0 := by decide +kernel

private theorem box27679_10_gram13_run : box27679_10_gram12_left.bind (run row27679Orientation.signs 17 0xa38773a5a37575a35341a821a32121303210a387a175827375635471327175417341) = box27679_10_gram13_run0 :=
  box27679_10_gram13_run0_eq

def box27679_10_gram13 : Tree 12 := .close 17 0xa38773a5a37575a35341a821a32121303210a387a175827375635471327175417341
private theorem box27679_10_gram13_checked : box27679_10_gram13.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box27679_10_gram13_run (by decide +kernel)

private def box27679_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram12_right.bind (run row27679Orientation.signs 15 0x71a5a174a45353a7a387a354a4715471a8212130a1758273756332717341))).map Grid.toRows)
private def box27679_10_gram14_run0 : Option (Grid 12) := box27679_10_gram14_run0Rows.map Grid.ofRows
private theorem box27679_10_gram14_run0_eq : (box27679_10_gram12_right.bind (run row27679Orientation.signs 15 0x71a5a174a45353a7a387a354a4715471a8212130a1758273756332717341)) = box27679_10_gram14_run0 := by decide +kernel

private theorem box27679_10_gram14_run : box27679_10_gram12_right.bind (run row27679Orientation.signs 15 0x71a5a174a45353a7a387a354a4715471a8212130a1758273756332717341) = box27679_10_gram14_run0 :=
  box27679_10_gram14_run0_eq

def box27679_10_gram14 : Tree 12 := .close 15 0x71a5a174a45353a7a387a354a4715471a8212130a1758273756332717341
private theorem box27679_10_gram14_checked : box27679_10_gram14.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box27679_10_gram14_run (by decide +kernel)

def box27679_10_gram12 : Tree 12 := .split 19 0xa8212130321021303210a1757563534121303210547121303210a39797417563914332717341 1 7 (-107914260665260) box27679_10_gram13 box27679_10_gram14
private theorem box27679_10_gram12_checked : box27679_10_gram12.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram10_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram12_run box27679_10_gram12_left_eq box27679_10_gram12_right_eq box27679_10_gram13_checked box27679_10_gram14_checked

def box27679_10_gram10 : Tree 12 := .split 5 0x75635341547175637341 3 4 (109216192060475) box27679_10_gram11 box27679_10_gram12
private theorem box27679_10_gram10_checked : box27679_10_gram10.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram10_run box27679_10_gram10_left_eq box27679_10_gram10_right_eq box27679_10_gram11_checked box27679_10_gram12_checked

def box27679_10_gram6 : Tree 12 := .split 2 0xb3646493 1 7 (-117192987532039) box27679_10_gram7 box27679_10_gram10
private theorem box27679_10_gram6_checked : box27679_10_gram6.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram6_run box27679_10_gram6_left_eq box27679_10_gram6_right_eq box27679_10_gram7_checked box27679_10_gram10_checked

def box27679_10_gram4 : Tree 12 := .split 0 0x0 3 4 (91518428542373) box27679_10_gram5 box27679_10_gram6
private theorem box27679_10_gram4_checked : box27679_10_gram4.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram4_run box27679_10_gram4_left_eq box27679_10_gram4_right_eq box27679_10_gram5_checked box27679_10_gram6_checked

def box27679_10_gram2 : Tree 12 := .split 1 0x7541 1 7 (-135750441265597) box27679_10_gram3 box27679_10_gram4
theorem box27679_10_gram2_checked : box27679_10_gram2.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box27679_10_gram2_run box27679_10_gram2_left_eq box27679_10_gram2_right_eq box27679_10_gram3_checked box27679_10_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
