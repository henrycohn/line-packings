module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box14.Bounds

/-! # Gram checks for row 27679 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram1_left.bind (run row27679Orientation.signs 2 0x82717541))).map Grid.toRows)
private def box27679_14_gram2_run0 : Option (Grid 12) := box27679_14_gram2_run0Rows.map Grid.ofRows
private theorem box27679_14_gram2_run0_eq : (box27679_14_gram1_left.bind (run row27679Orientation.signs 2 0x82717541)) = box27679_14_gram2_run0 := by decide +kernel

private theorem box27679_14_gram2_run : box27679_14_gram1_left.bind (run row27679Orientation.signs 2 0x82717541) = box27679_14_gram2_run0 :=
  box27679_14_gram2_run0_eq

private def box27679_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram2_run0 0 0 1 7 (-130266265089610) false).map Grid.toRows)
private def box27679_14_gram2_left : Option (Grid 12) := box27679_14_gram2_leftRows.map Grid.ofRows
private theorem box27679_14_gram2_left_eq : splitChild? row27679Orientation.signs box27679_14_gram2_run0 0 0 1 7 (-130266265089610) false = box27679_14_gram2_left := by decide +kernel

private def box27679_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram2_run0 0 0 1 7 (-130266265089610) true).map Grid.toRows)
private def box27679_14_gram2_right : Option (Grid 12) := box27679_14_gram2_rightRows.map Grid.ofRows
private theorem box27679_14_gram2_right_eq : splitChild? row27679Orientation.signs box27679_14_gram2_run0 0 0 1 7 (-130266265089610) true = box27679_14_gram2_right := by decide +kernel

private def box27679_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram2_left.bind (run row27679Orientation.signs 4 0x5172526332717541))).map Grid.toRows)
private def box27679_14_gram3_run0 : Option (Grid 12) := box27679_14_gram3_run0Rows.map Grid.ofRows
private theorem box27679_14_gram3_run0_eq : (box27679_14_gram2_left.bind (run row27679Orientation.signs 4 0x5172526332717541)) = box27679_14_gram3_run0 := by decide +kernel

private theorem box27679_14_gram3_run : box27679_14_gram2_left.bind (run row27679Orientation.signs 4 0x5172526332717541) = box27679_14_gram3_run0 :=
  box27679_14_gram3_run0_eq

def box27679_14_gram3 : Tree 12 := .close 4 0x5172526332717541
private theorem box27679_14_gram3_checked : box27679_14_gram3.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box27679_14_gram3_run (by decide +kernel)

private theorem box27679_14_gram4_run : box27679_14_gram2_right.bind (run row27679Orientation.signs 0 0x0) = box27679_14_gram2_right :=
  run_from_zero row27679Orientation.signs 0 box27679_14_gram2_right

private def box27679_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram2_right 0 0 3 4 (98777405336205) false).map Grid.toRows)
private def box27679_14_gram4_left : Option (Grid 12) := box27679_14_gram4_leftRows.map Grid.ofRows
private theorem box27679_14_gram4_left_eq : splitChild? row27679Orientation.signs box27679_14_gram2_right 0 0 3 4 (98777405336205) false = box27679_14_gram4_left := by decide +kernel

private def box27679_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram2_right 0 0 3 4 (98777405336205) true).map Grid.toRows)
private def box27679_14_gram4_right : Option (Grid 12) := box27679_14_gram4_rightRows.map Grid.ofRows
private theorem box27679_14_gram4_right_eq : splitChild? row27679Orientation.signs box27679_14_gram2_right 0 0 3 4 (98777405336205) true = box27679_14_gram4_right := by decide +kernel

private def box27679_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram4_left.bind (run row27679Orientation.signs 2 0x10959143))).map Grid.toRows)
private def box27679_14_gram5_run0 : Option (Grid 12) := box27679_14_gram5_run0Rows.map Grid.ofRows
private theorem box27679_14_gram5_run0_eq : (box27679_14_gram4_left.bind (run row27679Orientation.signs 2 0x10959143)) = box27679_14_gram5_run0 := by decide +kernel

private theorem box27679_14_gram5_run : box27679_14_gram4_left.bind (run row27679Orientation.signs 2 0x10959143) = box27679_14_gram5_run0 :=
  box27679_14_gram5_run0_eq

def box27679_14_gram5 : Tree 12 := .close 2 0x10959143
private theorem box27679_14_gram5_checked : box27679_14_gram5.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box27679_14_gram5_run (by decide +kernel)

private def box27679_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram4_right.bind (run row27679Orientation.signs 1 0x6493))).map Grid.toRows)
private def box27679_14_gram6_run0 : Option (Grid 12) := box27679_14_gram6_run0Rows.map Grid.ofRows
private theorem box27679_14_gram6_run0_eq : (box27679_14_gram4_right.bind (run row27679Orientation.signs 1 0x6493)) = box27679_14_gram6_run0 := by decide +kernel

private theorem box27679_14_gram6_run : box27679_14_gram4_right.bind (run row27679Orientation.signs 1 0x6493) = box27679_14_gram6_run0 :=
  box27679_14_gram6_run0_eq

private def box27679_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram6_run0 0 0 1 7 (-113351614617794) false).map Grid.toRows)
private def box27679_14_gram6_left : Option (Grid 12) := box27679_14_gram6_leftRows.map Grid.ofRows
private theorem box27679_14_gram6_left_eq : splitChild? row27679Orientation.signs box27679_14_gram6_run0 0 0 1 7 (-113351614617794) false = box27679_14_gram6_left := by decide +kernel

private def box27679_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram6_run0 0 0 1 7 (-113351614617794) true).map Grid.toRows)
private def box27679_14_gram6_right : Option (Grid 12) := box27679_14_gram6_rightRows.map Grid.ofRows
private theorem box27679_14_gram6_right_eq : splitChild? row27679Orientation.signs box27679_14_gram6_run0 0 0 1 7 (-113351614617794) true = box27679_14_gram6_right := by decide +kernel

private def box27679_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram6_left.bind (run row27679Orientation.signs 26 0xa3b85471a821a175b3647563534121303210a1725471213032107563534121303210547121307563534154718271327175417341))).map Grid.toRows)
private def box27679_14_gram7_run0 : Option (Grid 12) := box27679_14_gram7_run0Rows.map Grid.ofRows
private theorem box27679_14_gram7_run0_eq : (box27679_14_gram6_left.bind (run row27679Orientation.signs 26 0xa3b85471a821a175b3647563534121303210a1725471213032107563534121303210547121307563534154718271327175417341)) = box27679_14_gram7_run0 := by decide +kernel

private theorem box27679_14_gram7_run : box27679_14_gram6_left.bind (run row27679Orientation.signs 26 0xa3b85471a821a175b3647563534121303210a1725471213032107563534121303210547121307563534154718271327175417341) = box27679_14_gram7_run0 :=
  box27679_14_gram7_run0_eq

private def box27679_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram7_run0 0 0 3 4 (112682221282969) false).map Grid.toRows)
private def box27679_14_gram7_left : Option (Grid 12) := box27679_14_gram7_leftRows.map Grid.ofRows
private theorem box27679_14_gram7_left_eq : splitChild? row27679Orientation.signs box27679_14_gram7_run0 0 0 3 4 (112682221282969) false = box27679_14_gram7_left := by decide +kernel

private def box27679_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram7_run0 0 0 3 4 (112682221282969) true).map Grid.toRows)
private def box27679_14_gram7_right : Option (Grid 12) := box27679_14_gram7_rightRows.map Grid.ofRows
private theorem box27679_14_gram7_right_eq : splitChild? row27679Orientation.signs box27679_14_gram7_run0 0 0 3 4 (112682221282969) true = box27679_14_gram7_right := by decide +kernel

private def box27679_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram7_left.bind (run row27679Orientation.signs 11 0x53a7a38773a5a375a3547563a4717541734153415431))).map Grid.toRows)
private def box27679_14_gram8_run0 : Option (Grid 12) := box27679_14_gram8_run0Rows.map Grid.ofRows
private theorem box27679_14_gram8_run0_eq : (box27679_14_gram7_left.bind (run row27679Orientation.signs 11 0x53a7a38773a5a375a3547563a4717541734153415431)) = box27679_14_gram8_run0 := by decide +kernel

private theorem box27679_14_gram8_run : box27679_14_gram7_left.bind (run row27679Orientation.signs 11 0x53a7a38773a5a375a3547563a4717541734153415431) = box27679_14_gram8_run0 :=
  box27679_14_gram8_run0_eq

def box27679_14_gram8 : Tree 12 := .close 11 0x53a7a38773a5a375a3547563a4717541734153415431
private theorem box27679_14_gram8_checked : box27679_14_gram8.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box27679_14_gram8_run (by decide +kernel)

private def box27679_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram7_right.bind (run row27679Orientation.signs 8 0x53a7a38773a575a3a387a354a4717341))).map Grid.toRows)
private def box27679_14_gram9_run0 : Option (Grid 12) := box27679_14_gram9_run0Rows.map Grid.ofRows
private theorem box27679_14_gram9_run0_eq : (box27679_14_gram7_right.bind (run row27679Orientation.signs 8 0x53a7a38773a575a3a387a354a4717341)) = box27679_14_gram9_run0 := by decide +kernel

private theorem box27679_14_gram9_run : box27679_14_gram7_right.bind (run row27679Orientation.signs 8 0x53a7a38773a575a3a387a354a4717341) = box27679_14_gram9_run0 :=
  box27679_14_gram9_run0_eq

def box27679_14_gram9 : Tree 12 := .close 8 0x53a7a38773a575a3a387a354a4717341
private theorem box27679_14_gram9_checked : box27679_14_gram9.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram7_right = true :=
  Tree.checkToFrom_close_eq box27679_14_gram9_run (by decide +kernel)

def box27679_14_gram7 : Tree 12 := .split 26 0xa3b85471a821a175b3647563534121303210a1725471213032107563534121303210547121307563534154718271327175417341 3 4 (112682221282969) box27679_14_gram8 box27679_14_gram9
private theorem box27679_14_gram7_checked : box27679_14_gram7.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box27679_14_gram7_run box27679_14_gram7_left_eq box27679_14_gram7_right_eq box27679_14_gram8_checked box27679_14_gram9_checked

private theorem box27679_14_gram10_run : box27679_14_gram6_right.bind (run row27679Orientation.signs 0 0x0) = box27679_14_gram6_right :=
  run_from_zero row27679Orientation.signs 0 box27679_14_gram6_right

private def box27679_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram6_right 0 0 3 4 (112682221282969) false).map Grid.toRows)
private def box27679_14_gram10_left : Option (Grid 12) := box27679_14_gram10_leftRows.map Grid.ofRows
private theorem box27679_14_gram10_left_eq : splitChild? row27679Orientation.signs box27679_14_gram6_right 0 0 3 4 (112682221282969) false = box27679_14_gram10_left := by decide +kernel

private def box27679_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram6_right 0 0 3 4 (112682221282969) true).map Grid.toRows)
private def box27679_14_gram10_right : Option (Grid 12) := box27679_14_gram10_rightRows.map Grid.ofRows
private theorem box27679_14_gram10_right_eq : splitChild? row27679Orientation.signs box27679_14_gram6_right 0 0 3 4 (112682221282969) true = box27679_14_gram10_right := by decide +kernel

private def box27679_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram10_left.bind (run row27679Orientation.signs 32 0x75838543758154818471736185a781a76197a175a85481937563765398438543a471547197415341a82198408540213085a7a175756391438043547132717541734154314031))).map Grid.toRows)
private def box27679_14_gram11_run0 : Option (Grid 12) := box27679_14_gram11_run0Rows.map Grid.ofRows
private theorem box27679_14_gram11_run0_eq : (box27679_14_gram10_left.bind (run row27679Orientation.signs 32 0x75838543758154818471736185a781a76197a175a85481937563765398438543a471547197415341a82198408540213085a7a175756391438043547132717541734154314031)) = box27679_14_gram11_run0 := by decide +kernel

private def box27679_14_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram11_run0.bind (run row27679Orientation.signs 3 0x758385437581))).map Grid.toRows)
private def box27679_14_gram11_run32 : Option (Grid 12) := box27679_14_gram11_run32Rows.map Grid.ofRows
private theorem box27679_14_gram11_run32_eq : (box27679_14_gram11_run0.bind (run row27679Orientation.signs 3 0x758385437581)) = box27679_14_gram11_run32 := by decide +kernel

private theorem box27679_14_gram11_run : box27679_14_gram10_left.bind (run row27679Orientation.signs 35 0x75838543758154818471736185a781a76197a175a85481937563765398438543a471547197415341a82198408540213085a7a175756391438043547132717541734154314031) = box27679_14_gram11_run32 :=
  run_from_eq row27679Orientation.signs 32 3 0x75838543758154818471736185a781a76197a175a85481937563765398438543a471547197415341a82198408540213085a7a175756391438043547132717541734154314031 box27679_14_gram11_run0_eq (box27679_14_gram11_run32_eq)

def box27679_14_gram11 : Tree 12 := .close 35 0x75838543758154818471736185a781a76197a175a85481937563765398438543a471547197415341a82198408540213085a7a175756391438043547132717541734154314031
private theorem box27679_14_gram11_checked : box27679_14_gram11.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box27679_14_gram11_run (by decide +kernel)

private def box27679_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram10_right.bind (run row27679Orientation.signs 20 0xa8212130321021303210a1757563534121303210a397547197402130756390433271734170414031))).map Grid.toRows)
private def box27679_14_gram12_run0 : Option (Grid 12) := box27679_14_gram12_run0Rows.map Grid.ofRows
private theorem box27679_14_gram12_run0_eq : (box27679_14_gram10_right.bind (run row27679Orientation.signs 20 0xa8212130321021303210a1757563534121303210a397547197402130756390433271734170414031)) = box27679_14_gram12_run0 := by decide +kernel

private theorem box27679_14_gram12_run : box27679_14_gram10_right.bind (run row27679Orientation.signs 20 0xa8212130321021303210a1757563534121303210a397547197402130756390433271734170414031) = box27679_14_gram12_run0 :=
  box27679_14_gram12_run0_eq

private def box27679_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram12_run0 0 0 1 7 (-104894289381886) false).map Grid.toRows)
private def box27679_14_gram12_left : Option (Grid 12) := box27679_14_gram12_leftRows.map Grid.ofRows
private theorem box27679_14_gram12_left_eq : splitChild? row27679Orientation.signs box27679_14_gram12_run0 0 0 1 7 (-104894289381886) false = box27679_14_gram12_left := by decide +kernel

private def box27679_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram12_run0 0 0 1 7 (-104894289381886) true).map Grid.toRows)
private def box27679_14_gram12_right : Option (Grid 12) := box27679_14_gram12_rightRows.map Grid.ofRows
private theorem box27679_14_gram12_right_eq : splitChild? row27679Orientation.signs box27679_14_gram12_run0 0 0 1 7 (-104894289381886) true = box27679_14_gram12_right := by decide +kernel

private def box27679_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram12_left.bind (run row27679Orientation.signs 16 0x53a7a38773a5a37575a35341a821a3212130a387a17582735471327175417341))).map Grid.toRows)
private def box27679_14_gram13_run0 : Option (Grid 12) := box27679_14_gram13_run0Rows.map Grid.ofRows
private theorem box27679_14_gram13_run0_eq : (box27679_14_gram12_left.bind (run row27679Orientation.signs 16 0x53a7a38773a5a37575a35341a821a3212130a387a17582735471327175417341)) = box27679_14_gram13_run0 := by decide +kernel

private theorem box27679_14_gram13_run : box27679_14_gram12_left.bind (run row27679Orientation.signs 16 0x53a7a38773a5a37575a35341a821a3212130a387a17582735471327175417341) = box27679_14_gram13_run0 :=
  box27679_14_gram13_run0_eq

def box27679_14_gram13 : Tree 12 := .close 16 0x53a7a38773a5a37575a35341a821a3212130a387a17582735471327175417341
private theorem box27679_14_gram13_checked : box27679_14_gram13.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box27679_14_gram13_run (by decide +kernel)

private def box27679_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram12_right.bind (run row27679Orientation.signs 20 0x31a7a38773a5a375a17575a3a821a321a387a17575a3a821a3212130a387a1758273756332717341))).map Grid.toRows)
private def box27679_14_gram14_run0 : Option (Grid 12) := box27679_14_gram14_run0Rows.map Grid.ofRows
private theorem box27679_14_gram14_run0_eq : (box27679_14_gram12_right.bind (run row27679Orientation.signs 20 0x31a7a38773a5a375a17575a3a821a321a387a17575a3a821a3212130a387a1758273756332717341)) = box27679_14_gram14_run0 := by decide +kernel

private theorem box27679_14_gram14_run : box27679_14_gram12_right.bind (run row27679Orientation.signs 20 0x31a7a38773a5a375a17575a3a821a321a387a17575a3a821a3212130a387a1758273756332717341) = box27679_14_gram14_run0 :=
  box27679_14_gram14_run0_eq

def box27679_14_gram14 : Tree 12 := .close 20 0x31a7a38773a5a375a17575a3a821a321a387a17575a3a821a3212130a387a1758273756332717341
private theorem box27679_14_gram14_checked : box27679_14_gram14.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram12_right = true :=
  Tree.checkToFrom_close_eq box27679_14_gram14_run (by decide +kernel)

def box27679_14_gram12 : Tree 12 := .split 20 0xa8212130321021303210a1757563534121303210a397547197402130756390433271734170414031 1 7 (-104894289381886) box27679_14_gram13 box27679_14_gram14
private theorem box27679_14_gram12_checked : box27679_14_gram12.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box27679_14_gram12_run box27679_14_gram12_left_eq box27679_14_gram12_right_eq box27679_14_gram13_checked box27679_14_gram14_checked

def box27679_14_gram10 : Tree 12 := .split 0 0x0 3 4 (112682221282969) box27679_14_gram11 box27679_14_gram12
private theorem box27679_14_gram10_checked : box27679_14_gram10.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box27679_14_gram10_run box27679_14_gram10_left_eq box27679_14_gram10_right_eq box27679_14_gram11_checked box27679_14_gram12_checked

def box27679_14_gram6 : Tree 12 := .split 1 0x6493 1 7 (-113351614617794) box27679_14_gram7 box27679_14_gram10
private theorem box27679_14_gram6_checked : box27679_14_gram6.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box27679_14_gram6_run box27679_14_gram6_left_eq box27679_14_gram6_right_eq box27679_14_gram7_checked box27679_14_gram10_checked

def box27679_14_gram4 : Tree 12 := .split 0 0x0 3 4 (98777405336205) box27679_14_gram5 box27679_14_gram6
private theorem box27679_14_gram4_checked : box27679_14_gram4.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box27679_14_gram4_run box27679_14_gram4_left_eq box27679_14_gram4_right_eq box27679_14_gram5_checked box27679_14_gram6_checked

def box27679_14_gram2 : Tree 12 := .split 2 0x82717541 1 7 (-130266265089610) box27679_14_gram3 box27679_14_gram4
theorem box27679_14_gram2_checked : box27679_14_gram2.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box27679_14_gram2_run box27679_14_gram2_left_eq box27679_14_gram2_right_eq box27679_14_gram3_checked box27679_14_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
