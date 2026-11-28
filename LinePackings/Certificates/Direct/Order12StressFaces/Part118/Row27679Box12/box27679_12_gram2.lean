module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.Bounds

/-! # Gram checks for row 27679 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram1_left.bind (run row27679Orientation.signs 2 0x82717541))).map Grid.toRows)
private def box27679_12_gram2_run0 : Option (Grid 12) := box27679_12_gram2_run0Rows.map Grid.ofRows
private theorem box27679_12_gram2_run0_eq : (box27679_12_gram1_left.bind (run row27679Orientation.signs 2 0x82717541)) = box27679_12_gram2_run0 := by decide +kernel

private theorem box27679_12_gram2_run : box27679_12_gram1_left.bind (run row27679Orientation.signs 2 0x82717541) = box27679_12_gram2_run0 :=
  box27679_12_gram2_run0_eq

private def box27679_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram2_run0 0 0 1 7 (-133108425894682) false).map Grid.toRows)
private def box27679_12_gram2_left : Option (Grid 12) := box27679_12_gram2_leftRows.map Grid.ofRows
private theorem box27679_12_gram2_left_eq : splitChild? row27679Orientation.signs box27679_12_gram2_run0 0 0 1 7 (-133108425894682) false = box27679_12_gram2_left := by decide +kernel

private def box27679_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram2_run0 0 0 1 7 (-133108425894682) true).map Grid.toRows)
private def box27679_12_gram2_right : Option (Grid 12) := box27679_12_gram2_rightRows.map Grid.ofRows
private theorem box27679_12_gram2_right_eq : splitChild? row27679Orientation.signs box27679_12_gram2_run0 0 0 1 7 (-133108425894682) true = box27679_12_gram2_right := by decide +kernel

private def box27679_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram2_left.bind (run row27679Orientation.signs 10 0x2075526353212130321021735263327173517541))).map Grid.toRows)
private def box27679_12_gram3_run0 : Option (Grid 12) := box27679_12_gram3_run0Rows.map Grid.ofRows
private theorem box27679_12_gram3_run0_eq : (box27679_12_gram2_left.bind (run row27679Orientation.signs 10 0x2075526353212130321021735263327173517541)) = box27679_12_gram3_run0 := by decide +kernel

private theorem box27679_12_gram3_run : box27679_12_gram2_left.bind (run row27679Orientation.signs 10 0x2075526353212130321021735263327173517541) = box27679_12_gram3_run0 :=
  box27679_12_gram3_run0_eq

def box27679_12_gram3 : Tree 12 := .close 10 0x2075526353212130321021735263327173517541
private theorem box27679_12_gram3_checked : box27679_12_gram3.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box27679_12_gram3_run (by decide +kernel)

private theorem box27679_12_gram4_run : box27679_12_gram2_right.bind (run row27679Orientation.signs 0 0x0) = box27679_12_gram2_right :=
  run_from_zero row27679Orientation.signs 0 box27679_12_gram2_right

private def box27679_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram2_right 0 0 3 4 (95236161904549) false).map Grid.toRows)
private def box27679_12_gram4_left : Option (Grid 12) := box27679_12_gram4_leftRows.map Grid.ofRows
private theorem box27679_12_gram4_left_eq : splitChild? row27679Orientation.signs box27679_12_gram2_right 0 0 3 4 (95236161904549) false = box27679_12_gram4_left := by decide +kernel

private def box27679_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram2_right 0 0 3 4 (95236161904549) true).map Grid.toRows)
private def box27679_12_gram4_right : Option (Grid 12) := box27679_12_gram4_rightRows.map Grid.ofRows
private theorem box27679_12_gram4_right_eq : splitChild? row27679Orientation.signs box27679_12_gram2_right 0 0 3 4 (95236161904549) true = box27679_12_gram4_right := by decide +kernel

private def box27679_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram4_left.bind (run row27679Orientation.signs 3 0x419591435431))).map Grid.toRows)
private def box27679_12_gram5_run0 : Option (Grid 12) := box27679_12_gram5_run0Rows.map Grid.ofRows
private theorem box27679_12_gram5_run0_eq : (box27679_12_gram4_left.bind (run row27679Orientation.signs 3 0x419591435431)) = box27679_12_gram5_run0 := by decide +kernel

private theorem box27679_12_gram5_run : box27679_12_gram4_left.bind (run row27679Orientation.signs 3 0x419591435431) = box27679_12_gram5_run0 :=
  box27679_12_gram5_run0_eq

def box27679_12_gram5 : Tree 12 := .close 3 0x419591435431
private theorem box27679_12_gram5_checked : box27679_12_gram5.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box27679_12_gram5_run (by decide +kernel)

private theorem box27679_12_gram6_run : box27679_12_gram4_right.bind (run row27679Orientation.signs 0 0x0) = box27679_12_gram4_right :=
  run_from_zero row27679Orientation.signs 0 box27679_12_gram4_right

private def box27679_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram4_right 0 0 1 7 (-115355048492978) false).map Grid.toRows)
private def box27679_12_gram6_left : Option (Grid 12) := box27679_12_gram6_leftRows.map Grid.ofRows
private theorem box27679_12_gram6_left_eq : splitChild? row27679Orientation.signs box27679_12_gram4_right 0 0 1 7 (-115355048492978) false = box27679_12_gram6_left := by decide +kernel

private def box27679_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram4_right 0 0 1 7 (-115355048492978) true).map Grid.toRows)
private def box27679_12_gram6_right : Option (Grid 12) := box27679_12_gram6_rightRows.map Grid.ofRows
private theorem box27679_12_gram6_right_eq : splitChild? row27679Orientation.signs box27679_12_gram4_right 0 0 1 7 (-115355048492978) true = box27679_12_gram6_right := by decide +kernel

private def box27679_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram6_left.bind (run row27679Orientation.signs 32 0xa3b885a7a175b364756354715341a821a175756354715341213032107563a1725471534121303210756354715341213032102173756354718271327175417341))).map Grid.toRows)
private def box27679_12_gram7_run0 : Option (Grid 12) := box27679_12_gram7_run0Rows.map Grid.ofRows
private theorem box27679_12_gram7_run0_eq : (box27679_12_gram6_left.bind (run row27679Orientation.signs 32 0xa3b885a7a175b364756354715341a821a175756354715341213032107563a1725471534121303210756354715341213032102173756354718271327175417341)) = box27679_12_gram7_run0 := by decide +kernel

private theorem box27679_12_gram7_run : box27679_12_gram6_left.bind (run row27679Orientation.signs 32 0xa3b885a7a175b364756354715341a821a175756354715341213032107563a1725471534121303210756354715341213032102173756354718271327175417341) = box27679_12_gram7_run0 :=
  box27679_12_gram7_run0_eq

private def box27679_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram7_run0 0 0 3 4 (110998714687294) false).map Grid.toRows)
private def box27679_12_gram7_left : Option (Grid 12) := box27679_12_gram7_leftRows.map Grid.ofRows
private theorem box27679_12_gram7_left_eq : splitChild? row27679Orientation.signs box27679_12_gram7_run0 0 0 3 4 (110998714687294) false = box27679_12_gram7_left := by decide +kernel

private def box27679_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram7_run0 0 0 3 4 (110998714687294) true).map Grid.toRows)
private def box27679_12_gram7_right : Option (Grid 12) := box27679_12_gram7_rightRows.map Grid.ofRows
private theorem box27679_12_gram7_right_eq : splitChild? row27679Orientation.signs box27679_12_gram7_run0 0 0 3 4 (110998714687294) true = box27679_12_gram7_right := by decide +kernel

private def box27679_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram7_left.bind (run row27679Orientation.signs 10 0x53a7a3877385a3548543a4717541734153415431))).map Grid.toRows)
private def box27679_12_gram8_run0 : Option (Grid 12) := box27679_12_gram8_run0Rows.map Grid.ofRows
private theorem box27679_12_gram8_run0_eq : (box27679_12_gram7_left.bind (run row27679Orientation.signs 10 0x53a7a3877385a3548543a4717541734153415431)) = box27679_12_gram8_run0 := by decide +kernel

private theorem box27679_12_gram8_run : box27679_12_gram7_left.bind (run row27679Orientation.signs 10 0x53a7a3877385a3548543a4717541734153415431) = box27679_12_gram8_run0 :=
  box27679_12_gram8_run0_eq

def box27679_12_gram8 : Tree 12 := .close 10 0x53a7a3877385a3548543a4717541734153415431
private theorem box27679_12_gram8_checked : box27679_12_gram8.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box27679_12_gram8_run (by decide +kernel)

private def box27679_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram7_right.bind (run row27679Orientation.signs 10 0xa38773a5a37575a3a387a354a471547173415341))).map Grid.toRows)
private def box27679_12_gram9_run0 : Option (Grid 12) := box27679_12_gram9_run0Rows.map Grid.ofRows
private theorem box27679_12_gram9_run0_eq : (box27679_12_gram7_right.bind (run row27679Orientation.signs 10 0xa38773a5a37575a3a387a354a471547173415341)) = box27679_12_gram9_run0 := by decide +kernel

private theorem box27679_12_gram9_run : box27679_12_gram7_right.bind (run row27679Orientation.signs 10 0xa38773a5a37575a3a387a354a471547173415341) = box27679_12_gram9_run0 :=
  box27679_12_gram9_run0_eq

def box27679_12_gram9 : Tree 12 := .close 10 0xa38773a5a37575a3a387a354a471547173415341
private theorem box27679_12_gram9_checked : box27679_12_gram9.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box27679_12_gram9_run (by decide +kernel)

def box27679_12_gram7 : Tree 12 := .split 32 0xa3b885a7a175b364756354715341a821a175756354715341213032107563a1725471534121303210756354715341213032102173756354718271327175417341 3 4 (110998714687294) box27679_12_gram8 box27679_12_gram9
private theorem box27679_12_gram7_checked : box27679_12_gram7.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram7_run box27679_12_gram7_left_eq box27679_12_gram7_right_eq box27679_12_gram8_checked box27679_12_gram9_checked

private def box27679_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram6_right.bind (run row27679Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27679_12_gram10_run0 : Option (Grid 12) := box27679_12_gram10_run0Rows.map Grid.ofRows
private theorem box27679_12_gram10_run0_eq : (box27679_12_gram6_right.bind (run row27679Orientation.signs 1 0x5471)) = box27679_12_gram10_run0 := by decide +kernel

private theorem box27679_12_gram10_run : box27679_12_gram6_right.bind (run row27679Orientation.signs 1 0x5471) = box27679_12_gram10_run0 :=
  box27679_12_gram10_run0_eq

private def box27679_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram10_run0 0 0 3 4 (110998714687294) false).map Grid.toRows)
private def box27679_12_gram10_left : Option (Grid 12) := box27679_12_gram10_leftRows.map Grid.ofRows
private theorem box27679_12_gram10_left_eq : splitChild? row27679Orientation.signs box27679_12_gram10_run0 0 0 3 4 (110998714687294) false = box27679_12_gram10_left := by decide +kernel

private def box27679_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram10_run0 0 0 3 4 (110998714687294) true).map Grid.toRows)
private def box27679_12_gram10_right : Option (Grid 12) := box27679_12_gram10_rightRows.map Grid.ofRows
private theorem box27679_12_gram10_right_eq : splitChild? row27679Orientation.signs box27679_12_gram10_run0 0 0 3 4 (110998714687294) true = box27679_12_gram10_right := by decide +kernel

private def box27679_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram10_left.bind (run row27679Orientation.signs 31 0x8051803185a781a7a187a175a8548193756398438543a4715471984063b985a7a175b384b3647563b6439143804350438541754173415341643154314031))).map Grid.toRows)
private def box27679_12_gram11_run0 : Option (Grid 12) := box27679_12_gram11_run0Rows.map Grid.ofRows
private theorem box27679_12_gram11_run0_eq : (box27679_12_gram10_left.bind (run row27679Orientation.signs 31 0x8051803185a781a7a187a175a8548193756398438543a4715471984063b985a7a175b384b3647563b6439143804350438541754173415341643154314031)) = box27679_12_gram11_run0 := by decide +kernel

private theorem box27679_12_gram11_run : box27679_12_gram10_left.bind (run row27679Orientation.signs 31 0x8051803185a781a7a187a175a8548193756398438543a4715471984063b985a7a175b384b3647563b6439143804350438541754173415341643154314031) = box27679_12_gram11_run0 :=
  box27679_12_gram11_run0_eq

def box27679_12_gram11 : Tree 12 := .close 31 0x8051803185a781a7a187a175a8548193756398438543a4715471984063b985a7a175b384b3647563b6439143804350438541754173415341643154314031
private theorem box27679_12_gram11_checked : box27679_12_gram11.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box27679_12_gram11_run (by decide +kernel)

private def box27679_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram10_right.bind (run row27679Orientation.signs 17 0xa82121303210a1757563534121303210a39754719741213075639143327173415341))).map Grid.toRows)
private def box27679_12_gram12_run0 : Option (Grid 12) := box27679_12_gram12_run0Rows.map Grid.ofRows
private theorem box27679_12_gram12_run0_eq : (box27679_12_gram10_right.bind (run row27679Orientation.signs 17 0xa82121303210a1757563534121303210a39754719741213075639143327173415341)) = box27679_12_gram12_run0 := by decide +kernel

private theorem box27679_12_gram12_run : box27679_12_gram10_right.bind (run row27679Orientation.signs 17 0xa82121303210a1757563534121303210a39754719741213075639143327173415341) = box27679_12_gram12_run0 :=
  box27679_12_gram12_run0_eq

private def box27679_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram12_run0 0 0 1 7 (-106478359792126) false).map Grid.toRows)
private def box27679_12_gram12_left : Option (Grid 12) := box27679_12_gram12_leftRows.map Grid.ofRows
private theorem box27679_12_gram12_left_eq : splitChild? row27679Orientation.signs box27679_12_gram12_run0 0 0 1 7 (-106478359792126) false = box27679_12_gram12_left := by decide +kernel

private def box27679_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram12_run0 0 0 1 7 (-106478359792126) true).map Grid.toRows)
private def box27679_12_gram12_right : Option (Grid 12) := box27679_12_gram12_rightRows.map Grid.ofRows
private theorem box27679_12_gram12_right_eq : splitChild? row27679Orientation.signs box27679_12_gram12_run0 0 0 1 7 (-106478359792126) true = box27679_12_gram12_right := by decide +kernel

private def box27679_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram12_left.bind (run row27679Orientation.signs 14 0xa38773a5a37575a35341a821a3212130a387a1755471327175417341))).map Grid.toRows)
private def box27679_12_gram13_run0 : Option (Grid 12) := box27679_12_gram13_run0Rows.map Grid.ofRows
private theorem box27679_12_gram13_run0_eq : (box27679_12_gram12_left.bind (run row27679Orientation.signs 14 0xa38773a5a37575a35341a821a3212130a387a1755471327175417341)) = box27679_12_gram13_run0 := by decide +kernel

private theorem box27679_12_gram13_run : box27679_12_gram12_left.bind (run row27679Orientation.signs 14 0xa38773a5a37575a35341a821a3212130a387a1755471327175417341) = box27679_12_gram13_run0 :=
  box27679_12_gram13_run0_eq

def box27679_12_gram13 : Tree 12 := .close 14 0xa38773a5a37575a35341a821a3212130a387a1755471327175417341
private theorem box27679_12_gram13_checked : box27679_12_gram13.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box27679_12_gram13_run (by decide +kernel)

private def box27679_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram12_right.bind (run row27679Orientation.signs 23 0x71a5a174a4535471a32153a7a387a175a35475a37563a4715341a821a3212130a387a17582737563547132717341))).map Grid.toRows)
private def box27679_12_gram14_run0 : Option (Grid 12) := box27679_12_gram14_run0Rows.map Grid.ofRows
private theorem box27679_12_gram14_run0_eq : (box27679_12_gram12_right.bind (run row27679Orientation.signs 23 0x71a5a174a4535471a32153a7a387a175a35475a37563a4715341a821a3212130a387a17582737563547132717341)) = box27679_12_gram14_run0 := by decide +kernel

private theorem box27679_12_gram14_run : box27679_12_gram12_right.bind (run row27679Orientation.signs 23 0x71a5a174a4535471a32153a7a387a175a35475a37563a4715341a821a3212130a387a17582737563547132717341) = box27679_12_gram14_run0 :=
  box27679_12_gram14_run0_eq

def box27679_12_gram14 : Tree 12 := .close 23 0x71a5a174a4535471a32153a7a387a175a35475a37563a4715341a821a3212130a387a17582737563547132717341
private theorem box27679_12_gram14_checked : box27679_12_gram14.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram12_right = true :=
  Tree.checkToFrom_close_eq box27679_12_gram14_run (by decide +kernel)

def box27679_12_gram12 : Tree 12 := .split 17 0xa82121303210a1757563534121303210a39754719741213075639143327173415341 1 7 (-106478359792126) box27679_12_gram13 box27679_12_gram14
private theorem box27679_12_gram12_checked : box27679_12_gram12.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram12_run box27679_12_gram12_left_eq box27679_12_gram12_right_eq box27679_12_gram13_checked box27679_12_gram14_checked

def box27679_12_gram10 : Tree 12 := .split 1 0x5471 3 4 (110998714687294) box27679_12_gram11 box27679_12_gram12
private theorem box27679_12_gram10_checked : box27679_12_gram10.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram10_run box27679_12_gram10_left_eq box27679_12_gram10_right_eq box27679_12_gram11_checked box27679_12_gram12_checked

def box27679_12_gram6 : Tree 12 := .split 0 0x0 1 7 (-115355048492978) box27679_12_gram7 box27679_12_gram10
private theorem box27679_12_gram6_checked : box27679_12_gram6.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram6_run box27679_12_gram6_left_eq box27679_12_gram6_right_eq box27679_12_gram7_checked box27679_12_gram10_checked

def box27679_12_gram4 : Tree 12 := .split 0 0x0 3 4 (95236161904549) box27679_12_gram5 box27679_12_gram6
private theorem box27679_12_gram4_checked : box27679_12_gram4.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram4_run box27679_12_gram4_left_eq box27679_12_gram4_right_eq box27679_12_gram5_checked box27679_12_gram6_checked

def box27679_12_gram2 : Tree 12 := .split 2 0x82717541 1 7 (-133108425894682) box27679_12_gram3 box27679_12_gram4
theorem box27679_12_gram2_checked : box27679_12_gram2.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram2_run box27679_12_gram2_left_eq box27679_12_gram2_right_eq box27679_12_gram3_checked box27679_12_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
