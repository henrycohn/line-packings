module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box11.Bounds

/-! # Gram checks for row 27679 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram1_left.bind (run row27679Orientation.signs 2 0x82717541))).map Grid.toRows)
private def box27679_11_gram2_run0 : Option (Grid 12) := box27679_11_gram2_run0Rows.map Grid.ofRows
private theorem box27679_11_gram2_run0_eq : (box27679_11_gram1_left.bind (run row27679Orientation.signs 2 0x82717541)) = box27679_11_gram2_run0 := by decide +kernel

private theorem box27679_11_gram2_run : box27679_11_gram1_left.bind (run row27679Orientation.signs 2 0x82717541) = box27679_11_gram2_run0 :=
  box27679_11_gram2_run0_eq

private def box27679_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram2_run0 0 0 1 7 (-134453932253855) false).map Grid.toRows)
private def box27679_11_gram2_left : Option (Grid 12) := box27679_11_gram2_leftRows.map Grid.ofRows
private theorem box27679_11_gram2_left_eq : splitChild? row27679Orientation.signs box27679_11_gram2_run0 0 0 1 7 (-134453932253855) false = box27679_11_gram2_left := by decide +kernel

private def box27679_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram2_run0 0 0 1 7 (-134453932253855) true).map Grid.toRows)
private def box27679_11_gram2_right : Option (Grid 12) := box27679_11_gram2_rightRows.map Grid.ofRows
private theorem box27679_11_gram2_right_eq : splitChild? row27679Orientation.signs box27679_11_gram2_run0 0 0 1 7 (-134453932253855) true = box27679_11_gram2_right := by decide +kernel

private def box27679_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram2_left.bind (run row27679Orientation.signs 10 0x2075526353212130321021a7a175526332717541))).map Grid.toRows)
private def box27679_11_gram3_run0 : Option (Grid 12) := box27679_11_gram3_run0Rows.map Grid.ofRows
private theorem box27679_11_gram3_run0_eq : (box27679_11_gram2_left.bind (run row27679Orientation.signs 10 0x2075526353212130321021a7a175526332717541)) = box27679_11_gram3_run0 := by decide +kernel

private theorem box27679_11_gram3_run : box27679_11_gram2_left.bind (run row27679Orientation.signs 10 0x2075526353212130321021a7a175526332717541) = box27679_11_gram3_run0 :=
  box27679_11_gram3_run0_eq

def box27679_11_gram3 : Tree 12 := .close 10 0x2075526353212130321021a7a175526332717541
private theorem box27679_11_gram3_checked : box27679_11_gram3.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram3_run (by decide +kernel)

private theorem box27679_11_gram4_run : box27679_11_gram2_right.bind (run row27679Orientation.signs 0 0x0) = box27679_11_gram2_right :=
  run_from_zero row27679Orientation.signs 0 box27679_11_gram2_right

private def box27679_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram2_right 0 0 3 4 (93404876527667) false).map Grid.toRows)
private def box27679_11_gram4_left : Option (Grid 12) := box27679_11_gram4_leftRows.map Grid.ofRows
private theorem box27679_11_gram4_left_eq : splitChild? row27679Orientation.signs box27679_11_gram2_right 0 0 3 4 (93404876527667) false = box27679_11_gram4_left := by decide +kernel

private def box27679_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram2_right 0 0 3 4 (93404876527667) true).map Grid.toRows)
private def box27679_11_gram4_right : Option (Grid 12) := box27679_11_gram4_rightRows.map Grid.ofRows
private theorem box27679_11_gram4_right_eq : splitChild? row27679Orientation.signs box27679_11_gram2_right 0 0 3 4 (93404876527667) true = box27679_11_gram4_right := by decide +kernel

private def box27679_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram4_left.bind (run row27679Orientation.signs 3 0x419591435431))).map Grid.toRows)
private def box27679_11_gram5_run0 : Option (Grid 12) := box27679_11_gram5_run0Rows.map Grid.ofRows
private theorem box27679_11_gram5_run0_eq : (box27679_11_gram4_left.bind (run row27679Orientation.signs 3 0x419591435431)) = box27679_11_gram5_run0 := by decide +kernel

private theorem box27679_11_gram5_run : box27679_11_gram4_left.bind (run row27679Orientation.signs 3 0x419591435431) = box27679_11_gram5_run0 :=
  box27679_11_gram5_run0_eq

def box27679_11_gram5 : Tree 12 := .close 3 0x419591435431
private theorem box27679_11_gram5_checked : box27679_11_gram5.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram5_run (by decide +kernel)

private def box27679_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram4_right.bind (run row27679Orientation.signs 1 0x9143))).map Grid.toRows)
private def box27679_11_gram6_run0 : Option (Grid 12) := box27679_11_gram6_run0Rows.map Grid.ofRows
private theorem box27679_11_gram6_run0_eq : (box27679_11_gram4_right.bind (run row27679Orientation.signs 1 0x9143)) = box27679_11_gram6_run0 := by decide +kernel

private theorem box27679_11_gram6_run : box27679_11_gram4_right.bind (run row27679Orientation.signs 1 0x9143) = box27679_11_gram6_run0 :=
  box27679_11_gram6_run0_eq

private def box27679_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram6_run0 0 0 1 7 (-116294271945729) false).map Grid.toRows)
private def box27679_11_gram6_left : Option (Grid 12) := box27679_11_gram6_leftRows.map Grid.ofRows
private theorem box27679_11_gram6_left_eq : splitChild? row27679Orientation.signs box27679_11_gram6_run0 0 0 1 7 (-116294271945729) false = box27679_11_gram6_left := by decide +kernel

private def box27679_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram6_run0 0 0 1 7 (-116294271945729) true).map Grid.toRows)
private def box27679_11_gram6_right : Option (Grid 12) := box27679_11_gram6_rightRows.map Grid.ofRows
private theorem box27679_11_gram6_right_eq : splitChild? row27679Orientation.signs box27679_11_gram6_run0 0 0 1 7 (-116294271945729) true = box27679_11_gram6_right := by decide +kernel

private def box27679_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram6_left.bind (run row27679Orientation.signs 15 0x85a7756353415471a8212130321021a7a397a17582713271974175417341))).map Grid.toRows)
private def box27679_11_gram7_run0 : Option (Grid 12) := box27679_11_gram7_run0Rows.map Grid.ofRows
private theorem box27679_11_gram7_run0_eq : (box27679_11_gram6_left.bind (run row27679Orientation.signs 15 0x85a7756353415471a8212130321021a7a397a17582713271974175417341)) = box27679_11_gram7_run0 := by decide +kernel

private theorem box27679_11_gram7_run : box27679_11_gram6_left.bind (run row27679Orientation.signs 15 0x85a7756353415471a8212130321021a7a397a17582713271974175417341) = box27679_11_gram7_run0 :=
  box27679_11_gram7_run0_eq

private def box27679_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram7_run0 0 0 3 4 (110122555945174) false).map Grid.toRows)
private def box27679_11_gram7_left : Option (Grid 12) := box27679_11_gram7_leftRows.map Grid.ofRows
private theorem box27679_11_gram7_left_eq : splitChild? row27679Orientation.signs box27679_11_gram7_run0 0 0 3 4 (110122555945174) false = box27679_11_gram7_left := by decide +kernel

private def box27679_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram7_run0 0 0 3 4 (110122555945174) true).map Grid.toRows)
private def box27679_11_gram7_right : Option (Grid 12) := box27679_11_gram7_rightRows.map Grid.ofRows
private theorem box27679_11_gram7_right_eq : splitChild? row27679Orientation.signs box27679_11_gram7_run0 0 0 3 4 (110122555945174) true = box27679_11_gram7_right := by decide +kernel

private def box27679_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram7_left.bind (run row27679Orientation.signs 10 0xb4a5a485a475b584548385435471854175415431))).map Grid.toRows)
private def box27679_11_gram8_run0 : Option (Grid 12) := box27679_11_gram8_run0Rows.map Grid.ofRows
private theorem box27679_11_gram8_run0_eq : (box27679_11_gram7_left.bind (run row27679Orientation.signs 10 0xb4a5a485a475b584548385435471854175415431)) = box27679_11_gram8_run0 := by decide +kernel

private theorem box27679_11_gram8_run : box27679_11_gram7_left.bind (run row27679Orientation.signs 10 0xb4a5a485a475b584548385435471854175415431) = box27679_11_gram8_run0 :=
  box27679_11_gram8_run0_eq

def box27679_11_gram8 : Tree 12 := .close 10 0xb4a5a485a475b584548385435471854175415431
private theorem box27679_11_gram8_checked : box27679_11_gram8.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram8_run (by decide +kernel)

private def box27679_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram7_right.bind (run row27679Orientation.signs 10 0x71a5a174a45353a7a387a3547563a47154717341))).map Grid.toRows)
private def box27679_11_gram9_run0 : Option (Grid 12) := box27679_11_gram9_run0Rows.map Grid.ofRows
private theorem box27679_11_gram9_run0_eq : (box27679_11_gram7_right.bind (run row27679Orientation.signs 10 0x71a5a174a45353a7a387a3547563a47154717341)) = box27679_11_gram9_run0 := by decide +kernel

private theorem box27679_11_gram9_run : box27679_11_gram7_right.bind (run row27679Orientation.signs 10 0x71a5a174a45353a7a387a3547563a47154717341) = box27679_11_gram9_run0 :=
  box27679_11_gram9_run0_eq

def box27679_11_gram9 : Tree 12 := .close 10 0x71a5a174a45353a7a387a3547563a47154717341
private theorem box27679_11_gram9_checked : box27679_11_gram9.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box27679_11_gram9_run (by decide +kernel)

def box27679_11_gram7 : Tree 12 := .split 15 0x85a7756353415471a8212130321021a7a397a17582713271974175417341 3 4 (110122555945174) box27679_11_gram8 box27679_11_gram9
private theorem box27679_11_gram7_checked : box27679_11_gram7.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box27679_11_gram7_run box27679_11_gram7_left_eq box27679_11_gram7_right_eq box27679_11_gram8_checked box27679_11_gram9_checked

private theorem box27679_11_gram10_run : box27679_11_gram6_right.bind (run row27679Orientation.signs 0 0x0) = box27679_11_gram6_right :=
  run_from_zero row27679Orientation.signs 0 box27679_11_gram6_right

private def box27679_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram6_right 0 0 3 4 (110122555945174) false).map Grid.toRows)
private def box27679_11_gram10_left : Option (Grid 12) := box27679_11_gram10_leftRows.map Grid.ofRows
private theorem box27679_11_gram10_left_eq : splitChild? row27679Orientation.signs box27679_11_gram6_right 0 0 3 4 (110122555945174) false = box27679_11_gram10_left := by decide +kernel

private def box27679_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram6_right 0 0 3 4 (110122555945174) true).map Grid.toRows)
private def box27679_11_gram10_right : Option (Grid 12) := box27679_11_gram10_rightRows.map Grid.ofRows
private theorem box27679_11_gram10_right_eq : splitChild? row27679Orientation.signs box27679_11_gram6_right 0 0 3 4 (110122555945174) true = box27679_11_gram10_right := by decide +kernel

private def box27679_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram10_left.bind (run row27679Orientation.signs 26 0x8051803185a781a7a175a8548193756398438543a4715341a8219840213085a7a175804350435471327185417541734154314031))).map Grid.toRows)
private def box27679_11_gram11_run0 : Option (Grid 12) := box27679_11_gram11_run0Rows.map Grid.ofRows
private theorem box27679_11_gram11_run0_eq : (box27679_11_gram10_left.bind (run row27679Orientation.signs 26 0x8051803185a781a7a175a8548193756398438543a4715341a8219840213085a7a175804350435471327185417541734154314031)) = box27679_11_gram11_run0 := by decide +kernel

private theorem box27679_11_gram11_run : box27679_11_gram10_left.bind (run row27679Orientation.signs 26 0x8051803185a781a7a175a8548193756398438543a4715341a8219840213085a7a175804350435471327185417541734154314031) = box27679_11_gram11_run0 :=
  box27679_11_gram11_run0_eq

def box27679_11_gram11 : Tree 12 := .close 26 0x8051803185a781a7a175a8548193756398438543a4715341a8219840213085a7a175804350435471327185417541734154314031
private theorem box27679_11_gram11_checked : box27679_11_gram11.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram11_run (by decide +kernel)

private def box27679_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram10_right.bind (run row27679Orientation.signs 18 0xa3875471a8213210a175756353412130321021303210a397547197412130756332717341))).map Grid.toRows)
private def box27679_11_gram12_run0 : Option (Grid 12) := box27679_11_gram12_run0Rows.map Grid.ofRows
private theorem box27679_11_gram12_run0_eq : (box27679_11_gram10_right.bind (run row27679Orientation.signs 18 0xa3875471a8213210a175756353412130321021303210a397547197412130756332717341)) = box27679_11_gram12_run0 := by decide +kernel

private theorem box27679_11_gram12_run : box27679_11_gram10_right.bind (run row27679Orientation.signs 18 0xa3875471a8213210a175756353412130321021303210a397547197412130756332717341) = box27679_11_gram12_run0 :=
  box27679_11_gram12_run0_eq

private def box27679_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram12_run0 0 0 1 7 (-107214441791666) false).map Grid.toRows)
private def box27679_11_gram12_left : Option (Grid 12) := box27679_11_gram12_leftRows.map Grid.ofRows
private theorem box27679_11_gram12_left_eq : splitChild? row27679Orientation.signs box27679_11_gram12_run0 0 0 1 7 (-107214441791666) false = box27679_11_gram12_left := by decide +kernel

private def box27679_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram12_run0 0 0 1 7 (-107214441791666) true).map Grid.toRows)
private def box27679_11_gram12_right : Option (Grid 12) := box27679_11_gram12_rightRows.map Grid.ofRows
private theorem box27679_11_gram12_right_eq : splitChild? row27679Orientation.signs box27679_11_gram12_run0 0 0 1 7 (-107214441791666) true = box27679_11_gram12_right := by decide +kernel

private def box27679_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram12_left.bind (run row27679Orientation.signs 12 0xa38773a5a37575a3a821a3212130a387a175327175417341))).map Grid.toRows)
private def box27679_11_gram13_run0 : Option (Grid 12) := box27679_11_gram13_run0Rows.map Grid.ofRows
private theorem box27679_11_gram13_run0_eq : (box27679_11_gram12_left.bind (run row27679Orientation.signs 12 0xa38773a5a37575a3a821a3212130a387a175327175417341)) = box27679_11_gram13_run0 := by decide +kernel

private theorem box27679_11_gram13_run : box27679_11_gram12_left.bind (run row27679Orientation.signs 12 0xa38773a5a37575a3a821a3212130a387a175327175417341) = box27679_11_gram13_run0 :=
  box27679_11_gram13_run0_eq

def box27679_11_gram13 : Tree 12 := .close 12 0xa38773a5a37575a3a821a3212130a387a175327175417341
private theorem box27679_11_gram13_checked : box27679_11_gram13.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram13_run (by decide +kernel)

private def box27679_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram12_right.bind (run row27679Orientation.signs 21 0x71a5a174a453547153a7a387a3547563a47154715341a8212130a17582737563a1325471327173415341))).map Grid.toRows)
private def box27679_11_gram14_run0 : Option (Grid 12) := box27679_11_gram14_run0Rows.map Grid.ofRows
private theorem box27679_11_gram14_run0_eq : (box27679_11_gram12_right.bind (run row27679Orientation.signs 21 0x71a5a174a453547153a7a387a3547563a47154715341a8212130a17582737563a1325471327173415341)) = box27679_11_gram14_run0 := by decide +kernel

private theorem box27679_11_gram14_run : box27679_11_gram12_right.bind (run row27679Orientation.signs 21 0x71a5a174a453547153a7a387a3547563a47154715341a8212130a17582737563a1325471327173415341) = box27679_11_gram14_run0 :=
  box27679_11_gram14_run0_eq

def box27679_11_gram14 : Tree 12 := .close 21 0x71a5a174a453547153a7a387a3547563a47154715341a8212130a17582737563a1325471327173415341
private theorem box27679_11_gram14_checked : box27679_11_gram14.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box27679_11_gram14_run (by decide +kernel)

def box27679_11_gram12 : Tree 12 := .split 18 0xa3875471a8213210a175756353412130321021303210a397547197412130756332717341 1 7 (-107214441791666) box27679_11_gram13 box27679_11_gram14
private theorem box27679_11_gram12_checked : box27679_11_gram12.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram12_run box27679_11_gram12_left_eq box27679_11_gram12_right_eq box27679_11_gram13_checked box27679_11_gram14_checked

def box27679_11_gram10 : Tree 12 := .split 0 0x0 3 4 (110122555945174) box27679_11_gram11 box27679_11_gram12
private theorem box27679_11_gram10_checked : box27679_11_gram10.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram10_run box27679_11_gram10_left_eq box27679_11_gram10_right_eq box27679_11_gram11_checked box27679_11_gram12_checked

def box27679_11_gram6 : Tree 12 := .split 1 0x9143 1 7 (-116294271945729) box27679_11_gram7 box27679_11_gram10
private theorem box27679_11_gram6_checked : box27679_11_gram6.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram6_run box27679_11_gram6_left_eq box27679_11_gram6_right_eq box27679_11_gram7_checked box27679_11_gram10_checked

def box27679_11_gram4 : Tree 12 := .split 0 0x0 3 4 (93404876527667) box27679_11_gram5 box27679_11_gram6
private theorem box27679_11_gram4_checked : box27679_11_gram4.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram4_run box27679_11_gram4_left_eq box27679_11_gram4_right_eq box27679_11_gram5_checked box27679_11_gram6_checked

def box27679_11_gram2 : Tree 12 := .split 2 0x82717541 1 7 (-134453932253855) box27679_11_gram3 box27679_11_gram4
theorem box27679_11_gram2_checked : box27679_11_gram2.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box27679_11_gram2_run box27679_11_gram2_left_eq box27679_11_gram2_right_eq box27679_11_gram3_checked box27679_11_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
