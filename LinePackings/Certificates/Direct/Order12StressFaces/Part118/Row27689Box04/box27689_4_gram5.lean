module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box04.Bounds

/-! # Gram checks for row 27689 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27689_4_gram5_run : box27689_4_gram4_left.bind (run row27689Orientation.signs 0 0x0) = box27689_4_gram4_left :=
  run_from_zero row27689Orientation.signs 0 box27689_4_gram4_left

private def box27689_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram4_left 0 0 1 7 (-64837470614227) false).map Grid.toRows)
private def box27689_4_gram5_left : Option (Grid 12) := box27689_4_gram5_leftRows.map Grid.ofRows
private theorem box27689_4_gram5_left_eq : splitChild? row27689Orientation.signs box27689_4_gram4_left 0 0 1 7 (-64837470614227) false = box27689_4_gram5_left := by decide +kernel

private def box27689_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram4_left 0 0 1 7 (-64837470614227) true).map Grid.toRows)
private def box27689_4_gram5_right : Option (Grid 12) := box27689_4_gram5_rightRows.map Grid.ofRows
private theorem box27689_4_gram5_right_eq : splitChild? row27689Orientation.signs box27689_4_gram4_left 0 0 1 7 (-64837470614227) true = box27689_4_gram5_right := by decide +kernel

private theorem box27689_4_gram6_run : box27689_4_gram5_left.bind (run row27689Orientation.signs 0 0x0) = box27689_4_gram5_left :=
  run_from_zero row27689Orientation.signs 0 box27689_4_gram5_left

private def box27689_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram5_left 0 0 3 7 (68282247473649) false).map Grid.toRows)
private def box27689_4_gram6_left : Option (Grid 12) := box27689_4_gram6_leftRows.map Grid.ofRows
private theorem box27689_4_gram6_left_eq : splitChild? row27689Orientation.signs box27689_4_gram5_left 0 0 3 7 (68282247473649) false = box27689_4_gram6_left := by decide +kernel

private def box27689_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram5_left 0 0 3 7 (68282247473649) true).map Grid.toRows)
private def box27689_4_gram6_right : Option (Grid 12) := box27689_4_gram6_rightRows.map Grid.ofRows
private theorem box27689_4_gram6_right_eq : splitChild? row27689Orientation.signs box27689_4_gram5_left 0 0 3 7 (68282247473649) true = box27689_4_gram6_right := by decide +kernel

private def box27689_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram6_left.bind (run row27689Orientation.signs 4 0x43755471b38775a3))).map Grid.toRows)
private def box27689_4_gram7_run0 : Option (Grid 12) := box27689_4_gram7_run0Rows.map Grid.ofRows
private theorem box27689_4_gram7_run0_eq : (box27689_4_gram6_left.bind (run row27689Orientation.signs 4 0x43755471b38775a3)) = box27689_4_gram7_run0 := by decide +kernel

private theorem box27689_4_gram7_run : box27689_4_gram6_left.bind (run row27689Orientation.signs 4 0x43755471b38775a3) = box27689_4_gram7_run0 :=
  box27689_4_gram7_run0_eq

private def box27689_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram7_run0 0 0 1 7 (-88303735957386) false).map Grid.toRows)
private def box27689_4_gram7_left : Option (Grid 12) := box27689_4_gram7_leftRows.map Grid.ofRows
private theorem box27689_4_gram7_left_eq : splitChild? row27689Orientation.signs box27689_4_gram7_run0 0 0 1 7 (-88303735957386) false = box27689_4_gram7_left := by decide +kernel

private def box27689_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram7_run0 0 0 1 7 (-88303735957386) true).map Grid.toRows)
private def box27689_4_gram7_right : Option (Grid 12) := box27689_4_gram7_rightRows.map Grid.ofRows
private theorem box27689_4_gram7_right_eq : splitChild? row27689Orientation.signs box27689_4_gram7_run0 0 0 1 7 (-88303735957386) true = box27689_4_gram7_right := by decide +kernel

private theorem box27689_4_gram8_run : box27689_4_gram7_left.bind (run row27689Orientation.signs 0 0x0) = box27689_4_gram7_left :=
  run_from_zero row27689Orientation.signs 0 box27689_4_gram7_left

private def box27689_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram7_left 0 0 3 7 (45390111607061) false).map Grid.toRows)
private def box27689_4_gram8_left : Option (Grid 12) := box27689_4_gram8_leftRows.map Grid.ofRows
private theorem box27689_4_gram8_left_eq : splitChild? row27689Orientation.signs box27689_4_gram7_left 0 0 3 7 (45390111607061) false = box27689_4_gram8_left := by decide +kernel

private def box27689_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram7_left 0 0 3 7 (45390111607061) true).map Grid.toRows)
private def box27689_4_gram8_right : Option (Grid 12) := box27689_4_gram8_rightRows.map Grid.ofRows
private theorem box27689_4_gram8_right_eq : splitChild? row27689Orientation.signs box27689_4_gram7_left 0 0 3 7 (45390111607061) true = box27689_4_gram8_right := by decide +kernel

private def box27689_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram8_left.bind (run row27689Orientation.signs 11 0xb397b387b7939740403143b9b38797b4b49343717031))).map Grid.toRows)
private def box27689_4_gram9_run0 : Option (Grid 12) := box27689_4_gram9_run0Rows.map Grid.ofRows
private theorem box27689_4_gram9_run0_eq : (box27689_4_gram8_left.bind (run row27689Orientation.signs 11 0xb397b387b7939740403143b9b38797b4b49343717031)) = box27689_4_gram9_run0 := by decide +kernel

private theorem box27689_4_gram9_run : box27689_4_gram8_left.bind (run row27689Orientation.signs 11 0xb397b387b7939740403143b9b38797b4b49343717031) = box27689_4_gram9_run0 :=
  box27689_4_gram9_run0_eq

def box27689_4_gram9 : Tree 12 := .close 11 0xb397b387b7939740403143b9b38797b4b49343717031
private theorem box27689_4_gram9_checked : box27689_4_gram9.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box27689_4_gram9_run (by decide +kernel)

private def box27689_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram8_right.bind (run row27689Orientation.signs 17 0xa38775a353717351a38775a37351a38775a35371735175a3537175a3a38753717531))).map Grid.toRows)
private def box27689_4_gram10_run0 : Option (Grid 12) := box27689_4_gram10_run0Rows.map Grid.ofRows
private theorem box27689_4_gram10_run0_eq : (box27689_4_gram8_right.bind (run row27689Orientation.signs 17 0xa38775a353717351a38775a37351a38775a35371735175a3537175a3a38753717531)) = box27689_4_gram10_run0 := by decide +kernel

private theorem box27689_4_gram10_run : box27689_4_gram8_right.bind (run row27689Orientation.signs 17 0xa38775a353717351a38775a37351a38775a35371735175a3537175a3a38753717531) = box27689_4_gram10_run0 :=
  box27689_4_gram10_run0_eq

private def box27689_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram10_run0 0 0 1 7 (-100036868628965) false).map Grid.toRows)
private def box27689_4_gram10_left : Option (Grid 12) := box27689_4_gram10_leftRows.map Grid.ofRows
private theorem box27689_4_gram10_left_eq : splitChild? row27689Orientation.signs box27689_4_gram10_run0 0 0 1 7 (-100036868628965) false = box27689_4_gram10_left := by decide +kernel

private def box27689_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram10_run0 0 0 1 7 (-100036868628965) true).map Grid.toRows)
private def box27689_4_gram10_right : Option (Grid 12) := box27689_4_gram10_rightRows.map Grid.ofRows
private theorem box27689_4_gram10_right_eq : splitChild? row27689Orientation.signs box27689_4_gram10_run0 0 0 1 7 (-100036868628965) true = box27689_4_gram10_right := by decide +kernel

private def box27689_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram10_left.bind (run row27689Orientation.signs 4 0xa573537173517531))).map Grid.toRows)
private def box27689_4_gram11_run0 : Option (Grid 12) := box27689_4_gram11_run0Rows.map Grid.ofRows
private theorem box27689_4_gram11_run0_eq : (box27689_4_gram10_left.bind (run row27689Orientation.signs 4 0xa573537173517531)) = box27689_4_gram11_run0 := by decide +kernel

private theorem box27689_4_gram11_run : box27689_4_gram10_left.bind (run row27689Orientation.signs 4 0xa573537173517531) = box27689_4_gram11_run0 :=
  box27689_4_gram11_run0_eq

def box27689_4_gram11 : Tree 12 := .close 4 0xa573537173517531
private theorem box27689_4_gram11_checked : box27689_4_gram11.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box27689_4_gram11_run (by decide +kernel)

private def box27689_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram10_right.bind (run row27689Orientation.signs 21 0x43b9b4a884a7a475b3754375a45354717351435175415341543143b9b475b37575a3ba73b57354715371))).map Grid.toRows)
private def box27689_4_gram12_run0 : Option (Grid 12) := box27689_4_gram12_run0Rows.map Grid.ofRows
private theorem box27689_4_gram12_run0_eq : (box27689_4_gram10_right.bind (run row27689Orientation.signs 21 0x43b9b4a884a7a475b3754375a45354717351435175415341543143b9b475b37575a3ba73b57354715371)) = box27689_4_gram12_run0 := by decide +kernel

private theorem box27689_4_gram12_run : box27689_4_gram10_right.bind (run row27689Orientation.signs 21 0x43b9b4a884a7a475b3754375a45354717351435175415341543143b9b475b37575a3ba73b57354715371) = box27689_4_gram12_run0 :=
  box27689_4_gram12_run0_eq

def box27689_4_gram12 : Tree 12 := .close 21 0x43b9b4a884a7a475b3754375a45354717351435175415341543143b9b475b37575a3ba73b57354715371
private theorem box27689_4_gram12_checked : box27689_4_gram12.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box27689_4_gram12_run (by decide +kernel)

def box27689_4_gram10 : Tree 12 := .split 17 0xa38775a353717351a38775a37351a38775a35371735175a3537175a3a38753717531 1 7 (-100036868628965) box27689_4_gram11 box27689_4_gram12
private theorem box27689_4_gram10_checked : box27689_4_gram10.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram8_right = true :=
  Tree.checkToFrom_split_eq box27689_4_gram10_run box27689_4_gram10_left_eq box27689_4_gram10_right_eq box27689_4_gram11_checked box27689_4_gram12_checked

def box27689_4_gram8 : Tree 12 := .split 0 0x0 3 7 (45390111607061) box27689_4_gram9 box27689_4_gram10
private theorem box27689_4_gram8_checked : box27689_4_gram8.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram7_left = true :=
  Tree.checkToFrom_split_eq box27689_4_gram8_run box27689_4_gram8_left_eq box27689_4_gram8_right_eq box27689_4_gram9_checked box27689_4_gram10_checked

private theorem box27689_4_gram13_run : box27689_4_gram7_right.bind (run row27689Orientation.signs 0 0x0) = box27689_4_gram7_right :=
  run_from_zero row27689Orientation.signs 0 box27689_4_gram7_right

private def box27689_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram7_right 0 0 3 7 (45390111607061) false).map Grid.toRows)
private def box27689_4_gram13_left : Option (Grid 12) := box27689_4_gram13_leftRows.map Grid.ofRows
private theorem box27689_4_gram13_left_eq : splitChild? row27689Orientation.signs box27689_4_gram7_right 0 0 3 7 (45390111607061) false = box27689_4_gram13_left := by decide +kernel

private def box27689_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram7_right 0 0 3 7 (45390111607061) true).map Grid.toRows)
private def box27689_4_gram13_right : Option (Grid 12) := box27689_4_gram13_rightRows.map Grid.ofRows
private theorem box27689_4_gram13_right_eq : splitChild? row27689Orientation.signs box27689_4_gram7_right 0 0 3 7 (45390111607061) true = box27689_4_gram13_right := by decide +kernel

private def box27689_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram13_left.bind (run row27689Orientation.signs 23 0x52b6b265b2735273b571327052b6b17570b4b394b574b174b490b083807390437341403143b9b387b49343717031))).map Grid.toRows)
private def box27689_4_gram14_run0 : Option (Grid 12) := box27689_4_gram14_run0Rows.map Grid.ofRows
private theorem box27689_4_gram14_run0_eq : (box27689_4_gram13_left.bind (run row27689Orientation.signs 23 0x52b6b265b2735273b571327052b6b17570b4b394b574b174b490b083807390437341403143b9b387b49343717031)) = box27689_4_gram14_run0 := by decide +kernel

private theorem box27689_4_gram14_run : box27689_4_gram13_left.bind (run row27689Orientation.signs 23 0x52b6b265b2735273b571327052b6b17570b4b394b574b174b490b083807390437341403143b9b387b49343717031) = box27689_4_gram14_run0 :=
  box27689_4_gram14_run0_eq

def box27689_4_gram14 : Tree 12 := .close 23 0x52b6b265b2735273b571327052b6b17570b4b394b574b174b490b083807390437341403143b9b387b49343717031
private theorem box27689_4_gram14_checked : box27689_4_gram14.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box27689_4_gram14_run (by decide +kernel)

private def box27689_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram13_right.bind (run row27689Orientation.signs 1 0xa387))).map Grid.toRows)
private def box27689_4_gram15_run0 : Option (Grid 12) := box27689_4_gram15_run0Rows.map Grid.ofRows
private theorem box27689_4_gram15_run0_eq : (box27689_4_gram13_right.bind (run row27689Orientation.signs 1 0xa387)) = box27689_4_gram15_run0 := by decide +kernel

private theorem box27689_4_gram15_run : box27689_4_gram13_right.bind (run row27689Orientation.signs 1 0xa387) = box27689_4_gram15_run0 :=
  box27689_4_gram15_run0_eq

private def box27689_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram15_run0 0 0 1 7 (-76570603285807) false).map Grid.toRows)
private def box27689_4_gram15_left : Option (Grid 12) := box27689_4_gram15_leftRows.map Grid.ofRows
private theorem box27689_4_gram15_left_eq : splitChild? row27689Orientation.signs box27689_4_gram15_run0 0 0 1 7 (-76570603285807) false = box27689_4_gram15_left := by decide +kernel

private def box27689_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram15_run0 0 0 1 7 (-76570603285807) true).map Grid.toRows)
private def box27689_4_gram15_right : Option (Grid 12) := box27689_4_gram15_rightRows.map Grid.ofRows
private theorem box27689_4_gram15_right_eq : splitChild? row27689Orientation.signs box27689_4_gram15_run0 0 0 1 7 (-76570603285807) true = box27689_4_gram15_right := by decide +kernel

private def box27689_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram15_left.bind (run row27689Orientation.signs 7 0x70515031537175a3507353717031))).map Grid.toRows)
private def box27689_4_gram16_run0 : Option (Grid 12) := box27689_4_gram16_run0Rows.map Grid.ofRows
private theorem box27689_4_gram16_run0_eq : (box27689_4_gram15_left.bind (run row27689Orientation.signs 7 0x70515031537175a3507353717031)) = box27689_4_gram16_run0 := by decide +kernel

private theorem box27689_4_gram16_run : box27689_4_gram15_left.bind (run row27689Orientation.signs 7 0x70515031537175a3507353717031) = box27689_4_gram16_run0 :=
  box27689_4_gram16_run0_eq

private def box27689_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram16_run0 0 0 3 7 (56836179540355) false).map Grid.toRows)
private def box27689_4_gram16_left : Option (Grid 12) := box27689_4_gram16_leftRows.map Grid.ofRows
private theorem box27689_4_gram16_left_eq : splitChild? row27689Orientation.signs box27689_4_gram16_run0 0 0 3 7 (56836179540355) false = box27689_4_gram16_left := by decide +kernel

private def box27689_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram16_run0 0 0 3 7 (56836179540355) true).map Grid.toRows)
private def box27689_4_gram16_right : Option (Grid 12) := box27689_4_gram16_rightRows.map Grid.ofRows
private theorem box27689_4_gram16_right_eq : splitChild? row27689Orientation.signs box27689_4_gram16_run0 0 0 3 7 (56836179540355) true = box27689_4_gram16_right := by decide +kernel

private def box27689_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram16_left.bind (run row27689Orientation.signs 7 0x52b6b573b27352733270b3877031))).map Grid.toRows)
private def box27689_4_gram17_run0 : Option (Grid 12) := box27689_4_gram17_run0Rows.map Grid.ofRows
private theorem box27689_4_gram17_run0_eq : (box27689_4_gram16_left.bind (run row27689Orientation.signs 7 0x52b6b573b27352733270b3877031)) = box27689_4_gram17_run0 := by decide +kernel

private theorem box27689_4_gram17_run : box27689_4_gram16_left.bind (run row27689Orientation.signs 7 0x52b6b573b27352733270b3877031) = box27689_4_gram17_run0 :=
  box27689_4_gram17_run0_eq

def box27689_4_gram17 : Tree 12 := .close 7 0x52b6b573b27352733270b3877031
private theorem box27689_4_gram17_checked : box27689_4_gram17.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box27689_4_gram17_run (by decide +kernel)

private def box27689_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram16_right.bind (run row27689Orientation.signs 19 0x753252b6327575a352a3b573b273a27353713270a38752b6b37575a3b573b273537170313270))).map Grid.toRows)
private def box27689_4_gram18_run0 : Option (Grid 12) := box27689_4_gram18_run0Rows.map Grid.ofRows
private theorem box27689_4_gram18_run0_eq : (box27689_4_gram16_right.bind (run row27689Orientation.signs 19 0x753252b6327575a352a3b573b273a27353713270a38752b6b37575a3b573b273537170313270)) = box27689_4_gram18_run0 := by decide +kernel

private theorem box27689_4_gram18_run : box27689_4_gram16_right.bind (run row27689Orientation.signs 19 0x753252b6327575a352a3b573b273a27353713270a38752b6b37575a3b573b273537170313270) = box27689_4_gram18_run0 :=
  box27689_4_gram18_run0_eq

def box27689_4_gram18 : Tree 12 := .close 19 0x753252b6327575a352a3b573b273a27353713270a38752b6b37575a3b573b273537170313270
private theorem box27689_4_gram18_checked : box27689_4_gram18.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box27689_4_gram18_run (by decide +kernel)

def box27689_4_gram16 : Tree 12 := .split 7 0x70515031537175a3507353717031 3 7 (56836179540355) box27689_4_gram17 box27689_4_gram18
private theorem box27689_4_gram16_checked : box27689_4_gram16.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram15_left = true :=
  Tree.checkToFrom_split_eq box27689_4_gram16_run box27689_4_gram16_left_eq box27689_4_gram16_right_eq box27689_4_gram17_checked box27689_4_gram18_checked

private theorem box27689_4_gram19_run : box27689_4_gram15_right.bind (run row27689Orientation.signs 0 0x0) = box27689_4_gram15_right :=
  run_from_zero row27689Orientation.signs 0 box27689_4_gram15_right

private def box27689_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram15_right 0 0 3 7 (56836179540355) false).map Grid.toRows)
private def box27689_4_gram19_left : Option (Grid 12) := box27689_4_gram19_leftRows.map Grid.ofRows
private theorem box27689_4_gram19_left_eq : splitChild? row27689Orientation.signs box27689_4_gram15_right 0 0 3 7 (56836179540355) false = box27689_4_gram19_left := by decide +kernel

private def box27689_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram15_right 0 0 3 7 (56836179540355) true).map Grid.toRows)
private def box27689_4_gram19_right : Option (Grid 12) := box27689_4_gram19_rightRows.map Grid.ofRows
private theorem box27689_4_gram19_right_eq : splitChild? row27689Orientation.signs box27689_4_gram15_right 0 0 3 7 (56836179540355) true = box27689_4_gram19_right := by decide +kernel

private def box27689_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram19_left.bind (run row27689Orientation.signs 7 0x52b6b2735273327075a3b5737031))).map Grid.toRows)
private def box27689_4_gram20_run0 : Option (Grid 12) := box27689_4_gram20_run0Rows.map Grid.ofRows
private theorem box27689_4_gram20_run0_eq : (box27689_4_gram19_left.bind (run row27689Orientation.signs 7 0x52b6b2735273327075a3b5737031)) = box27689_4_gram20_run0 := by decide +kernel

private theorem box27689_4_gram20_run : box27689_4_gram19_left.bind (run row27689Orientation.signs 7 0x52b6b2735273327075a3b5737031) = box27689_4_gram20_run0 :=
  box27689_4_gram20_run0_eq

def box27689_4_gram20 : Tree 12 := .close 7 0x52b6b2735273327075a3b5737031
private theorem box27689_4_gram20_checked : box27689_4_gram20.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram19_left = true :=
  Tree.checkToFrom_close_eq box27689_4_gram20_run (by decide +kernel)

private def box27689_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram19_right.bind (run row27689Orientation.signs 8 0x52b652a3b273a2733270a387b5737031))).map Grid.toRows)
private def box27689_4_gram21_run0 : Option (Grid 12) := box27689_4_gram21_run0Rows.map Grid.ofRows
private theorem box27689_4_gram21_run0_eq : (box27689_4_gram19_right.bind (run row27689Orientation.signs 8 0x52b652a3b273a2733270a387b5737031)) = box27689_4_gram21_run0 := by decide +kernel

private theorem box27689_4_gram21_run : box27689_4_gram19_right.bind (run row27689Orientation.signs 8 0x52b652a3b273a2733270a387b5737031) = box27689_4_gram21_run0 :=
  box27689_4_gram21_run0_eq

def box27689_4_gram21 : Tree 12 := .close 8 0x52b652a3b273a2733270a387b5737031
private theorem box27689_4_gram21_checked : box27689_4_gram21.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram19_right = true :=
  Tree.checkToFrom_close_eq box27689_4_gram21_run (by decide +kernel)

def box27689_4_gram19 : Tree 12 := .split 0 0x0 3 7 (56836179540355) box27689_4_gram20 box27689_4_gram21
private theorem box27689_4_gram19_checked : box27689_4_gram19.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram15_right = true :=
  Tree.checkToFrom_split_eq box27689_4_gram19_run box27689_4_gram19_left_eq box27689_4_gram19_right_eq box27689_4_gram20_checked box27689_4_gram21_checked

def box27689_4_gram15 : Tree 12 := .split 1 0xa387 1 7 (-76570603285807) box27689_4_gram16 box27689_4_gram19
private theorem box27689_4_gram15_checked : box27689_4_gram15.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram13_right = true :=
  Tree.checkToFrom_split_eq box27689_4_gram15_run box27689_4_gram15_left_eq box27689_4_gram15_right_eq box27689_4_gram16_checked box27689_4_gram19_checked

def box27689_4_gram13 : Tree 12 := .split 0 0x0 3 7 (45390111607061) box27689_4_gram14 box27689_4_gram15
private theorem box27689_4_gram13_checked : box27689_4_gram13.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram7_right = true :=
  Tree.checkToFrom_split_eq box27689_4_gram13_run box27689_4_gram13_left_eq box27689_4_gram13_right_eq box27689_4_gram14_checked box27689_4_gram15_checked

def box27689_4_gram7 : Tree 12 := .split 4 0x43755471b38775a3 1 7 (-88303735957386) box27689_4_gram8 box27689_4_gram13
private theorem box27689_4_gram7_checked : box27689_4_gram7.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box27689_4_gram7_run box27689_4_gram7_left_eq box27689_4_gram7_right_eq box27689_4_gram8_checked box27689_4_gram13_checked

private def box27689_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram6_right.bind (run row27689Orientation.signs 1 0xa387))).map Grid.toRows)
private def box27689_4_gram22_run0 : Option (Grid 12) := box27689_4_gram22_run0Rows.map Grid.ofRows
private theorem box27689_4_gram22_run0_eq : (box27689_4_gram6_right.bind (run row27689Orientation.signs 1 0xa387)) = box27689_4_gram22_run0 := by decide +kernel

private theorem box27689_4_gram22_run : box27689_4_gram6_right.bind (run row27689Orientation.signs 1 0xa387) = box27689_4_gram22_run0 :=
  box27689_4_gram22_run0_eq

private def box27689_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram22_run0 0 0 1 7 (-88303735957386) false).map Grid.toRows)
private def box27689_4_gram22_left : Option (Grid 12) := box27689_4_gram22_leftRows.map Grid.ofRows
private theorem box27689_4_gram22_left_eq : splitChild? row27689Orientation.signs box27689_4_gram22_run0 0 0 1 7 (-88303735957386) false = box27689_4_gram22_left := by decide +kernel

private def box27689_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram22_run0 0 0 1 7 (-88303735957386) true).map Grid.toRows)
private def box27689_4_gram22_right : Option (Grid 12) := box27689_4_gram22_rightRows.map Grid.ofRows
private theorem box27689_4_gram22_right_eq : splitChild? row27689Orientation.signs box27689_4_gram22_run0 0 0 1 7 (-88303735957386) true = box27689_4_gram22_right := by decide +kernel

private def box27689_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram22_left.bind (run row27689Orientation.signs 5 0xa37575a375a885a77531))).map Grid.toRows)
private def box27689_4_gram23_run0 : Option (Grid 12) := box27689_4_gram23_run0Rows.map Grid.ofRows
private theorem box27689_4_gram23_run0_eq : (box27689_4_gram22_left.bind (run row27689Orientation.signs 5 0xa37575a375a885a77531)) = box27689_4_gram23_run0 := by decide +kernel

private theorem box27689_4_gram23_run : box27689_4_gram22_left.bind (run row27689Orientation.signs 5 0xa37575a375a885a77531) = box27689_4_gram23_run0 :=
  box27689_4_gram23_run0_eq

def box27689_4_gram23 : Tree 12 := .close 5 0xa37575a375a885a77531
private theorem box27689_4_gram23_checked : box27689_4_gram23.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram22_left = true :=
  Tree.checkToFrom_close_eq box27689_4_gram23_run (by decide +kernel)

private def box27689_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram22_right.bind (run row27689Orientation.signs 5 0x5073705175a375a1a187))).map Grid.toRows)
private def box27689_4_gram24_run0 : Option (Grid 12) := box27689_4_gram24_run0Rows.map Grid.ofRows
private theorem box27689_4_gram24_run0_eq : (box27689_4_gram22_right.bind (run row27689Orientation.signs 5 0x5073705175a375a1a187)) = box27689_4_gram24_run0 := by decide +kernel

private theorem box27689_4_gram24_run : box27689_4_gram22_right.bind (run row27689Orientation.signs 5 0x5073705175a375a1a187) = box27689_4_gram24_run0 :=
  box27689_4_gram24_run0_eq

private def box27689_4_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram24_run0 0 0 3 7 (91174383340237) false).map Grid.toRows)
private def box27689_4_gram24_left : Option (Grid 12) := box27689_4_gram24_leftRows.map Grid.ofRows
private theorem box27689_4_gram24_left_eq : splitChild? row27689Orientation.signs box27689_4_gram24_run0 0 0 3 7 (91174383340237) false = box27689_4_gram24_left := by decide +kernel

private def box27689_4_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram24_run0 0 0 3 7 (91174383340237) true).map Grid.toRows)
private def box27689_4_gram24_right : Option (Grid 12) := box27689_4_gram24_rightRows.map Grid.ofRows
private theorem box27689_4_gram24_right_eq : splitChild? row27689Orientation.signs box27689_4_gram24_run0 0 0 3 7 (91174383340237) true = box27689_4_gram24_right := by decide +kernel

private def box27689_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram24_left.bind (run row27689Orientation.signs 3 0x75a35371a387))).map Grid.toRows)
private def box27689_4_gram25_run0 : Option (Grid 12) := box27689_4_gram25_run0Rows.map Grid.ofRows
private theorem box27689_4_gram25_run0_eq : (box27689_4_gram24_left.bind (run row27689Orientation.signs 3 0x75a35371a387)) = box27689_4_gram25_run0 := by decide +kernel

private theorem box27689_4_gram25_run : box27689_4_gram24_left.bind (run row27689Orientation.signs 3 0x75a35371a387) = box27689_4_gram25_run0 :=
  box27689_4_gram25_run0_eq

private def box27689_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram25_run0 0 0 1 7 (-76570603285807) false).map Grid.toRows)
private def box27689_4_gram25_left : Option (Grid 12) := box27689_4_gram25_leftRows.map Grid.ofRows
private theorem box27689_4_gram25_left_eq : splitChild? row27689Orientation.signs box27689_4_gram25_run0 0 0 1 7 (-76570603285807) false = box27689_4_gram25_left := by decide +kernel

private def box27689_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram25_run0 0 0 1 7 (-76570603285807) true).map Grid.toRows)
private def box27689_4_gram25_right : Option (Grid 12) := box27689_4_gram25_rightRows.map Grid.ofRows
private theorem box27689_4_gram25_right_eq : splitChild? row27689Orientation.signs box27689_4_gram25_run0 0 0 1 7 (-76570603285807) true = box27689_4_gram25_right := by decide +kernel

private def box27689_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram25_left.bind (run row27689Orientation.signs 5 0xa37575a3537173517531))).map Grid.toRows)
private def box27689_4_gram26_run0 : Option (Grid 12) := box27689_4_gram26_run0Rows.map Grid.ofRows
private theorem box27689_4_gram26_run0_eq : (box27689_4_gram25_left.bind (run row27689Orientation.signs 5 0xa37575a3537173517531)) = box27689_4_gram26_run0 := by decide +kernel

private theorem box27689_4_gram26_run : box27689_4_gram25_left.bind (run row27689Orientation.signs 5 0xa37575a3537173517531) = box27689_4_gram26_run0 :=
  box27689_4_gram26_run0_eq

def box27689_4_gram26 : Tree 12 := .close 5 0xa37575a3537173517531
private theorem box27689_4_gram26_checked : box27689_4_gram26.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram25_left = true :=
  Tree.checkToFrom_close_eq box27689_4_gram26_run (by decide +kernel)

private def box27689_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram25_right.bind (run row27689Orientation.signs 32 0xb754b562b2815471b2618261b490215052b6b586b1766175b193b372b07286b176b1b2818571b26170515031403186217621b176b175617575a3b193b083b573827352732173807391434351762132706175217376b25471537170515031327061a5a675b37575a3b5735371705154315031a18775a381738671537143717031))).map Grid.toRows)
private def box27689_4_gram27_run0 : Option (Grid 12) := box27689_4_gram27_run0Rows.map Grid.ofRows
private theorem box27689_4_gram27_run0_eq : (box27689_4_gram25_right.bind (run row27689Orientation.signs 32 0xb754b562b2815471b2618261b490215052b6b586b1766175b193b372b07286b176b1b2818571b26170515031403186217621b176b175617575a3b193b083b573827352732173807391434351762132706175217376b25471537170515031327061a5a675b37575a3b5735371705154315031a18775a381738671537143717031)) = box27689_4_gram27_run0 := by decide +kernel

private def box27689_4_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram27_run0.bind (run row27689Orientation.signs 32 0xb754b562b2815471b2618261b490215052b6b586b1766175b193b372b07286b176b1b2818571b26170515031403186217621b176b175617575a3b193b083b573))).map Grid.toRows)
private def box27689_4_gram27_run32 : Option (Grid 12) := box27689_4_gram27_run32Rows.map Grid.ofRows
private theorem box27689_4_gram27_run32_eq : (box27689_4_gram27_run0.bind (run row27689Orientation.signs 32 0xb754b562b2815471b2618261b490215052b6b586b1766175b193b372b07286b176b1b2818571b26170515031403186217621b176b175617575a3b193b083b573)) = box27689_4_gram27_run32 := by decide +kernel

private theorem box27689_4_gram27_run : box27689_4_gram25_right.bind (run row27689Orientation.signs 64 0xb754b562b2815471b2618261b490215052b6b586b1766175b193b372b07286b176b1b2818571b26170515031403186217621b176b175617575a3b193b083b573827352732173807391434351762132706175217376b25471537170515031327061a5a675b37575a3b5735371705154315031a18775a381738671537143717031) = box27689_4_gram27_run32 :=
  run_from_eq row27689Orientation.signs 32 32 0xb754b562b2815471b2618261b490215052b6b586b1766175b193b372b07286b176b1b2818571b26170515031403186217621b176b175617575a3b193b083b573827352732173807391434351762132706175217376b25471537170515031327061a5a675b37575a3b5735371705154315031a18775a381738671537143717031 box27689_4_gram27_run0_eq (box27689_4_gram27_run32_eq)

def box27689_4_gram27 : Tree 12 := .close 64 0xb754b562b2815471b2618261b490215052b6b586b1766175b193b372b07286b176b1b2818571b26170515031403186217621b176b175617575a3b193b083b573827352732173807391434351762132706175217376b25471537170515031327061a5a675b37575a3b5735371705154315031a18775a381738671537143717031
private theorem box27689_4_gram27_checked : box27689_4_gram27.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram25_right = true :=
  Tree.checkToFrom_close_eq box27689_4_gram27_run (by decide +kernel)

def box27689_4_gram25 : Tree 12 := .split 3 0x75a35371a387 1 7 (-76570603285807) box27689_4_gram26 box27689_4_gram27
private theorem box27689_4_gram25_checked : box27689_4_gram25.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram24_left = true :=
  Tree.checkToFrom_split_eq box27689_4_gram25_run box27689_4_gram25_left_eq box27689_4_gram25_right_eq box27689_4_gram26_checked box27689_4_gram27_checked

private def box27689_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram24_right.bind (run row27689Orientation.signs 4 0xa37575a353717531))).map Grid.toRows)
private def box27689_4_gram28_run0 : Option (Grid 12) := box27689_4_gram28_run0Rows.map Grid.ofRows
private theorem box27689_4_gram28_run0_eq : (box27689_4_gram24_right.bind (run row27689Orientation.signs 4 0xa37575a353717531)) = box27689_4_gram28_run0 := by decide +kernel

private theorem box27689_4_gram28_run : box27689_4_gram24_right.bind (run row27689Orientation.signs 4 0xa37575a353717531) = box27689_4_gram28_run0 :=
  box27689_4_gram28_run0_eq

def box27689_4_gram28 : Tree 12 := .close 4 0xa37575a353717531
private theorem box27689_4_gram28_checked : box27689_4_gram28.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram24_right = true :=
  Tree.checkToFrom_close_eq box27689_4_gram28_run (by decide +kernel)

def box27689_4_gram24 : Tree 12 := .split 5 0x5073705175a375a1a187 3 7 (91174383340237) box27689_4_gram25 box27689_4_gram28
private theorem box27689_4_gram24_checked : box27689_4_gram24.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram22_right = true :=
  Tree.checkToFrom_split_eq box27689_4_gram24_run box27689_4_gram24_left_eq box27689_4_gram24_right_eq box27689_4_gram25_checked box27689_4_gram28_checked

def box27689_4_gram22 : Tree 12 := .split 1 0xa387 1 7 (-88303735957386) box27689_4_gram23 box27689_4_gram24
private theorem box27689_4_gram22_checked : box27689_4_gram22.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box27689_4_gram22_run box27689_4_gram22_left_eq box27689_4_gram22_right_eq box27689_4_gram23_checked box27689_4_gram24_checked

def box27689_4_gram6 : Tree 12 := .split 0 0x0 3 7 (68282247473649) box27689_4_gram7 box27689_4_gram22
private theorem box27689_4_gram6_checked : box27689_4_gram6.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram5_left = true :=
  Tree.checkToFrom_split_eq box27689_4_gram6_run box27689_4_gram6_left_eq box27689_4_gram6_right_eq box27689_4_gram7_checked box27689_4_gram22_checked

private def box27689_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram5_right.bind (run row27689Orientation.signs 1 0xa187))).map Grid.toRows)
private def box27689_4_gram29_run0 : Option (Grid 12) := box27689_4_gram29_run0Rows.map Grid.ofRows
private theorem box27689_4_gram29_run0_eq : (box27689_4_gram5_right.bind (run row27689Orientation.signs 1 0xa187)) = box27689_4_gram29_run0 := by decide +kernel

private theorem box27689_4_gram29_run : box27689_4_gram5_right.bind (run row27689Orientation.signs 1 0xa187) = box27689_4_gram29_run0 :=
  box27689_4_gram29_run0_eq

private def box27689_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram29_run0 0 0 3 7 (68282247473649) false).map Grid.toRows)
private def box27689_4_gram29_left : Option (Grid 12) := box27689_4_gram29_leftRows.map Grid.ofRows
private theorem box27689_4_gram29_left_eq : splitChild? row27689Orientation.signs box27689_4_gram29_run0 0 0 3 7 (68282247473649) false = box27689_4_gram29_left := by decide +kernel

private def box27689_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram29_run0 0 0 3 7 (68282247473649) true).map Grid.toRows)
private def box27689_4_gram29_right : Option (Grid 12) := box27689_4_gram29_rightRows.map Grid.ofRows
private theorem box27689_4_gram29_right_eq : splitChild? row27689Orientation.signs box27689_4_gram29_run0 0 0 3 7 (68282247473649) true = box27689_4_gram29_right := by decide +kernel

private def box27689_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram29_left.bind (run row27689Orientation.signs 5 0x43a7a47175a370327031))).map Grid.toRows)
private def box27689_4_gram30_run0 : Option (Grid 12) := box27689_4_gram30_run0Rows.map Grid.ofRows
private theorem box27689_4_gram30_run0_eq : (box27689_4_gram29_left.bind (run row27689Orientation.signs 5 0x43a7a47175a370327031)) = box27689_4_gram30_run0 := by decide +kernel

private theorem box27689_4_gram30_run : box27689_4_gram29_left.bind (run row27689Orientation.signs 5 0x43a7a47175a370327031) = box27689_4_gram30_run0 :=
  box27689_4_gram30_run0_eq

private def box27689_4_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram30_run0 0 0 1 7 (-41371205271069) false).map Grid.toRows)
private def box27689_4_gram30_left : Option (Grid 12) := box27689_4_gram30_leftRows.map Grid.ofRows
private theorem box27689_4_gram30_left_eq : splitChild? row27689Orientation.signs box27689_4_gram30_run0 0 0 1 7 (-41371205271069) false = box27689_4_gram30_left := by decide +kernel

private def box27689_4_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram30_run0 0 0 1 7 (-41371205271069) true).map Grid.toRows)
private def box27689_4_gram30_right : Option (Grid 12) := box27689_4_gram30_rightRows.map Grid.ofRows
private theorem box27689_4_gram30_right_eq : splitChild? row27689Orientation.signs box27689_4_gram30_run0 0 0 1 7 (-41371205271069) true = box27689_4_gram30_right := by decide +kernel

private def box27689_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram30_left.bind (run row27689Orientation.signs 10 0x2130327070515041403175a35471537143717031))).map Grid.toRows)
private def box27689_4_gram31_run0 : Option (Grid 12) := box27689_4_gram31_run0Rows.map Grid.ofRows
private theorem box27689_4_gram31_run0_eq : (box27689_4_gram30_left.bind (run row27689Orientation.signs 10 0x2130327070515041403175a35471537143717031)) = box27689_4_gram31_run0 := by decide +kernel

private theorem box27689_4_gram31_run : box27689_4_gram30_left.bind (run row27689Orientation.signs 10 0x2130327070515041403175a35471537143717031) = box27689_4_gram31_run0 :=
  box27689_4_gram31_run0_eq

private def box27689_4_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram31_run0 0 0 3 7 (45390111607061) false).map Grid.toRows)
private def box27689_4_gram31_left : Option (Grid 12) := box27689_4_gram31_leftRows.map Grid.ofRows
private theorem box27689_4_gram31_left_eq : splitChild? row27689Orientation.signs box27689_4_gram31_run0 0 0 3 7 (45390111607061) false = box27689_4_gram31_left := by decide +kernel

private def box27689_4_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram31_run0 0 0 3 7 (45390111607061) true).map Grid.toRows)
private def box27689_4_gram31_right : Option (Grid 12) := box27689_4_gram31_rightRows.map Grid.ofRows
private theorem box27689_4_gram31_right_eq : splitChild? row27689Orientation.signs box27689_4_gram31_run0 0 0 3 7 (45390111607061) true = box27689_4_gram31_right := by decide +kernel

private def box27689_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram31_left.bind (run row27689Orientation.signs 15 0x52b6b573b2735273321075a32173537121303210b38775a3217353713270))).map Grid.toRows)
private def box27689_4_gram32_run0 : Option (Grid 12) := box27689_4_gram32_run0Rows.map Grid.ofRows
private theorem box27689_4_gram32_run0_eq : (box27689_4_gram31_left.bind (run row27689Orientation.signs 15 0x52b6b573b2735273321075a32173537121303210b38775a3217353713270)) = box27689_4_gram32_run0 := by decide +kernel

private theorem box27689_4_gram32_run : box27689_4_gram31_left.bind (run row27689Orientation.signs 15 0x52b6b573b2735273321075a32173537121303210b38775a3217353713270) = box27689_4_gram32_run0 :=
  box27689_4_gram32_run0_eq

def box27689_4_gram32 : Tree 12 := .close 15 0x52b6b573b2735273321075a32173537121303210b38775a3217353713270
private theorem box27689_4_gram32_checked : box27689_4_gram32.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram31_left = true :=
  Tree.checkToFrom_close_eq box27689_4_gram32_run (by decide +kernel)

private def box27689_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram31_right.bind (run row27689Orientation.signs 5 0x75a35041403143a7a387))).map Grid.toRows)
private def box27689_4_gram33_run0 : Option (Grid 12) := box27689_4_gram33_run0Rows.map Grid.ofRows
private theorem box27689_4_gram33_run0_eq : (box27689_4_gram31_right.bind (run row27689Orientation.signs 5 0x75a35041403143a7a387)) = box27689_4_gram33_run0 := by decide +kernel

private theorem box27689_4_gram33_run : box27689_4_gram31_right.bind (run row27689Orientation.signs 5 0x75a35041403143a7a387) = box27689_4_gram33_run0 :=
  box27689_4_gram33_run0_eq

private def box27689_4_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram33_run0 0 0 1 7 (-53104337942648) false).map Grid.toRows)
private def box27689_4_gram33_left : Option (Grid 12) := box27689_4_gram33_leftRows.map Grid.ofRows
private theorem box27689_4_gram33_left_eq : splitChild? row27689Orientation.signs box27689_4_gram33_run0 0 0 1 7 (-53104337942648) false = box27689_4_gram33_left := by decide +kernel

private def box27689_4_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram33_run0 0 0 1 7 (-53104337942648) true).map Grid.toRows)
private def box27689_4_gram33_right : Option (Grid 12) := box27689_4_gram33_rightRows.map Grid.ofRows
private theorem box27689_4_gram33_right_eq : splitChild? row27689Orientation.signs box27689_4_gram33_run0 0 0 1 7 (-53104337942648) true = box27689_4_gram33_right := by decide +kernel

private def box27689_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram33_left.bind (run row27689Orientation.signs 28 0x52b6b574b2735471b341b490b175b073b072b562b265b2735273b17352b6b375b17575a3b083b573b27380733270b3755371437170517031))).map Grid.toRows)
private def box27689_4_gram34_run0 : Option (Grid 12) := box27689_4_gram34_run0Rows.map Grid.ofRows
private theorem box27689_4_gram34_run0_eq : (box27689_4_gram33_left.bind (run row27689Orientation.signs 28 0x52b6b574b2735471b341b490b175b073b072b562b265b2735273b17352b6b375b17575a3b083b573b27380733270b3755371437170517031)) = box27689_4_gram34_run0 := by decide +kernel

private theorem box27689_4_gram34_run : box27689_4_gram33_left.bind (run row27689Orientation.signs 28 0x52b6b574b2735471b341b490b175b073b072b562b265b2735273b17352b6b375b17575a3b083b573b27380733270b3755371437170517031) = box27689_4_gram34_run0 :=
  box27689_4_gram34_run0_eq

def box27689_4_gram34 : Tree 12 := .close 28 0x52b6b574b2735471b341b490b175b073b072b562b265b2735273b17352b6b375b17575a3b083b573b27380733270b3755371437170517031
private theorem box27689_4_gram34_checked : box27689_4_gram34.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram33_left = true :=
  Tree.checkToFrom_close_eq box27689_4_gram34_run (by decide +kernel)

private def box27689_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram33_right.bind (run row27689Orientation.signs 12 0x52b6b573b273527353713270b37575a3b573537170517031))).map Grid.toRows)
private def box27689_4_gram35_run0 : Option (Grid 12) := box27689_4_gram35_run0Rows.map Grid.ofRows
private theorem box27689_4_gram35_run0_eq : (box27689_4_gram33_right.bind (run row27689Orientation.signs 12 0x52b6b573b273527353713270b37575a3b573537170517031)) = box27689_4_gram35_run0 := by decide +kernel

private theorem box27689_4_gram35_run : box27689_4_gram33_right.bind (run row27689Orientation.signs 12 0x52b6b573b273527353713270b37575a3b573537170517031) = box27689_4_gram35_run0 :=
  box27689_4_gram35_run0_eq

def box27689_4_gram35 : Tree 12 := .close 12 0x52b6b573b273527353713270b37575a3b573537170517031
private theorem box27689_4_gram35_checked : box27689_4_gram35.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram33_right = true :=
  Tree.checkToFrom_close_eq box27689_4_gram35_run (by decide +kernel)

def box27689_4_gram33 : Tree 12 := .split 5 0x75a35041403143a7a387 1 7 (-53104337942648) box27689_4_gram34 box27689_4_gram35
private theorem box27689_4_gram33_checked : box27689_4_gram33.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram31_right = true :=
  Tree.checkToFrom_split_eq box27689_4_gram33_run box27689_4_gram33_left_eq box27689_4_gram33_right_eq box27689_4_gram34_checked box27689_4_gram35_checked

def box27689_4_gram31 : Tree 12 := .split 10 0x2130327070515041403175a35471537143717031 3 7 (45390111607061) box27689_4_gram32 box27689_4_gram33
private theorem box27689_4_gram31_checked : box27689_4_gram31.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram30_left = true :=
  Tree.checkToFrom_split_eq box27689_4_gram31_run box27689_4_gram31_left_eq box27689_4_gram31_right_eq box27689_4_gram32_checked box27689_4_gram33_checked

private def box27689_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram30_right.bind (run row27689Orientation.signs 30 0x52b65273b562b571b2712130321052b675a35273b1732173b571b3715371b27121303210b17575a3b1732173537121303210b375b175b57321733270))).map Grid.toRows)
private def box27689_4_gram36_run0 : Option (Grid 12) := box27689_4_gram36_run0Rows.map Grid.ofRows
private theorem box27689_4_gram36_run0_eq : (box27689_4_gram30_right.bind (run row27689Orientation.signs 30 0x52b65273b562b571b2712130321052b675a35273b1732173b571b3715371b27121303210b17575a3b1732173537121303210b375b175b57321733270)) = box27689_4_gram36_run0 := by decide +kernel

private theorem box27689_4_gram36_run : box27689_4_gram30_right.bind (run row27689Orientation.signs 30 0x52b65273b562b571b2712130321052b675a35273b1732173b571b3715371b27121303210b17575a3b1732173537121303210b375b175b57321733270) = box27689_4_gram36_run0 :=
  box27689_4_gram36_run0_eq

def box27689_4_gram36 : Tree 12 := .close 30 0x52b65273b562b571b2712130321052b675a35273b1732173b571b3715371b27121303210b17575a3b1732173537121303210b375b175b57321733270
private theorem box27689_4_gram36_checked : box27689_4_gram36.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram30_right = true :=
  Tree.checkToFrom_close_eq box27689_4_gram36_run (by decide +kernel)

def box27689_4_gram30 : Tree 12 := .split 5 0x43a7a47175a370327031 1 7 (-41371205271069) box27689_4_gram31 box27689_4_gram36
private theorem box27689_4_gram30_checked : box27689_4_gram30.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram29_left = true :=
  Tree.checkToFrom_split_eq box27689_4_gram30_run box27689_4_gram30_left_eq box27689_4_gram30_right_eq box27689_4_gram31_checked box27689_4_gram36_checked

private def box27689_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram29_right.bind (run row27689Orientation.signs 1 0xa387))).map Grid.toRows)
private def box27689_4_gram37_run0 : Option (Grid 12) := box27689_4_gram37_run0Rows.map Grid.ofRows
private theorem box27689_4_gram37_run0_eq : (box27689_4_gram29_right.bind (run row27689Orientation.signs 1 0xa387)) = box27689_4_gram37_run0 := by decide +kernel

private theorem box27689_4_gram37_run : box27689_4_gram29_right.bind (run row27689Orientation.signs 1 0xa387) = box27689_4_gram37_run0 :=
  box27689_4_gram37_run0_eq

private def box27689_4_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram37_run0 0 0 1 7 (-41371205271069) false).map Grid.toRows)
private def box27689_4_gram37_left : Option (Grid 12) := box27689_4_gram37_leftRows.map Grid.ofRows
private theorem box27689_4_gram37_left_eq : splitChild? row27689Orientation.signs box27689_4_gram37_run0 0 0 1 7 (-41371205271069) false = box27689_4_gram37_left := by decide +kernel

private def box27689_4_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram37_run0 0 0 1 7 (-41371205271069) true).map Grid.toRows)
private def box27689_4_gram37_right : Option (Grid 12) := box27689_4_gram37_rightRows.map Grid.ofRows
private theorem box27689_4_gram37_right_eq : splitChild? row27689Orientation.signs box27689_4_gram37_run0 0 0 1 7 (-41371205271069) true = box27689_4_gram37_right := by decide +kernel

private def box27689_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram37_left.bind (run row27689Orientation.signs 5 0xa47175a375a1a1878271))).map Grid.toRows)
private def box27689_4_gram38_run0 : Option (Grid 12) := box27689_4_gram38_run0Rows.map Grid.ofRows
private theorem box27689_4_gram38_run0_eq : (box27689_4_gram37_left.bind (run row27689Orientation.signs 5 0xa47175a375a1a1878271)) = box27689_4_gram38_run0 := by decide +kernel

private theorem box27689_4_gram38_run : box27689_4_gram37_left.bind (run row27689Orientation.signs 5 0xa47175a375a1a1878271) = box27689_4_gram38_run0 :=
  box27689_4_gram38_run0_eq

private def box27689_4_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram38_run0 0 0 3 7 (91174383340237) false).map Grid.toRows)
private def box27689_4_gram38_left : Option (Grid 12) := box27689_4_gram38_leftRows.map Grid.ofRows
private theorem box27689_4_gram38_left_eq : splitChild? row27689Orientation.signs box27689_4_gram38_run0 0 0 3 7 (91174383340237) false = box27689_4_gram38_left := by decide +kernel

private def box27689_4_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram38_run0 0 0 3 7 (91174383340237) true).map Grid.toRows)
private def box27689_4_gram38_right : Option (Grid 12) := box27689_4_gram38_rightRows.map Grid.ofRows
private theorem box27689_4_gram38_right_eq : splitChild? row27689Orientation.signs box27689_4_gram38_run0 0 0 3 7 (91174383340237) true = box27689_4_gram38_right := by decide +kernel

private def box27689_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram38_left.bind (run row27689Orientation.signs 10 0xb375b17575a3b573537175a343a7a38750737031))).map Grid.toRows)
private def box27689_4_gram39_run0 : Option (Grid 12) := box27689_4_gram39_run0Rows.map Grid.ofRows
private theorem box27689_4_gram39_run0_eq : (box27689_4_gram38_left.bind (run row27689Orientation.signs 10 0xb375b17575a3b573537175a343a7a38750737031)) = box27689_4_gram39_run0 := by decide +kernel

private theorem box27689_4_gram39_run : box27689_4_gram38_left.bind (run row27689Orientation.signs 10 0xb375b17575a3b573537175a343a7a38750737031) = box27689_4_gram39_run0 :=
  box27689_4_gram39_run0_eq

private def box27689_4_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram39_run0 0 0 1 7 (-53104337942648) false).map Grid.toRows)
private def box27689_4_gram39_left : Option (Grid 12) := box27689_4_gram39_leftRows.map Grid.ofRows
private theorem box27689_4_gram39_left_eq : splitChild? row27689Orientation.signs box27689_4_gram39_run0 0 0 1 7 (-53104337942648) false = box27689_4_gram39_left := by decide +kernel

private def box27689_4_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram39_run0 0 0 1 7 (-53104337942648) true).map Grid.toRows)
private def box27689_4_gram39_right : Option (Grid 12) := box27689_4_gram39_rightRows.map Grid.ofRows
private theorem box27689_4_gram39_right_eq : splitChild? row27689Orientation.signs box27689_4_gram39_run0 0 0 1 7 (-53104337942648) true = box27689_4_gram39_right := by decide +kernel

private def box27689_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram39_left.bind (run row27689Orientation.signs 32 0xb7607630762063b960b990b660b4b08496836372b072607286b176b1b2617051b490984063b864b76175b084b17475a32173b0725371b26186217621b4903270617575a3b07286b15371b26170517621b1756175217376213270617575a3b193b083b57382732173807376b253717051327061a575a35371705150314031a187b37575a38173914386715371437182717031))).map Grid.toRows)
private def box27689_4_gram40_run0 : Option (Grid 12) := box27689_4_gram40_run0Rows.map Grid.ofRows
private theorem box27689_4_gram40_run0_eq : (box27689_4_gram39_left.bind (run row27689Orientation.signs 32 0xb7607630762063b960b990b660b4b08496836372b072607286b176b1b2617051b490984063b864b76175b084b17475a32173b0725371b26186217621b4903270617575a3b07286b15371b26170517621b1756175217376213270617575a3b193b083b57382732173807376b253717051327061a575a35371705150314031a187b37575a38173914386715371437182717031)) = box27689_4_gram40_run0 := by decide +kernel

private def box27689_4_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram40_run0.bind (run row27689Orientation.signs 32 0xb7607630762063b960b990b660b4b08496836372b072607286b176b1b2617051b490984063b864b76175b084b17475a32173b0725371b26186217621b4903270617575a3b07286b15371b26170517621b175))).map Grid.toRows)
private def box27689_4_gram40_run32 : Option (Grid 12) := box27689_4_gram40_run32Rows.map Grid.ofRows
private theorem box27689_4_gram40_run32_eq : (box27689_4_gram40_run0.bind (run row27689Orientation.signs 32 0xb7607630762063b960b990b660b4b08496836372b072607286b176b1b2617051b490984063b864b76175b084b17475a32173b0725371b26186217621b4903270617575a3b07286b15371b26170517621b175)) = box27689_4_gram40_run32 := by decide +kernel

private def box27689_4_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram40_run32.bind (run row27689Orientation.signs 9 0xb7607630762063b960b990b660b4b0849683))).map Grid.toRows)
private def box27689_4_gram40_run64 : Option (Grid 12) := box27689_4_gram40_run64Rows.map Grid.ofRows
private theorem box27689_4_gram40_run64_eq : (box27689_4_gram40_run32.bind (run row27689Orientation.signs 9 0xb7607630762063b960b990b660b4b0849683)) = box27689_4_gram40_run64 := by decide +kernel

private theorem box27689_4_gram40_run : box27689_4_gram39_left.bind (run row27689Orientation.signs 73 0xb7607630762063b960b990b660b4b08496836372b072607286b176b1b2617051b490984063b864b76175b084b17475a32173b0725371b26186217621b4903270617575a3b07286b15371b26170517621b1756175217376213270617575a3b193b083b57382732173807376b253717051327061a575a35371705150314031a187b37575a38173914386715371437182717031) = box27689_4_gram40_run64 :=
  run_from_eq row27689Orientation.signs 32 41 0xb7607630762063b960b990b660b4b08496836372b072607286b176b1b2617051b490984063b864b76175b084b17475a32173b0725371b26186217621b4903270617575a3b07286b15371b26170517621b1756175217376213270617575a3b193b083b57382732173807376b253717051327061a575a35371705150314031a187b37575a38173914386715371437182717031 box27689_4_gram40_run0_eq (run_from_eq row27689Orientation.signs 32 9 0xb7607630762063b960b990b660b4b08496836372b072607286b176b1b2617051b490984063b864b76175b084b17475a32173b0725371b26186217621b4903270617575a3b07286b15371b26170517621b175 box27689_4_gram40_run32_eq (box27689_4_gram40_run64_eq))

def box27689_4_gram40 : Tree 12 := .close 73 0xb7607630762063b960b990b660b4b08496836372b072607286b176b1b2617051b490984063b864b76175b084b17475a32173b0725371b26186217621b4903270617575a3b07286b15371b26170517621b1756175217376213270617575a3b193b083b57382732173807376b253717051327061a575a35371705150314031a187b37575a38173914386715371437182717031
private theorem box27689_4_gram40_checked : box27689_4_gram40.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram39_left = true :=
  Tree.checkToFrom_close_eq box27689_4_gram40_run (by decide +kernel)

private def box27689_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram39_right.bind (run row27689Orientation.signs 32 0x312032b721b7b375b265b584b18452a3b562547132a0b49085a784a752b6b265b072b56252b6b26575a352a3b083b273a273a471537132a052b6b37575a3b273a273b57185715371a051503140313270a187b175a175b17381738073437170517031))).map Grid.toRows)
private def box27689_4_gram41_run0 : Option (Grid 12) := box27689_4_gram41_run0Rows.map Grid.ofRows
private theorem box27689_4_gram41_run0_eq : (box27689_4_gram39_right.bind (run row27689Orientation.signs 32 0x312032b721b7b375b265b584b18452a3b562547132a0b49085a784a752b6b265b072b56252b6b26575a352a3b083b273a273a471537132a052b6b37575a3b273a273b57185715371a051503140313270a187b175a175b17381738073437170517031)) = box27689_4_gram41_run0 := by decide +kernel

private def box27689_4_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram41_run0.bind (run row27689Orientation.signs 17 0x312032b721b7b375b265b584b18452a3b562547132a0b49085a784a752b6b265b072))).map Grid.toRows)
private def box27689_4_gram41_run32 : Option (Grid 12) := box27689_4_gram41_run32Rows.map Grid.ofRows
private theorem box27689_4_gram41_run32_eq : (box27689_4_gram41_run0.bind (run row27689Orientation.signs 17 0x312032b721b7b375b265b584b18452a3b562547132a0b49085a784a752b6b265b072)) = box27689_4_gram41_run32 := by decide +kernel

private theorem box27689_4_gram41_run : box27689_4_gram39_right.bind (run row27689Orientation.signs 49 0x312032b721b7b375b265b584b18452a3b562547132a0b49085a784a752b6b265b072b56252b6b26575a352a3b083b273a273a471537132a052b6b37575a3b273a273b57185715371a051503140313270a187b175a175b17381738073437170517031) = box27689_4_gram41_run32 :=
  run_from_eq row27689Orientation.signs 32 17 0x312032b721b7b375b265b584b18452a3b562547132a0b49085a784a752b6b265b072b56252b6b26575a352a3b083b273a273a471537132a052b6b37575a3b273a273b57185715371a051503140313270a187b175a175b17381738073437170517031 box27689_4_gram41_run0_eq (box27689_4_gram41_run32_eq)

def box27689_4_gram41 : Tree 12 := .close 49 0x312032b721b7b375b265b584b18452a3b562547132a0b49085a784a752b6b265b072b56252b6b26575a352a3b083b273a273a471537132a052b6b37575a3b273a273b57185715371a051503140313270a187b175a175b17381738073437170517031
private theorem box27689_4_gram41_checked : box27689_4_gram41.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram39_right = true :=
  Tree.checkToFrom_close_eq box27689_4_gram41_run (by decide +kernel)

def box27689_4_gram39 : Tree 12 := .split 10 0xb375b17575a3b573537175a343a7a38750737031 1 7 (-53104337942648) box27689_4_gram40 box27689_4_gram41
private theorem box27689_4_gram39_checked : box27689_4_gram39.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram38_left = true :=
  Tree.checkToFrom_split_eq box27689_4_gram39_run box27689_4_gram39_left_eq box27689_4_gram39_right_eq box27689_4_gram40_checked box27689_4_gram41_checked

private def box27689_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram38_right.bind (run row27689Orientation.signs 12 0x827332a061a575a354715371a051a387a187817350737031))).map Grid.toRows)
private def box27689_4_gram42_run0 : Option (Grid 12) := box27689_4_gram42_run0Rows.map Grid.ofRows
private theorem box27689_4_gram42_run0_eq : (box27689_4_gram38_right.bind (run row27689Orientation.signs 12 0x827332a061a575a354715371a051a387a187817350737031)) = box27689_4_gram42_run0 := by decide +kernel

private theorem box27689_4_gram42_run : box27689_4_gram38_right.bind (run row27689Orientation.signs 12 0x827332a061a575a354715371a051a387a187817350737031) = box27689_4_gram42_run0 :=
  box27689_4_gram42_run0_eq

private def box27689_4_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram42_run0 0 0 1 7 (-53104337942648) false).map Grid.toRows)
private def box27689_4_gram42_left : Option (Grid 12) := box27689_4_gram42_leftRows.map Grid.ofRows
private theorem box27689_4_gram42_left_eq : splitChild? row27689Orientation.signs box27689_4_gram42_run0 0 0 1 7 (-53104337942648) false = box27689_4_gram42_left := by decide +kernel

private def box27689_4_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram42_run0 0 0 1 7 (-53104337942648) true).map Grid.toRows)
private def box27689_4_gram42_right : Option (Grid 12) := box27689_4_gram42_rightRows.map Grid.ofRows
private theorem box27689_4_gram42_right_eq : splitChild? row27689Orientation.signs box27689_4_gram42_run0 0 0 1 7 (-53104337942648) true = box27689_4_gram42_right := by decide +kernel

private def box27689_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram42_left.bind (run row27689Orientation.signs 32 0x81b6b1768675617575a3b193857391435371735143517621218085a7a387b375617575a38273807354715371735170515031327075a35371437182713271705170315031))).map Grid.toRows)
private def box27689_4_gram43_run0 : Option (Grid 12) := box27689_4_gram43_run0Rows.map Grid.ofRows
private theorem box27689_4_gram43_run0_eq : (box27689_4_gram42_left.bind (run row27689Orientation.signs 32 0x81b6b1768675617575a3b193857391435371735143517621218085a7a387b375617575a38273807354715371735170515031327075a35371437182713271705170315031)) = box27689_4_gram43_run0 := by decide +kernel

private def box27689_4_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram43_run0.bind (run row27689Orientation.signs 2 0x81b6b176))).map Grid.toRows)
private def box27689_4_gram43_run32 : Option (Grid 12) := box27689_4_gram43_run32Rows.map Grid.ofRows
private theorem box27689_4_gram43_run32_eq : (box27689_4_gram43_run0.bind (run row27689Orientation.signs 2 0x81b6b176)) = box27689_4_gram43_run32 := by decide +kernel

private theorem box27689_4_gram43_run : box27689_4_gram42_left.bind (run row27689Orientation.signs 34 0x81b6b1768675617575a3b193857391435371735143517621218085a7a387b375617575a38273807354715371735170515031327075a35371437182713271705170315031) = box27689_4_gram43_run32 :=
  run_from_eq row27689Orientation.signs 32 2 0x81b6b1768675617575a3b193857391435371735143517621218085a7a387b375617575a38273807354715371735170515031327075a35371437182713271705170315031 box27689_4_gram43_run0_eq (box27689_4_gram43_run32_eq)

def box27689_4_gram43 : Tree 12 := .close 34 0x81b6b1768675617575a3b193857391435371735143517621218085a7a387b375617575a38273807354715371735170515031327075a35371437182713271705170315031
private theorem box27689_4_gram43_checked : box27689_4_gram43.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram42_left = true :=
  Tree.checkToFrom_close_eq box27689_4_gram43_run (by decide +kernel)

private def box27689_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram42_right.bind (run row27689Orientation.signs 24 0xb094b072b781b481b261b1766175b493b193b083403176212180b375617575a381738073914353714371435170517031))).map Grid.toRows)
private def box27689_4_gram44_run0 : Option (Grid 12) := box27689_4_gram44_run0Rows.map Grid.ofRows
private theorem box27689_4_gram44_run0_eq : (box27689_4_gram42_right.bind (run row27689Orientation.signs 24 0xb094b072b781b481b261b1766175b493b193b083403176212180b375617575a381738073914353714371435170517031)) = box27689_4_gram44_run0 := by decide +kernel

private theorem box27689_4_gram44_run : box27689_4_gram42_right.bind (run row27689Orientation.signs 24 0xb094b072b781b481b261b1766175b493b193b083403176212180b375617575a381738073914353714371435170517031) = box27689_4_gram44_run0 :=
  box27689_4_gram44_run0_eq

def box27689_4_gram44 : Tree 12 := .close 24 0xb094b072b781b481b261b1766175b493b193b083403176212180b375617575a381738073914353714371435170517031
private theorem box27689_4_gram44_checked : box27689_4_gram44.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram42_right = true :=
  Tree.checkToFrom_close_eq box27689_4_gram44_run (by decide +kernel)

def box27689_4_gram42 : Tree 12 := .split 12 0x827332a061a575a354715371a051a387a187817350737031 1 7 (-53104337942648) box27689_4_gram43 box27689_4_gram44
private theorem box27689_4_gram42_checked : box27689_4_gram42.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram38_right = true :=
  Tree.checkToFrom_split_eq box27689_4_gram42_run box27689_4_gram42_left_eq box27689_4_gram42_right_eq box27689_4_gram43_checked box27689_4_gram44_checked

def box27689_4_gram38 : Tree 12 := .split 5 0xa47175a375a1a1878271 3 7 (91174383340237) box27689_4_gram39 box27689_4_gram42
private theorem box27689_4_gram38_checked : box27689_4_gram38.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram37_left = true :=
  Tree.checkToFrom_split_eq box27689_4_gram38_run box27689_4_gram38_left_eq box27689_4_gram38_right_eq box27689_4_gram39_checked box27689_4_gram42_checked

private def box27689_4_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram37_right.bind (run row27689Orientation.signs 9 0xb193a031a187b375817475a3914343717541))).map Grid.toRows)
private def box27689_4_gram45_run0 : Option (Grid 12) := box27689_4_gram45_run0Rows.map Grid.ofRows
private theorem box27689_4_gram45_run0_eq : (box27689_4_gram37_right.bind (run row27689Orientation.signs 9 0xb193a031a187b375817475a3914343717541)) = box27689_4_gram45_run0 := by decide +kernel

private theorem box27689_4_gram45_run : box27689_4_gram37_right.bind (run row27689Orientation.signs 9 0xb193a031a187b375817475a3914343717541) = box27689_4_gram45_run0 :=
  box27689_4_gram45_run0_eq

private def box27689_4_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram45_run0 0 0 3 7 (91174383340237) false).map Grid.toRows)
private def box27689_4_gram45_left : Option (Grid 12) := box27689_4_gram45_leftRows.map Grid.ofRows
private theorem box27689_4_gram45_left_eq : splitChild? row27689Orientation.signs box27689_4_gram45_run0 0 0 3 7 (91174383340237) false = box27689_4_gram45_left := by decide +kernel

private def box27689_4_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram45_run0 0 0 3 7 (91174383340237) true).map Grid.toRows)
private def box27689_4_gram45_right : Option (Grid 12) := box27689_4_gram45_rightRows.map Grid.ofRows
private theorem box27689_4_gram45_right_eq : splitChild? row27689Orientation.signs box27689_4_gram45_run0 0 0 3 7 (91174383340237) true = box27689_4_gram45_right := by decide +kernel

private def box27689_4_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram45_left.bind (run row27689Orientation.signs 32 0x312032b721b7b375b265b18452a3a273b56232a0b49052b6b26552a3b083b273a273b072a0515031403132a052b6b375b26575a3b273a27352735073b5715371a051503132a043a752b6b375a17575a3b273a2735073b571a471537132a0b375b17575a3a273a073b57153713270a387a18775a3b1738173807353717031))).map Grid.toRows)
private def box27689_4_gram46_run0 : Option (Grid 12) := box27689_4_gram46_run0Rows.map Grid.ofRows
private theorem box27689_4_gram46_run0_eq : (box27689_4_gram45_left.bind (run row27689Orientation.signs 32 0x312032b721b7b375b265b18452a3a273b56232a0b49052b6b26552a3b083b273a273b072a0515031403132a052b6b375b26575a3b273a27352735073b5715371a051503132a043a752b6b375a17575a3b273a2735073b571a471537132a0b375b17575a3a273a073b57153713270a387a18775a3b1738173807353717031)) = box27689_4_gram46_run0 := by decide +kernel

private def box27689_4_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram46_run0.bind (run row27689Orientation.signs 31 0x312032b721b7b375b265b18452a3a273b56232a0b49052b6b26552a3b083b273a273b072a0515031403132a052b6b375b26575a3b273a27352735073b571))).map Grid.toRows)
private def box27689_4_gram46_run32 : Option (Grid 12) := box27689_4_gram46_run32Rows.map Grid.ofRows
private theorem box27689_4_gram46_run32_eq : (box27689_4_gram46_run0.bind (run row27689Orientation.signs 31 0x312032b721b7b375b265b18452a3a273b56232a0b49052b6b26552a3b083b273a273b072a0515031403132a052b6b375b26575a3b273a27352735073b571)) = box27689_4_gram46_run32 := by decide +kernel

private theorem box27689_4_gram46_run : box27689_4_gram45_left.bind (run row27689Orientation.signs 63 0x312032b721b7b375b265b18452a3a273b56232a0b49052b6b26552a3b083b273a273b072a0515031403132a052b6b375b26575a3b273a27352735073b5715371a051503132a043a752b6b375a17575a3b273a2735073b571a471537132a0b375b17575a3a273a073b57153713270a387a18775a3b1738173807353717031) = box27689_4_gram46_run32 :=
  run_from_eq row27689Orientation.signs 32 31 0x312032b721b7b375b265b18452a3a273b56232a0b49052b6b26552a3b083b273a273b072a0515031403132a052b6b375b26575a3b273a27352735073b5715371a051503132a043a752b6b375a17575a3b273a2735073b571a471537132a0b375b17575a3a273a073b57153713270a387a18775a3b1738173807353717031 box27689_4_gram46_run0_eq (box27689_4_gram46_run32_eq)

def box27689_4_gram46 : Tree 12 := .close 63 0x312032b721b7b375b265b18452a3a273b56232a0b49052b6b26552a3b083b273a273b072a0515031403132a052b6b375b26575a3b273a27352735073b5715371a051503132a043a752b6b375a17575a3b273a2735073b571a471537132a0b375b17575a3a273a073b57153713270a387a18775a3b1738173807353717031
private theorem box27689_4_gram46_checked : box27689_4_gram46.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram45_left = true :=
  Tree.checkToFrom_close_eq box27689_4_gram46_run (by decide +kernel)

private def box27689_4_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram45_right.bind (run row27689Orientation.signs 28 0xb193213061758273403132a0a051504343a761a5b375a17575a354a3a073914354a15481a4718471a051a387a18781738073507343717031))).map Grid.toRows)
private def box27689_4_gram47_run0 : Option (Grid 12) := box27689_4_gram47_run0Rows.map Grid.ofRows
private theorem box27689_4_gram47_run0_eq : (box27689_4_gram45_right.bind (run row27689Orientation.signs 28 0xb193213061758273403132a0a051504343a761a5b375a17575a354a3a073914354a15481a4718471a051a387a18781738073507343717031)) = box27689_4_gram47_run0 := by decide +kernel

private theorem box27689_4_gram47_run : box27689_4_gram45_right.bind (run row27689Orientation.signs 28 0xb193213061758273403132a0a051504343a761a5b375a17575a354a3a073914354a15481a4718471a051a387a18781738073507343717031) = box27689_4_gram47_run0 :=
  box27689_4_gram47_run0_eq

private def box27689_4_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram47_run0 0 0 1 7 (-29638072599490) false).map Grid.toRows)
private def box27689_4_gram47_left : Option (Grid 12) := box27689_4_gram47_leftRows.map Grid.ofRows
private theorem box27689_4_gram47_left_eq : splitChild? row27689Orientation.signs box27689_4_gram47_run0 0 0 1 7 (-29638072599490) false = box27689_4_gram47_left := by decide +kernel

private def box27689_4_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_4_gram47_run0 0 0 1 7 (-29638072599490) true).map Grid.toRows)
private def box27689_4_gram47_right : Option (Grid 12) := box27689_4_gram47_rightRows.map Grid.ofRows
private theorem box27689_4_gram47_right_eq : splitChild? row27689Orientation.signs box27689_4_gram47_run0 0 0 1 7 (-29638072599490) true = box27689_4_gram47_right := by decide +kernel

private def box27689_4_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram47_left.bind (run row27689Orientation.signs 30 0x85b995b7b57697a395a375a3b78185715371954176212180a9409840b175617575a3817380739143a0438043b5718471547153714371827170317621))).map Grid.toRows)
private def box27689_4_gram48_run0 : Option (Grid 12) := box27689_4_gram48_run0Rows.map Grid.ofRows
private theorem box27689_4_gram48_run0_eq : (box27689_4_gram47_left.bind (run row27689Orientation.signs 30 0x85b995b7b57697a395a375a3b78185715371954176212180a9409840b175617575a3817380739143a0438043b5718471547153714371827170317621)) = box27689_4_gram48_run0 := by decide +kernel

private theorem box27689_4_gram48_run : box27689_4_gram47_left.bind (run row27689Orientation.signs 30 0x85b995b7b57697a395a375a3b78185715371954176212180a9409840b175617575a3817380739143a0438043b5718471547153714371827170317621) = box27689_4_gram48_run0 :=
  box27689_4_gram48_run0_eq

def box27689_4_gram48 : Tree 12 := .close 30 0x85b995b7b57697a395a375a3b78185715371954176212180a9409840b175617575a3817380739143a0438043b5718471547153714371827170317621
private theorem box27689_4_gram48_checked : box27689_4_gram48.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram47_left = true :=
  Tree.checkToFrom_close_eq box27689_4_gram48_run (by decide +kernel)

private def box27689_4_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_4_gram47_right.bind (run row27689Orientation.signs 2 0x81748173))).map Grid.toRows)
private def box27689_4_gram49_run0 : Option (Grid 12) := box27689_4_gram49_run0Rows.map Grid.ofRows
private theorem box27689_4_gram49_run0_eq : (box27689_4_gram47_right.bind (run row27689Orientation.signs 2 0x81748173)) = box27689_4_gram49_run0 := by decide +kernel

private theorem box27689_4_gram49_run : box27689_4_gram47_right.bind (run row27689Orientation.signs 2 0x81748173) = box27689_4_gram49_run0 :=
  box27689_4_gram49_run0_eq

def box27689_4_gram49 : Tree 12 := .close 2 0x81748173
private theorem box27689_4_gram49_checked : box27689_4_gram49.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram47_right = true :=
  Tree.checkToFrom_close_eq box27689_4_gram49_run (by decide +kernel)

def box27689_4_gram47 : Tree 12 := .split 28 0xb193213061758273403132a0a051504343a761a5b375a17575a354a3a073914354a15481a4718471a051a387a18781738073507343717031 1 7 (-29638072599490) box27689_4_gram48 box27689_4_gram49
private theorem box27689_4_gram47_checked : box27689_4_gram47.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram45_right = true :=
  Tree.checkToFrom_split_eq box27689_4_gram47_run box27689_4_gram47_left_eq box27689_4_gram47_right_eq box27689_4_gram48_checked box27689_4_gram49_checked

def box27689_4_gram45 : Tree 12 := .split 9 0xb193a031a187b375817475a3914343717541 3 7 (91174383340237) box27689_4_gram46 box27689_4_gram47
private theorem box27689_4_gram45_checked : box27689_4_gram45.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram37_right = true :=
  Tree.checkToFrom_split_eq box27689_4_gram45_run box27689_4_gram45_left_eq box27689_4_gram45_right_eq box27689_4_gram46_checked box27689_4_gram47_checked

def box27689_4_gram37 : Tree 12 := .split 1 0xa387 1 7 (-41371205271069) box27689_4_gram38 box27689_4_gram45
private theorem box27689_4_gram37_checked : box27689_4_gram37.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram29_right = true :=
  Tree.checkToFrom_split_eq box27689_4_gram37_run box27689_4_gram37_left_eq box27689_4_gram37_right_eq box27689_4_gram38_checked box27689_4_gram45_checked

def box27689_4_gram29 : Tree 12 := .split 1 0xa187 3 7 (68282247473649) box27689_4_gram30 box27689_4_gram37
private theorem box27689_4_gram29_checked : box27689_4_gram29.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box27689_4_gram29_run box27689_4_gram29_left_eq box27689_4_gram29_right_eq box27689_4_gram30_checked box27689_4_gram37_checked

def box27689_4_gram5 : Tree 12 := .split 0 0x0 1 7 (-64837470614227) box27689_4_gram6 box27689_4_gram29
theorem box27689_4_gram5_checked : box27689_4_gram5.checkToFrom row27689Orientation.signs (fun _ => false) box27689_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box27689_4_gram5_run box27689_4_gram5_left_eq box27689_4_gram5_right_eq box27689_4_gram6_checked box27689_4_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
