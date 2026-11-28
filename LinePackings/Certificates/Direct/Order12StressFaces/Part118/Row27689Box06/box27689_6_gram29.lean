module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box06.Bounds

/-! # Gram checks for row 27689 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27689_6_gram29_run : box27689_6_gram5_right.bind (run row27689Orientation.signs 0 0x0) = box27689_6_gram5_right :=
  run_from_zero row27689Orientation.signs 0 box27689_6_gram5_right

private def box27689_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram5_right 0 0 3 7 (69984104083915) false).map Grid.toRows)
private def box27689_6_gram29_left : Option (Grid 12) := box27689_6_gram29_leftRows.map Grid.ofRows
private theorem box27689_6_gram29_left_eq : splitChild? row27689Orientation.signs box27689_6_gram5_right 0 0 3 7 (69984104083915) false = box27689_6_gram29_left := by decide +kernel

private def box27689_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram5_right 0 0 3 7 (69984104083915) true).map Grid.toRows)
private def box27689_6_gram29_right : Option (Grid 12) := box27689_6_gram29_rightRows.map Grid.ofRows
private theorem box27689_6_gram29_right_eq : splitChild? row27689Orientation.signs box27689_6_gram5_right 0 0 3 7 (69984104083915) true = box27689_6_gram29_right := by decide +kernel

private def box27689_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram29_left.bind (run row27689Orientation.signs 5 0xb173b175b573b38775a3))).map Grid.toRows)
private def box27689_6_gram30_run0 : Option (Grid 12) := box27689_6_gram30_run0Rows.map Grid.ofRows
private theorem box27689_6_gram30_run0_eq : (box27689_6_gram29_left.bind (run row27689Orientation.signs 5 0xb173b175b573b38775a3)) = box27689_6_gram30_run0 := by decide +kernel

private theorem box27689_6_gram30_run : box27689_6_gram29_left.bind (run row27689Orientation.signs 5 0xb173b175b573b38775a3) = box27689_6_gram30_run0 :=
  box27689_6_gram30_run0_eq

private def box27689_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram30_run0 0 0 1 7 (-43352836386112) false).map Grid.toRows)
private def box27689_6_gram30_left : Option (Grid 12) := box27689_6_gram30_leftRows.map Grid.ofRows
private theorem box27689_6_gram30_left_eq : splitChild? row27689Orientation.signs box27689_6_gram30_run0 0 0 1 7 (-43352836386112) false = box27689_6_gram30_left := by decide +kernel

private def box27689_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram30_run0 0 0 1 7 (-43352836386112) true).map Grid.toRows)
private def box27689_6_gram30_right : Option (Grid 12) := box27689_6_gram30_rightRows.map Grid.ofRows
private theorem box27689_6_gram30_right_eq : splitChild? row27689Orientation.signs box27689_6_gram30_run0 0 0 1 7 (-43352836386112) true = box27689_6_gram30_right := by decide +kernel

private def box27689_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram30_left.bind (run row27689Orientation.signs 12 0xb49040314371213043a7a4713270a187b0838073b4717031))).map Grid.toRows)
private def box27689_6_gram31_run0 : Option (Grid 12) := box27689_6_gram31_run0Rows.map Grid.ofRows
private theorem box27689_6_gram31_run0_eq : (box27689_6_gram30_left.bind (run row27689Orientation.signs 12 0xb49040314371213043a7a4713270a187b0838073b4717031)) = box27689_6_gram31_run0 := by decide +kernel

private theorem box27689_6_gram31_run : box27689_6_gram30_left.bind (run row27689Orientation.signs 12 0xb49040314371213043a7a4713270a187b0838073b4717031) = box27689_6_gram31_run0 :=
  box27689_6_gram31_run0_eq

private def box27689_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram31_run0 0 0 3 7 (47252465683394) false).map Grid.toRows)
private def box27689_6_gram31_left : Option (Grid 12) := box27689_6_gram31_leftRows.map Grid.ofRows
private theorem box27689_6_gram31_left_eq : splitChild? row27689Orientation.signs box27689_6_gram31_run0 0 0 3 7 (47252465683394) false = box27689_6_gram31_left := by decide +kernel

private def box27689_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram31_run0 0 0 3 7 (47252465683394) true).map Grid.toRows)
private def box27689_6_gram31_right : Option (Grid 12) := box27689_6_gram31_rightRows.map Grid.ofRows
private theorem box27689_6_gram31_right_eq : splitChild? row27689Orientation.signs box27689_6_gram31_run0 0 0 3 7 (47252465683394) true = box27689_6_gram31_right := by decide +kernel

private def box27689_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram31_left.bind (run row27689Orientation.signs 32 0x217575a3715321535372a35273527532537152b6b573b273a273527375325371321052b675a3b573b2732173537121303210a3b8b39475a321735371b49021303210b083ba732173403132702130321043b9b38721738073437170313270))).map Grid.toRows)
private def box27689_6_gram32_run0 : Option (Grid 12) := box27689_6_gram32_run0Rows.map Grid.ofRows
private theorem box27689_6_gram32_run0_eq : (box27689_6_gram31_left.bind (run row27689Orientation.signs 32 0x217575a3715321535372a35273527532537152b6b573b273a273527375325371321052b675a3b573b2732173537121303210a3b8b39475a321735371b49021303210b083ba732173403132702130321043b9b38721738073437170313270)) = box27689_6_gram32_run0 := by decide +kernel

private def box27689_6_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram32_run0.bind (run row27689Orientation.signs 15 0x217575a3715321535372a35273527532537152b6b573b273a27352737532))).map Grid.toRows)
private def box27689_6_gram32_run32 : Option (Grid 12) := box27689_6_gram32_run32Rows.map Grid.ofRows
private theorem box27689_6_gram32_run32_eq : (box27689_6_gram32_run0.bind (run row27689Orientation.signs 15 0x217575a3715321535372a35273527532537152b6b573b273a27352737532)) = box27689_6_gram32_run32 := by decide +kernel

private theorem box27689_6_gram32_run : box27689_6_gram31_left.bind (run row27689Orientation.signs 47 0x217575a3715321535372a35273527532537152b6b573b273a273527375325371321052b675a3b573b2732173537121303210a3b8b39475a321735371b49021303210b083ba732173403132702130321043b9b38721738073437170313270) = box27689_6_gram32_run32 :=
  run_from_eq row27689Orientation.signs 32 15 0x217575a3715321535372a35273527532537152b6b573b273a273527375325371321052b675a3b573b2732173537121303210a3b8b39475a321735371b49021303210b083ba732173403132702130321043b9b38721738073437170313270 box27689_6_gram32_run0_eq (box27689_6_gram32_run32_eq)

def box27689_6_gram32 : Tree 12 := .close 47 0x217575a3715321535372a35273527532537152b6b573b273a273527375325371321052b675a3b573b2732173537121303210a3b8b39475a321735371b49021303210b083ba732173403132702130321043b9b38721738073437170313270
private theorem box27689_6_gram32_checked : box27689_6_gram32.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram31_left = true :=
  Tree.checkToFrom_close_eq box27689_6_gram32_run (by decide +kernel)

private def box27689_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram31_right.bind (run row27689Orientation.signs 2 0x75a3a387))).map Grid.toRows)
private def box27689_6_gram33_run0 : Option (Grid 12) := box27689_6_gram33_run0Rows.map Grid.ofRows
private theorem box27689_6_gram33_run0_eq : (box27689_6_gram31_right.bind (run row27689Orientation.signs 2 0x75a3a387)) = box27689_6_gram33_run0 := by decide +kernel

private theorem box27689_6_gram33_run : box27689_6_gram31_right.bind (run row27689Orientation.signs 2 0x75a3a387) = box27689_6_gram33_run0 :=
  box27689_6_gram33_run0_eq

private def box27689_6_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram33_run0 0 0 1 7 (-54997200536179) false).map Grid.toRows)
private def box27689_6_gram33_left : Option (Grid 12) := box27689_6_gram33_leftRows.map Grid.ofRows
private theorem box27689_6_gram33_left_eq : splitChild? row27689Orientation.signs box27689_6_gram33_run0 0 0 1 7 (-54997200536179) false = box27689_6_gram33_left := by decide +kernel

private def box27689_6_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram33_run0 0 0 1 7 (-54997200536179) true).map Grid.toRows)
private def box27689_6_gram33_right : Option (Grid 12) := box27689_6_gram33_rightRows.map Grid.ofRows
private theorem box27689_6_gram33_right_eq : splitChild? row27689Orientation.signs box27689_6_gram33_run0 0 0 1 7 (-54997200536179) true = box27689_6_gram33_right := by decide +kernel

private theorem box27689_6_gram34_run : box27689_6_gram33_left.bind (run row27689Orientation.signs 0 0x0) = box27689_6_gram33_left :=
  run_from_zero row27689Orientation.signs 0 box27689_6_gram33_left

private def box27689_6_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram33_left 0 0 3 7 (58618284883654) false).map Grid.toRows)
private def box27689_6_gram34_left : Option (Grid 12) := box27689_6_gram34_leftRows.map Grid.ofRows
private theorem box27689_6_gram34_left_eq : splitChild? row27689Orientation.signs box27689_6_gram33_left 0 0 3 7 (58618284883654) false = box27689_6_gram34_left := by decide +kernel

private def box27689_6_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram33_left 0 0 3 7 (58618284883654) true).map Grid.toRows)
private def box27689_6_gram34_right : Option (Grid 12) := box27689_6_gram34_rightRows.map Grid.ofRows
private theorem box27689_6_gram34_right_eq : splitChild? row27689Orientation.signs box27689_6_gram33_left 0 0 3 7 (58618284883654) true = box27689_6_gram34_right := by decide +kernel

private def box27689_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram34_left.bind (run row27689Orientation.signs 11 0x52b652a3b273a273b57153713270b387a387b1737031))).map Grid.toRows)
private def box27689_6_gram35_run0 : Option (Grid 12) := box27689_6_gram35_run0Rows.map Grid.ofRows
private theorem box27689_6_gram35_run0_eq : (box27689_6_gram34_left.bind (run row27689Orientation.signs 11 0x52b652a3b273a273b57153713270b387a387b1737031)) = box27689_6_gram35_run0 := by decide +kernel

private theorem box27689_6_gram35_run : box27689_6_gram34_left.bind (run row27689Orientation.signs 11 0x52b652a3b273a273b57153713270b387a387b1737031) = box27689_6_gram35_run0 :=
  box27689_6_gram35_run0_eq

def box27689_6_gram35 : Tree 12 := .close 11 0x52b652a3b273a273b57153713270b387a387b1737031
private theorem box27689_6_gram35_checked : box27689_6_gram35.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram34_left = true :=
  Tree.checkToFrom_close_eq box27689_6_gram35_run (by decide +kernel)

private def box27689_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram34_right.bind (run row27689Orientation.signs 13 0x715252b675a352a3b273a27321733270b387a387b57353717031))).map Grid.toRows)
private def box27689_6_gram36_run0 : Option (Grid 12) := box27689_6_gram36_run0Rows.map Grid.ofRows
private theorem box27689_6_gram36_run0_eq : (box27689_6_gram34_right.bind (run row27689Orientation.signs 13 0x715252b675a352a3b273a27321733270b387a387b57353717031)) = box27689_6_gram36_run0 := by decide +kernel

private theorem box27689_6_gram36_run : box27689_6_gram34_right.bind (run row27689Orientation.signs 13 0x715252b675a352a3b273a27321733270b387a387b57353717031) = box27689_6_gram36_run0 :=
  box27689_6_gram36_run0_eq

def box27689_6_gram36 : Tree 12 := .close 13 0x715252b675a352a3b273a27321733270b387a387b57353717031
private theorem box27689_6_gram36_checked : box27689_6_gram36.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram34_right = true :=
  Tree.checkToFrom_close_eq box27689_6_gram36_run (by decide +kernel)

def box27689_6_gram34 : Tree 12 := .split 0 0x0 3 7 (58618284883654) box27689_6_gram35 box27689_6_gram36
private theorem box27689_6_gram34_checked : box27689_6_gram34.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram33_left = true :=
  Tree.checkToFrom_split_eq box27689_6_gram34_run box27689_6_gram34_left_eq box27689_6_gram34_right_eq box27689_6_gram35_checked box27689_6_gram36_checked

private def box27689_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram33_right.bind (run row27689Orientation.signs 32 0x52b6b2735273b3723275b265327052b675a3b273b5715371705150313270b37575a35273b173b571537170515041503140313270b375b17575a35471537143717031))).map Grid.toRows)
private def box27689_6_gram37_run0 : Option (Grid 12) := box27689_6_gram37_run0Rows.map Grid.ofRows
private theorem box27689_6_gram37_run0_eq : (box27689_6_gram33_right.bind (run row27689Orientation.signs 32 0x52b6b2735273b3723275b265327052b675a3b273b5715371705150313270b37575a35273b173b571537170515041503140313270b375b17575a35471537143717031)) = box27689_6_gram37_run0 := by decide +kernel

private def box27689_6_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram37_run0.bind (run row27689Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27689_6_gram37_run32 : Option (Grid 12) := box27689_6_gram37_run32Rows.map Grid.ofRows
private theorem box27689_6_gram37_run32_eq : (box27689_6_gram37_run0.bind (run row27689Orientation.signs 1 0x52b6)) = box27689_6_gram37_run32 := by decide +kernel

private theorem box27689_6_gram37_run : box27689_6_gram33_right.bind (run row27689Orientation.signs 33 0x52b6b2735273b3723275b265327052b675a3b273b5715371705150313270b37575a35273b173b571537170515041503140313270b375b17575a35471537143717031) = box27689_6_gram37_run32 :=
  run_from_eq row27689Orientation.signs 32 1 0x52b6b2735273b3723275b265327052b675a3b273b5715371705150313270b37575a35273b173b571537170515041503140313270b375b17575a35471537143717031 box27689_6_gram37_run0_eq (box27689_6_gram37_run32_eq)

def box27689_6_gram37 : Tree 12 := .close 33 0x52b6b2735273b3723275b265327052b675a3b273b5715371705150313270b37575a35273b173b571537170515041503140313270b375b17575a35471537143717031
private theorem box27689_6_gram37_checked : box27689_6_gram37.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram33_right = true :=
  Tree.checkToFrom_close_eq box27689_6_gram37_run (by decide +kernel)

def box27689_6_gram33 : Tree 12 := .split 2 0x75a3a387 1 7 (-54997200536179) box27689_6_gram34 box27689_6_gram37
private theorem box27689_6_gram33_checked : box27689_6_gram33.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram31_right = true :=
  Tree.checkToFrom_split_eq box27689_6_gram33_run box27689_6_gram33_left_eq box27689_6_gram33_right_eq box27689_6_gram34_checked box27689_6_gram37_checked

def box27689_6_gram31 : Tree 12 := .split 12 0xb49040314371213043a7a4713270a187b0838073b4717031 3 7 (47252465683394) box27689_6_gram32 box27689_6_gram33
private theorem box27689_6_gram31_checked : box27689_6_gram31.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram30_left = true :=
  Tree.checkToFrom_split_eq box27689_6_gram31_run box27689_6_gram31_left_eq box27689_6_gram31_right_eq box27689_6_gram32_checked box27689_6_gram33_checked

private def box27689_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram30_right.bind (run row27689Orientation.signs 18 0x2173b5712130321075a3b173217321303210b17521732130321021733270a18753717031))).map Grid.toRows)
private def box27689_6_gram38_run0 : Option (Grid 12) := box27689_6_gram38_run0Rows.map Grid.ofRows
private theorem box27689_6_gram38_run0_eq : (box27689_6_gram30_right.bind (run row27689Orientation.signs 18 0x2173b5712130321075a3b173217321303210b17521732130321021733270a18753717031)) = box27689_6_gram38_run0 := by decide +kernel

private theorem box27689_6_gram38_run : box27689_6_gram30_right.bind (run row27689Orientation.signs 18 0x2173b5712130321075a3b173217321303210b17521732130321021733270a18753717031) = box27689_6_gram38_run0 :=
  box27689_6_gram38_run0_eq

private def box27689_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram38_run0 0 0 3 7 (47252465683394) false).map Grid.toRows)
private def box27689_6_gram38_left : Option (Grid 12) := box27689_6_gram38_leftRows.map Grid.ofRows
private theorem box27689_6_gram38_left_eq : splitChild? row27689Orientation.signs box27689_6_gram38_run0 0 0 3 7 (47252465683394) false = box27689_6_gram38_left := by decide +kernel

private def box27689_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram38_run0 0 0 3 7 (47252465683394) true).map Grid.toRows)
private def box27689_6_gram38_right : Option (Grid 12) := box27689_6_gram38_rightRows.map Grid.ofRows
private theorem box27689_6_gram38_right_eq : splitChild? row27689Orientation.signs box27689_6_gram38_run0 0 0 3 7 (47252465683394) true = box27689_6_gram38_right := by decide +kernel

private def box27689_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram38_left.bind (run row27689Orientation.signs 11 0x7532321052b675a3b573b27352732173b37153713210))).map Grid.toRows)
private def box27689_6_gram39_run0 : Option (Grid 12) := box27689_6_gram39_run0Rows.map Grid.ofRows
private theorem box27689_6_gram39_run0_eq : (box27689_6_gram38_left.bind (run row27689Orientation.signs 11 0x7532321052b675a3b573b27352732173b37153713210)) = box27689_6_gram39_run0 := by decide +kernel

private theorem box27689_6_gram39_run : box27689_6_gram38_left.bind (run row27689Orientation.signs 11 0x7532321052b675a3b573b27352732173b37153713210) = box27689_6_gram39_run0 :=
  box27689_6_gram39_run0_eq

def box27689_6_gram39 : Tree 12 := .close 11 0x7532321052b675a3b573b27352732173b37153713210
private theorem box27689_6_gram39_checked : box27689_6_gram39.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram38_left = true :=
  Tree.checkToFrom_close_eq box27689_6_gram39_run (by decide +kernel)

private def box27689_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram38_right.bind (run row27689Orientation.signs 9 0xa15252b6a175b273a27352732173b3713210))).map Grid.toRows)
private def box27689_6_gram40_run0 : Option (Grid 12) := box27689_6_gram40_run0Rows.map Grid.ofRows
private theorem box27689_6_gram40_run0_eq : (box27689_6_gram38_right.bind (run row27689Orientation.signs 9 0xa15252b6a175b273a27352732173b3713210)) = box27689_6_gram40_run0 := by decide +kernel

private theorem box27689_6_gram40_run : box27689_6_gram38_right.bind (run row27689Orientation.signs 9 0xa15252b6a175b273a27352732173b3713210) = box27689_6_gram40_run0 :=
  box27689_6_gram40_run0_eq

def box27689_6_gram40 : Tree 12 := .close 9 0xa15252b6a175b273a27352732173b3713210
private theorem box27689_6_gram40_checked : box27689_6_gram40.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram38_right = true :=
  Tree.checkToFrom_close_eq box27689_6_gram40_run (by decide +kernel)

def box27689_6_gram38 : Tree 12 := .split 18 0x2173b5712130321075a3b173217321303210b17521732130321021733270a18753717031 3 7 (47252465683394) box27689_6_gram39 box27689_6_gram40
private theorem box27689_6_gram38_checked : box27689_6_gram38.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram30_right = true :=
  Tree.checkToFrom_split_eq box27689_6_gram38_run box27689_6_gram38_left_eq box27689_6_gram38_right_eq box27689_6_gram39_checked box27689_6_gram40_checked

def box27689_6_gram30 : Tree 12 := .split 5 0xb173b175b573b38775a3 1 7 (-43352836386112) box27689_6_gram31 box27689_6_gram38
private theorem box27689_6_gram30_checked : box27689_6_gram30.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram29_left = true :=
  Tree.checkToFrom_split_eq box27689_6_gram30_run box27689_6_gram30_left_eq box27689_6_gram30_right_eq box27689_6_gram31_checked box27689_6_gram38_checked

private def box27689_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram29_right.bind (run row27689Orientation.signs 1 0xa387))).map Grid.toRows)
private def box27689_6_gram41_run0 : Option (Grid 12) := box27689_6_gram41_run0Rows.map Grid.ofRows
private theorem box27689_6_gram41_run0_eq : (box27689_6_gram29_right.bind (run row27689Orientation.signs 1 0xa387)) = box27689_6_gram41_run0 := by decide +kernel

private theorem box27689_6_gram41_run : box27689_6_gram29_right.bind (run row27689Orientation.signs 1 0xa387) = box27689_6_gram41_run0 :=
  box27689_6_gram41_run0_eq

private def box27689_6_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram41_run0 0 0 1 7 (-43352836386112) false).map Grid.toRows)
private def box27689_6_gram41_left : Option (Grid 12) := box27689_6_gram41_leftRows.map Grid.ofRows
private theorem box27689_6_gram41_left_eq : splitChild? row27689Orientation.signs box27689_6_gram41_run0 0 0 1 7 (-43352836386112) false = box27689_6_gram41_left := by decide +kernel

private def box27689_6_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram41_run0 0 0 1 7 (-43352836386112) true).map Grid.toRows)
private def box27689_6_gram41_right : Option (Grid 12) := box27689_6_gram41_rightRows.map Grid.ofRows
private theorem box27689_6_gram41_right_eq : splitChild? row27689Orientation.signs box27689_6_gram41_run0 0 0 1 7 (-43352836386112) true = box27689_6_gram41_right := by decide +kernel

private def box27689_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram41_left.bind (run row27689Orientation.signs 5 0x75a375a1a471a1878271))).map Grid.toRows)
private def box27689_6_gram42_run0 : Option (Grid 12) := box27689_6_gram42_run0Rows.map Grid.ofRows
private theorem box27689_6_gram42_run0_eq : (box27689_6_gram41_left.bind (run row27689Orientation.signs 5 0x75a375a1a471a1878271)) = box27689_6_gram42_run0 := by decide +kernel

private theorem box27689_6_gram42_run : box27689_6_gram41_left.bind (run row27689Orientation.signs 5 0x75a375a1a471a1878271) = box27689_6_gram42_run0 :=
  box27689_6_gram42_run0_eq

private def box27689_6_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram42_run0 0 0 3 7 (92715742484436) false).map Grid.toRows)
private def box27689_6_gram42_left : Option (Grid 12) := box27689_6_gram42_leftRows.map Grid.ofRows
private theorem box27689_6_gram42_left_eq : splitChild? row27689Orientation.signs box27689_6_gram42_run0 0 0 3 7 (92715742484436) false = box27689_6_gram42_left := by decide +kernel

private def box27689_6_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram42_run0 0 0 3 7 (92715742484436) true).map Grid.toRows)
private def box27689_6_gram42_right : Option (Grid 12) := box27689_6_gram42_rightRows.map Grid.ofRows
private theorem box27689_6_gram42_right_eq : splitChild? row27689Orientation.signs box27689_6_gram42_run0 0 0 3 7 (92715742484436) true = box27689_6_gram42_right := by decide +kernel

private def box27689_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram42_left.bind (run row27689Orientation.signs 6 0x75a3507343a7a38775a37031))).map Grid.toRows)
private def box27689_6_gram43_run0 : Option (Grid 12) := box27689_6_gram43_run0Rows.map Grid.ofRows
private theorem box27689_6_gram43_run0_eq : (box27689_6_gram42_left.bind (run row27689Orientation.signs 6 0x75a3507343a7a38775a37031)) = box27689_6_gram43_run0 := by decide +kernel

private theorem box27689_6_gram43_run : box27689_6_gram42_left.bind (run row27689Orientation.signs 6 0x75a3507343a7a38775a37031) = box27689_6_gram43_run0 :=
  box27689_6_gram43_run0_eq

private def box27689_6_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram43_run0 0 0 1 7 (-54997200536179) false).map Grid.toRows)
private def box27689_6_gram43_left : Option (Grid 12) := box27689_6_gram43_leftRows.map Grid.ofRows
private theorem box27689_6_gram43_left_eq : splitChild? row27689Orientation.signs box27689_6_gram43_run0 0 0 1 7 (-54997200536179) false = box27689_6_gram43_left := by decide +kernel

private def box27689_6_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram43_run0 0 0 1 7 (-54997200536179) true).map Grid.toRows)
private def box27689_6_gram43_right : Option (Grid 12) := box27689_6_gram43_rightRows.map Grid.ofRows
private theorem box27689_6_gram43_right_eq : splitChild? row27689Orientation.signs box27689_6_gram43_run0 0 0 1 7 (-54997200536179) true = box27689_6_gram43_right := by decide +kernel

private def box27689_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram43_left.bind (run row27689Orientation.signs 14 0x617575a32173327061a5b375537170515031a18775a3817353717031))).map Grid.toRows)
private def box27689_6_gram44_run0 : Option (Grid 12) := box27689_6_gram44_run0Rows.map Grid.ofRows
private theorem box27689_6_gram44_run0_eq : (box27689_6_gram43_left.bind (run row27689Orientation.signs 14 0x617575a32173327061a5b375537170515031a18775a3817353717031)) = box27689_6_gram44_run0 := by decide +kernel

private theorem box27689_6_gram44_run : box27689_6_gram43_left.bind (run row27689Orientation.signs 14 0x617575a32173327061a5b375537170515031a18775a3817353717031) = box27689_6_gram44_run0 :=
  box27689_6_gram44_run0_eq

private def box27689_6_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram44_run0 0 0 3 7 (81349923284175) false).map Grid.toRows)
private def box27689_6_gram44_left : Option (Grid 12) := box27689_6_gram44_leftRows.map Grid.ofRows
private theorem box27689_6_gram44_left_eq : splitChild? row27689Orientation.signs box27689_6_gram44_run0 0 0 3 7 (81349923284175) false = box27689_6_gram44_left := by decide +kernel

private def box27689_6_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram44_run0 0 0 3 7 (81349923284175) true).map Grid.toRows)
private def box27689_6_gram44_right : Option (Grid 12) := box27689_6_gram44_rightRows.map Grid.ofRows
private theorem box27689_6_gram44_right_eq : splitChild? row27689Orientation.signs box27689_6_gram44_run0 0 0 3 7 (81349923284175) true = box27689_6_gram44_right := by decide +kernel

private def box27689_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram44_left.bind (run row27689Orientation.signs 32 0x765276b1b78152b6b175617575a352a3b193a273b562b5715371b26176213270b2a8a38752b6b375b175617575a3b193ba73b573b273827352738173217391434371703176213270))).map Grid.toRows)
private def box27689_6_gram45_run0 : Option (Grid 12) := box27689_6_gram45_run0Rows.map Grid.ofRows
private theorem box27689_6_gram45_run0_eq : (box27689_6_gram44_left.bind (run row27689Orientation.signs 32 0x765276b1b78152b6b175617575a352a3b193a273b562b5715371b26176213270b2a8a38752b6b375b175617575a3b193ba73b573b273827352738173217391434371703176213270)) = box27689_6_gram45_run0 := by decide +kernel

private def box27689_6_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram45_run0.bind (run row27689Orientation.signs 4 0x765276b1b78152b6))).map Grid.toRows)
private def box27689_6_gram45_run32 : Option (Grid 12) := box27689_6_gram45_run32Rows.map Grid.ofRows
private theorem box27689_6_gram45_run32_eq : (box27689_6_gram45_run0.bind (run row27689Orientation.signs 4 0x765276b1b78152b6)) = box27689_6_gram45_run32 := by decide +kernel

private theorem box27689_6_gram45_run : box27689_6_gram44_left.bind (run row27689Orientation.signs 36 0x765276b1b78152b6b175617575a352a3b193a273b562b5715371b26176213270b2a8a38752b6b375b175617575a3b193ba73b573b273827352738173217391434371703176213270) = box27689_6_gram45_run32 :=
  run_from_eq row27689Orientation.signs 32 4 0x765276b1b78152b6b175617575a352a3b193a273b562b5715371b26176213270b2a8a38752b6b375b175617575a3b193ba73b573b273827352738173217391434371703176213270 box27689_6_gram45_run0_eq (box27689_6_gram45_run32_eq)

def box27689_6_gram45 : Tree 12 := .close 36 0x765276b1b78152b6b175617575a352a3b193a273b562b5715371b26176213270b2a8a38752b6b375b175617575a3b193ba73b573b273827352738173217391434371703176213270
private theorem box27689_6_gram45_checked : box27689_6_gram45.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram44_left = true :=
  Tree.checkToFrom_close_eq box27689_6_gram45_run (by decide +kernel)

private def box27689_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram44_right.bind (run row27689Orientation.signs 21 0x52b652a3b573a273b562b28121803270a387b17575a3b193b57382735273817380739143537143717031))).map Grid.toRows)
private def box27689_6_gram46_run0 : Option (Grid 12) := box27689_6_gram46_run0Rows.map Grid.ofRows
private theorem box27689_6_gram46_run0_eq : (box27689_6_gram44_right.bind (run row27689Orientation.signs 21 0x52b652a3b573a273b562b28121803270a387b17575a3b193b57382735273817380739143537143717031)) = box27689_6_gram46_run0 := by decide +kernel

private theorem box27689_6_gram46_run : box27689_6_gram44_right.bind (run row27689Orientation.signs 21 0x52b652a3b573a273b562b28121803270a387b17575a3b193b57382735273817380739143537143717031) = box27689_6_gram46_run0 :=
  box27689_6_gram46_run0_eq

def box27689_6_gram46 : Tree 12 := .close 21 0x52b652a3b573a273b562b28121803270a387b17575a3b193b57382735273817380739143537143717031
private theorem box27689_6_gram46_checked : box27689_6_gram46.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram44_right = true :=
  Tree.checkToFrom_close_eq box27689_6_gram46_run (by decide +kernel)

def box27689_6_gram44 : Tree 12 := .split 14 0x617575a32173327061a5b375537170515031a18775a3817353717031 3 7 (81349923284175) box27689_6_gram45 box27689_6_gram46
private theorem box27689_6_gram44_checked : box27689_6_gram44.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram43_left = true :=
  Tree.checkToFrom_split_eq box27689_6_gram44_run box27689_6_gram44_left_eq box27689_6_gram44_right_eq box27689_6_gram45_checked box27689_6_gram46_checked

private def box27689_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram43_right.bind (run row27689Orientation.signs 7 0xb37575a3b5735371b37570517031))).map Grid.toRows)
private def box27689_6_gram47_run0 : Option (Grid 12) := box27689_6_gram47_run0Rows.map Grid.ofRows
private theorem box27689_6_gram47_run0_eq : (box27689_6_gram43_right.bind (run row27689Orientation.signs 7 0xb37575a3b5735371b37570517031)) = box27689_6_gram47_run0 := by decide +kernel

private theorem box27689_6_gram47_run : box27689_6_gram43_right.bind (run row27689Orientation.signs 7 0xb37575a3b5735371b37570517031) = box27689_6_gram47_run0 :=
  box27689_6_gram47_run0_eq

private def box27689_6_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram47_run0 0 0 3 7 (81349923284175) false).map Grid.toRows)
private def box27689_6_gram47_left : Option (Grid 12) := box27689_6_gram47_leftRows.map Grid.ofRows
private theorem box27689_6_gram47_left_eq : splitChild? row27689Orientation.signs box27689_6_gram47_run0 0 0 3 7 (81349923284175) false = box27689_6_gram47_left := by decide +kernel

private def box27689_6_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram47_run0 0 0 3 7 (81349923284175) true).map Grid.toRows)
private def box27689_6_gram47_right : Option (Grid 12) := box27689_6_gram47_rightRows.map Grid.ofRows
private theorem box27689_6_gram47_right_eq : splitChild? row27689Orientation.signs box27689_6_gram47_run0 0 0 3 7 (81349923284175) true = box27689_6_gram47_right := by decide +kernel

private def box27689_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram47_left.bind (run row27689Orientation.signs 10 0x52b652a3b573b273a2733270a387b37553717031))).map Grid.toRows)
private def box27689_6_gram48_run0 : Option (Grid 12) := box27689_6_gram48_run0Rows.map Grid.ofRows
private theorem box27689_6_gram48_run0_eq : (box27689_6_gram47_left.bind (run row27689Orientation.signs 10 0x52b652a3b573b273a2733270a387b37553717031)) = box27689_6_gram48_run0 := by decide +kernel

private theorem box27689_6_gram48_run : box27689_6_gram47_left.bind (run row27689Orientation.signs 10 0x52b652a3b573b273a2733270a387b37553717031) = box27689_6_gram48_run0 :=
  box27689_6_gram48_run0_eq

def box27689_6_gram48 : Tree 12 := .close 10 0x52b652a3b573b273a2733270a387b37553717031
private theorem box27689_6_gram48_checked : box27689_6_gram48.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram47_left = true :=
  Tree.checkToFrom_close_eq box27689_6_gram48_run (by decide +kernel)

private def box27689_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram47_right.bind (run row27689Orientation.signs 25 0x52b652a3a273b562b281b571537121803270a38752b6b17575a3b193b573b273827352738173807391435371437170313270))).map Grid.toRows)
private def box27689_6_gram49_run0 : Option (Grid 12) := box27689_6_gram49_run0Rows.map Grid.ofRows
private theorem box27689_6_gram49_run0_eq : (box27689_6_gram47_right.bind (run row27689Orientation.signs 25 0x52b652a3a273b562b281b571537121803270a38752b6b17575a3b193b573b273827352738173807391435371437170313270)) = box27689_6_gram49_run0 := by decide +kernel

private theorem box27689_6_gram49_run : box27689_6_gram47_right.bind (run row27689Orientation.signs 25 0x52b652a3a273b562b281b571537121803270a38752b6b17575a3b193b573b273827352738173807391435371437170313270) = box27689_6_gram49_run0 :=
  box27689_6_gram49_run0_eq

def box27689_6_gram49 : Tree 12 := .close 25 0x52b652a3a273b562b281b571537121803270a38752b6b17575a3b193b573b273827352738173807391435371437170313270
private theorem box27689_6_gram49_checked : box27689_6_gram49.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram47_right = true :=
  Tree.checkToFrom_close_eq box27689_6_gram49_run (by decide +kernel)

def box27689_6_gram47 : Tree 12 := .split 7 0xb37575a3b5735371b37570517031 3 7 (81349923284175) box27689_6_gram48 box27689_6_gram49
private theorem box27689_6_gram47_checked : box27689_6_gram47.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram43_right = true :=
  Tree.checkToFrom_split_eq box27689_6_gram47_run box27689_6_gram47_left_eq box27689_6_gram47_right_eq box27689_6_gram48_checked box27689_6_gram49_checked

def box27689_6_gram43 : Tree 12 := .split 6 0x75a3507343a7a38775a37031 1 7 (-54997200536179) box27689_6_gram44 box27689_6_gram47
private theorem box27689_6_gram43_checked : box27689_6_gram43.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram42_left = true :=
  Tree.checkToFrom_split_eq box27689_6_gram43_run box27689_6_gram43_left_eq box27689_6_gram43_right_eq box27689_6_gram44_checked box27689_6_gram47_checked

private def box27689_6_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram42_right.bind (run row27689Orientation.signs 11 0x75a35471537175a3537175a3537175a3a38750735371))).map Grid.toRows)
private def box27689_6_gram50_run0 : Option (Grid 12) := box27689_6_gram50_run0Rows.map Grid.ofRows
private theorem box27689_6_gram50_run0_eq : (box27689_6_gram42_right.bind (run row27689Orientation.signs 11 0x75a35471537175a3537175a3537175a3a38750735371)) = box27689_6_gram50_run0 := by decide +kernel

private theorem box27689_6_gram50_run : box27689_6_gram42_right.bind (run row27689Orientation.signs 11 0x75a35471537175a3537175a3537175a3a38750735371) = box27689_6_gram50_run0 :=
  box27689_6_gram50_run0_eq

private def box27689_6_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram50_run0 0 0 1 7 (-54997200536179) false).map Grid.toRows)
private def box27689_6_gram50_left : Option (Grid 12) := box27689_6_gram50_leftRows.map Grid.ofRows
private theorem box27689_6_gram50_left_eq : splitChild? row27689Orientation.signs box27689_6_gram50_run0 0 0 1 7 (-54997200536179) false = box27689_6_gram50_left := by decide +kernel

private def box27689_6_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram50_run0 0 0 1 7 (-54997200536179) true).map Grid.toRows)
private def box27689_6_gram50_right : Option (Grid 12) := box27689_6_gram50_rightRows.map Grid.ofRows
private theorem box27689_6_gram50_right_eq : splitChild? row27689Orientation.signs box27689_6_gram50_run0 0 0 1 7 (-54997200536179) true = box27689_6_gram50_right := by decide +kernel

private def box27689_6_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram50_left.bind (run row27689Orientation.signs 32 0xb785b76575a3b5838573b562b28153718271b26173517621218085a7a387b175617575a3b1938273527381738073805391435371827173514351805170315031327085a7a38761a5b37575a3b57385738173a153547153714371327173517051753170315031))).map Grid.toRows)
private def box27689_6_gram51_run0 : Option (Grid 12) := box27689_6_gram51_run0Rows.map Grid.ofRows
private theorem box27689_6_gram51_run0_eq : (box27689_6_gram50_left.bind (run row27689Orientation.signs 32 0xb785b76575a3b5838573b562b28153718271b26173517621218085a7a387b175617575a3b1938273527381738073805391435371827173514351805170315031327085a7a38761a5b37575a3b57385738173a153547153714371327173517051753170315031)) = box27689_6_gram51_run0 := by decide +kernel

private def box27689_6_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram51_run0.bind (run row27689Orientation.signs 19 0xb785b76575a3b5838573b562b28153718271b26173517621218085a7a387b175617575a3b193))).map Grid.toRows)
private def box27689_6_gram51_run32 : Option (Grid 12) := box27689_6_gram51_run32Rows.map Grid.ofRows
private theorem box27689_6_gram51_run32_eq : (box27689_6_gram51_run0.bind (run row27689Orientation.signs 19 0xb785b76575a3b5838573b562b28153718271b26173517621218085a7a387b175617575a3b193)) = box27689_6_gram51_run32 := by decide +kernel

private theorem box27689_6_gram51_run : box27689_6_gram50_left.bind (run row27689Orientation.signs 51 0xb785b76575a3b5838573b562b28153718271b26173517621218085a7a387b175617575a3b1938273527381738073805391435371827173514351805170315031327085a7a38761a5b37575a3b57385738173a153547153714371327173517051753170315031) = box27689_6_gram51_run32 :=
  run_from_eq row27689Orientation.signs 32 19 0xb785b76575a3b5838573b562b28153718271b26173517621218085a7a387b175617575a3b1938273527381738073805391435371827173514351805170315031327085a7a38761a5b37575a3b57385738173a153547153714371327173517051753170315031 box27689_6_gram51_run0_eq (box27689_6_gram51_run32_eq)

def box27689_6_gram51 : Tree 12 := .close 51 0xb785b76575a3b5838573b562b28153718271b26173517621218085a7a387b175617575a3b1938273527381738073805391435371827173514351805170315031327085a7a38761a5b37575a3b57385738173a153547153714371327173517051753170315031
private theorem box27689_6_gram51_checked : box27689_6_gram51.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram50_left = true :=
  Tree.checkToFrom_close_eq box27689_6_gram51_run (by decide +kernel)

private def box27689_6_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram50_right.bind (run row27689Orientation.signs 32 0x85b995b785a798b6b57697b5967597a395a375a386b1b7818671537176212180a9409840b576b176617575a3b193857380739571a4715371a051705176212180b375a175617575a3b573827361a5954140313270a1878173a073807397539143537143714351a051705170315031))).map Grid.toRows)
private def box27689_6_gram52_run0 : Option (Grid 12) := box27689_6_gram52_run0Rows.map Grid.ofRows
private theorem box27689_6_gram52_run0_eq : (box27689_6_gram50_right.bind (run row27689Orientation.signs 32 0x85b995b785a798b6b57697b5967597a395a375a386b1b7818671537176212180a9409840b576b176617575a3b193857380739571a4715371a051705176212180b375a175617575a3b573827361a5954140313270a1878173a073807397539143537143714351a051705170315031)) = box27689_6_gram52_run0 := by decide +kernel

private def box27689_6_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram52_run0.bind (run row27689Orientation.signs 23 0x85b995b785a798b6b57697b5967597a395a375a386b1b7818671537176212180a9409840b576b176617575a3b193))).map Grid.toRows)
private def box27689_6_gram52_run32 : Option (Grid 12) := box27689_6_gram52_run32Rows.map Grid.ofRows
private theorem box27689_6_gram52_run32_eq : (box27689_6_gram52_run0.bind (run row27689Orientation.signs 23 0x85b995b785a798b6b57697b5967597a395a375a386b1b7818671537176212180a9409840b576b176617575a3b193)) = box27689_6_gram52_run32 := by decide +kernel

private theorem box27689_6_gram52_run : box27689_6_gram50_right.bind (run row27689Orientation.signs 55 0x85b995b785a798b6b57697b5967597a395a375a386b1b7818671537176212180a9409840b576b176617575a3b193857380739571a4715371a051705176212180b375a175617575a3b573827361a5954140313270a1878173a073807397539143537143714351a051705170315031) = box27689_6_gram52_run32 :=
  run_from_eq row27689Orientation.signs 32 23 0x85b995b785a798b6b57697b5967597a395a375a386b1b7818671537176212180a9409840b576b176617575a3b193857380739571a4715371a051705176212180b375a175617575a3b573827361a5954140313270a1878173a073807397539143537143714351a051705170315031 box27689_6_gram52_run0_eq (box27689_6_gram52_run32_eq)

def box27689_6_gram52 : Tree 12 := .close 55 0x85b995b785a798b6b57697b5967597a395a375a386b1b7818671537176212180a9409840b576b176617575a3b193857380739571a4715371a051705176212180b375a175617575a3b573827361a5954140313270a1878173a073807397539143537143714351a051705170315031
private theorem box27689_6_gram52_checked : box27689_6_gram52.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram50_right = true :=
  Tree.checkToFrom_close_eq box27689_6_gram52_run (by decide +kernel)

def box27689_6_gram50 : Tree 12 := .split 11 0x75a35471537175a3537175a3537175a3a38750735371 1 7 (-54997200536179) box27689_6_gram51 box27689_6_gram52
private theorem box27689_6_gram50_checked : box27689_6_gram50.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram42_right = true :=
  Tree.checkToFrom_split_eq box27689_6_gram50_run box27689_6_gram50_left_eq box27689_6_gram50_right_eq box27689_6_gram51_checked box27689_6_gram52_checked

def box27689_6_gram42 : Tree 12 := .split 5 0x75a375a1a471a1878271 3 7 (92715742484436) box27689_6_gram43 box27689_6_gram50
private theorem box27689_6_gram42_checked : box27689_6_gram42.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram41_left = true :=
  Tree.checkToFrom_split_eq box27689_6_gram42_run box27689_6_gram42_left_eq box27689_6_gram42_right_eq box27689_6_gram43_checked box27689_6_gram50_checked

private def box27689_6_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram41_right.bind (run row27689Orientation.signs 9 0xb193b375b175b174817475a3914343717541))).map Grid.toRows)
private def box27689_6_gram53_run0 : Option (Grid 12) := box27689_6_gram53_run0Rows.map Grid.ofRows
private theorem box27689_6_gram53_run0_eq : (box27689_6_gram41_right.bind (run row27689Orientation.signs 9 0xb193b375b175b174817475a3914343717541)) = box27689_6_gram53_run0 := by decide +kernel

private theorem box27689_6_gram53_run : box27689_6_gram41_right.bind (run row27689Orientation.signs 9 0xb193b375b175b174817475a3914343717541) = box27689_6_gram53_run0 :=
  box27689_6_gram53_run0_eq

private def box27689_6_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram53_run0 0 0 3 7 (92715742484436) false).map Grid.toRows)
private def box27689_6_gram53_left : Option (Grid 12) := box27689_6_gram53_leftRows.map Grid.ofRows
private theorem box27689_6_gram53_left_eq : splitChild? row27689Orientation.signs box27689_6_gram53_run0 0 0 3 7 (92715742484436) false = box27689_6_gram53_left := by decide +kernel

private def box27689_6_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram53_run0 0 0 3 7 (92715742484436) true).map Grid.toRows)
private def box27689_6_gram53_right : Option (Grid 12) := box27689_6_gram53_rightRows.map Grid.ofRows
private theorem box27689_6_gram53_right_eq : splitChild? row27689Orientation.signs box27689_6_gram53_run0 0 0 3 7 (92715742484436) true = box27689_6_gram53_right := by decide +kernel

private def box27689_6_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram53_left.bind (run row27689Orientation.signs 5 0x75a3a387b173b3715371))).map Grid.toRows)
private def box27689_6_gram54_run0 : Option (Grid 12) := box27689_6_gram54_run0Rows.map Grid.ofRows
private theorem box27689_6_gram54_run0_eq : (box27689_6_gram53_left.bind (run row27689Orientation.signs 5 0x75a3a387b173b3715371)) = box27689_6_gram54_run0 := by decide +kernel

private theorem box27689_6_gram54_run : box27689_6_gram53_left.bind (run row27689Orientation.signs 5 0x75a3a387b173b3715371) = box27689_6_gram54_run0 :=
  box27689_6_gram54_run0_eq

private def box27689_6_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram54_run0 0 0 1 7 (-31708472236045) false).map Grid.toRows)
private def box27689_6_gram54_left : Option (Grid 12) := box27689_6_gram54_leftRows.map Grid.ofRows
private theorem box27689_6_gram54_left_eq : splitChild? row27689Orientation.signs box27689_6_gram54_run0 0 0 1 7 (-31708472236045) false = box27689_6_gram54_left := by decide +kernel

private def box27689_6_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram54_run0 0 0 1 7 (-31708472236045) true).map Grid.toRows)
private def box27689_6_gram54_right : Option (Grid 12) := box27689_6_gram54_rightRows.map Grid.ofRows
private theorem box27689_6_gram54_right_eq : splitChild? row27689Orientation.signs box27689_6_gram54_run0 0 0 1 7 (-31708472236045) true = box27689_6_gram54_right := by decide +kernel

private def box27689_6_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram54_left.bind (run row27689Orientation.signs 32 0x312032b821b882a7b375b2658273a253b56232a052b652a3b273a27332a0a273a073b5715371a051705150313270a187b375b175a17575a381735073b571537182717031))).map Grid.toRows)
private def box27689_6_gram55_run0 : Option (Grid 12) := box27689_6_gram55_run0Rows.map Grid.ofRows
private theorem box27689_6_gram55_run0_eq : (box27689_6_gram54_left.bind (run row27689Orientation.signs 32 0x312032b821b882a7b375b2658273a253b56232a052b652a3b273a27332a0a273a073b5715371a051705150313270a187b375b175a17575a381735073b571537182717031)) = box27689_6_gram55_run0 := by decide +kernel

private def box27689_6_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram55_run0.bind (run row27689Orientation.signs 2 0x312032b8))).map Grid.toRows)
private def box27689_6_gram55_run32 : Option (Grid 12) := box27689_6_gram55_run32Rows.map Grid.ofRows
private theorem box27689_6_gram55_run32_eq : (box27689_6_gram55_run0.bind (run row27689Orientation.signs 2 0x312032b8)) = box27689_6_gram55_run32 := by decide +kernel

private theorem box27689_6_gram55_run : box27689_6_gram54_left.bind (run row27689Orientation.signs 34 0x312032b821b882a7b375b2658273a253b56232a052b652a3b273a27332a0a273a073b5715371a051705150313270a187b375b175a17575a381735073b571537182717031) = box27689_6_gram55_run32 :=
  run_from_eq row27689Orientation.signs 32 2 0x312032b821b882a7b375b2658273a253b56232a052b652a3b273a27332a0a273a073b5715371a051705150313270a187b375b175a17575a381735073b571537182717031 box27689_6_gram55_run0_eq (box27689_6_gram55_run32_eq)

def box27689_6_gram55 : Tree 12 := .close 34 0x312032b821b882a7b375b2658273a253b56232a052b652a3b273a27332a0a273a073b5715371a051705150313270a187b375b175a17575a381735073b571537182717031
private theorem box27689_6_gram55_checked : box27689_6_gram55.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram54_left = true :=
  Tree.checkToFrom_close_eq box27689_6_gram55_run (by decide +kernel)

private def box27689_6_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram54_right.bind (run row27689Orientation.signs 3 0x738181748173))).map Grid.toRows)
private def box27689_6_gram56_run0 : Option (Grid 12) := box27689_6_gram56_run0Rows.map Grid.ofRows
private theorem box27689_6_gram56_run0_eq : (box27689_6_gram54_right.bind (run row27689Orientation.signs 3 0x738181748173)) = box27689_6_gram56_run0 := by decide +kernel

private theorem box27689_6_gram56_run : box27689_6_gram54_right.bind (run row27689Orientation.signs 3 0x738181748173) = box27689_6_gram56_run0 :=
  box27689_6_gram56_run0_eq

def box27689_6_gram56 : Tree 12 := .close 3 0x738181748173
private theorem box27689_6_gram56_checked : box27689_6_gram56.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram54_right = true :=
  Tree.checkToFrom_close_eq box27689_6_gram56_run (by decide +kernel)

def box27689_6_gram54 : Tree 12 := .split 5 0x75a3a387b173b3715371 1 7 (-31708472236045) box27689_6_gram55 box27689_6_gram56
private theorem box27689_6_gram54_checked : box27689_6_gram54.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram53_left = true :=
  Tree.checkToFrom_split_eq box27689_6_gram54_run box27689_6_gram54_left_eq box27689_6_gram54_right_eq box27689_6_gram55_checked box27689_6_gram56_checked

private def box27689_6_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram53_right.bind (run row27689Orientation.signs 20 0x75a382735341403132a043a761a554a354a1a471a051a387a187a087a17581738073507343717031))).map Grid.toRows)
private def box27689_6_gram57_run0 : Option (Grid 12) := box27689_6_gram57_run0Rows.map Grid.ofRows
private theorem box27689_6_gram57_run0_eq : (box27689_6_gram53_right.bind (run row27689Orientation.signs 20 0x75a382735341403132a043a761a554a354a1a471a051a387a187a087a17581738073507343717031)) = box27689_6_gram57_run0 := by decide +kernel

private theorem box27689_6_gram57_run : box27689_6_gram53_right.bind (run row27689Orientation.signs 20 0x75a382735341403132a043a761a554a354a1a471a051a387a187a087a17581738073507343717031) = box27689_6_gram57_run0 :=
  box27689_6_gram57_run0_eq

private def box27689_6_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram57_run0 0 0 1 7 (-31708472236045) false).map Grid.toRows)
private def box27689_6_gram57_left : Option (Grid 12) := box27689_6_gram57_leftRows.map Grid.ofRows
private theorem box27689_6_gram57_left_eq : splitChild? row27689Orientation.signs box27689_6_gram57_run0 0 0 1 7 (-31708472236045) false = box27689_6_gram57_left := by decide +kernel

private def box27689_6_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram57_run0 0 0 1 7 (-31708472236045) true).map Grid.toRows)
private def box27689_6_gram57_right : Option (Grid 12) := box27689_6_gram57_rightRows.map Grid.ofRows
private theorem box27689_6_gram57_right_eq : splitChild? row27689Orientation.signs box27689_6_gram57_run0 0 0 1 7 (-31708472236045) true = box27689_6_gram57_right := by decide +kernel

private def box27689_6_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram57_left.bind (run row27689Orientation.signs 32 0x85b995b798b6b576967597a395a3b7818671b571857176212180a9409840b1766175b1938271a05195415031403176212180a187b375617575a3817380739143a043804354715371437182717031))).map Grid.toRows)
private def box27689_6_gram58_run0 : Option (Grid 12) := box27689_6_gram58_run0Rows.map Grid.ofRows
private theorem box27689_6_gram58_run0_eq : (box27689_6_gram57_left.bind (run row27689Orientation.signs 32 0x85b995b798b6b576967597a395a3b7818671b571857176212180a9409840b1766175b1938271a05195415031403176212180a187b375617575a3817380739143a043804354715371437182717031)) = box27689_6_gram58_run0 := by decide +kernel

private def box27689_6_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram58_run0.bind (run row27689Orientation.signs 7 0x85b995b798b6b576967597a395a3))).map Grid.toRows)
private def box27689_6_gram58_run32 : Option (Grid 12) := box27689_6_gram58_run32Rows.map Grid.ofRows
private theorem box27689_6_gram58_run32_eq : (box27689_6_gram58_run0.bind (run row27689Orientation.signs 7 0x85b995b798b6b576967597a395a3)) = box27689_6_gram58_run32 := by decide +kernel

private theorem box27689_6_gram58_run : box27689_6_gram57_left.bind (run row27689Orientation.signs 39 0x85b995b798b6b576967597a395a3b7818671b571857176212180a9409840b1766175b1938271a05195415031403176212180a187b375617575a3817380739143a043804354715371437182717031) = box27689_6_gram58_run32 :=
  run_from_eq row27689Orientation.signs 32 7 0x85b995b798b6b576967597a395a3b7818671b571857176212180a9409840b1766175b1938271a05195415031403176212180a187b375617575a3817380739143a043804354715371437182717031 box27689_6_gram58_run0_eq (box27689_6_gram58_run32_eq)

def box27689_6_gram58 : Tree 12 := .close 39 0x85b995b798b6b576967597a395a3b7818671b571857176212180a9409840b1766175b1938271a05195415031403176212180a187b375617575a3817380739143a043804354715371437182717031
private theorem box27689_6_gram58_checked : box27689_6_gram58.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram57_left = true :=
  Tree.checkToFrom_close_eq box27689_6_gram58_run (by decide +kernel)

private def box27689_6_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram57_right.bind (run row27689Orientation.signs 2 0x80318174))).map Grid.toRows)
private def box27689_6_gram59_run0 : Option (Grid 12) := box27689_6_gram59_run0Rows.map Grid.ofRows
private theorem box27689_6_gram59_run0_eq : (box27689_6_gram57_right.bind (run row27689Orientation.signs 2 0x80318174)) = box27689_6_gram59_run0 := by decide +kernel

private theorem box27689_6_gram59_run : box27689_6_gram57_right.bind (run row27689Orientation.signs 2 0x80318174) = box27689_6_gram59_run0 :=
  box27689_6_gram59_run0_eq

def box27689_6_gram59 : Tree 12 := .close 2 0x80318174
private theorem box27689_6_gram59_checked : box27689_6_gram59.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram57_right = true :=
  Tree.checkToFrom_close_eq box27689_6_gram59_run (by decide +kernel)

def box27689_6_gram57 : Tree 12 := .split 20 0x75a382735341403132a043a761a554a354a1a471a051a387a187a087a17581738073507343717031 1 7 (-31708472236045) box27689_6_gram58 box27689_6_gram59
private theorem box27689_6_gram57_checked : box27689_6_gram57.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram53_right = true :=
  Tree.checkToFrom_split_eq box27689_6_gram57_run box27689_6_gram57_left_eq box27689_6_gram57_right_eq box27689_6_gram58_checked box27689_6_gram59_checked

def box27689_6_gram53 : Tree 12 := .split 9 0xb193b375b175b174817475a3914343717541 3 7 (92715742484436) box27689_6_gram54 box27689_6_gram57
private theorem box27689_6_gram53_checked : box27689_6_gram53.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram41_right = true :=
  Tree.checkToFrom_split_eq box27689_6_gram53_run box27689_6_gram53_left_eq box27689_6_gram53_right_eq box27689_6_gram54_checked box27689_6_gram57_checked

def box27689_6_gram41 : Tree 12 := .split 1 0xa387 1 7 (-43352836386112) box27689_6_gram42 box27689_6_gram53
private theorem box27689_6_gram41_checked : box27689_6_gram41.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram29_right = true :=
  Tree.checkToFrom_split_eq box27689_6_gram41_run box27689_6_gram41_left_eq box27689_6_gram41_right_eq box27689_6_gram42_checked box27689_6_gram53_checked

def box27689_6_gram29 : Tree 12 := .split 0 0x0 3 7 (69984104083915) box27689_6_gram30 box27689_6_gram41
theorem box27689_6_gram29_checked : box27689_6_gram29.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box27689_6_gram29_run box27689_6_gram29_left_eq box27689_6_gram29_right_eq box27689_6_gram30_checked box27689_6_gram41_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
