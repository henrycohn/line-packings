module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box05.Bounds

/-! # Gram checks for row 27689 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27689_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram5_right.bind (run row27689Orientation.signs 1 0xa187))).map Grid.toRows)
private def box27689_5_gram31_run0 : Option (Grid 12) := box27689_5_gram31_run0Rows.map Grid.ofRows
private theorem box27689_5_gram31_run0_eq : (box27689_5_gram5_right.bind (run row27689Orientation.signs 1 0xa187)) = box27689_5_gram31_run0 := by decide +kernel

private theorem box27689_5_gram31_run : box27689_5_gram5_right.bind (run row27689Orientation.signs 1 0xa187) = box27689_5_gram31_run0 :=
  box27689_5_gram31_run0_eq

private def box27689_5_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram31_run0 0 0 3 7 (69132184190016) false).map Grid.toRows)
private def box27689_5_gram31_left : Option (Grid 12) := box27689_5_gram31_leftRows.map Grid.ofRows
private theorem box27689_5_gram31_left_eq : splitChild? row27689Orientation.signs box27689_5_gram31_run0 0 0 3 7 (69132184190016) false = box27689_5_gram31_left := by decide +kernel

private def box27689_5_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram31_run0 0 0 3 7 (69132184190016) true).map Grid.toRows)
private def box27689_5_gram31_right : Option (Grid 12) := box27689_5_gram31_rightRows.map Grid.ofRows
private theorem box27689_5_gram31_right_eq : splitChild? row27689Orientation.signs box27689_5_gram31_run0 0 0 3 7 (69132184190016) true = box27689_5_gram31_right := by decide +kernel

private def box27689_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram31_left.bind (run row27689Orientation.signs 5 0xb49343a7a471b38775a3))).map Grid.toRows)
private def box27689_5_gram32_run0 : Option (Grid 12) := box27689_5_gram32_run0Rows.map Grid.ofRows
private theorem box27689_5_gram32_run0_eq : (box27689_5_gram31_left.bind (run row27689Orientation.signs 5 0xb49343a7a471b38775a3)) = box27689_5_gram32_run0 := by decide +kernel

private theorem box27689_5_gram32_run : box27689_5_gram31_left.bind (run row27689Orientation.signs 5 0xb49343a7a471b38775a3) = box27689_5_gram32_run0 :=
  box27689_5_gram32_run0_eq

private def box27689_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram32_run0 0 0 1 7 (-42361172280489) false).map Grid.toRows)
private def box27689_5_gram32_left : Option (Grid 12) := box27689_5_gram32_leftRows.map Grid.ofRows
private theorem box27689_5_gram32_left_eq : splitChild? row27689Orientation.signs box27689_5_gram32_run0 0 0 1 7 (-42361172280489) false = box27689_5_gram32_left := by decide +kernel

private def box27689_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram32_run0 0 0 1 7 (-42361172280489) true).map Grid.toRows)
private def box27689_5_gram32_right : Option (Grid 12) := box27689_5_gram32_rightRows.map Grid.ofRows
private theorem box27689_5_gram32_right_eq : splitChild? row27689Orientation.signs box27689_5_gram32_run0 0 0 1 7 (-42361172280489) true = box27689_5_gram32_right := by decide +kernel

private def box27689_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram32_left.bind (run row27689Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27689_5_gram33_run0 : Option (Grid 12) := box27689_5_gram33_run0Rows.map Grid.ofRows
private theorem box27689_5_gram33_run0_eq : (box27689_5_gram32_left.bind (run row27689Orientation.signs 1 0x7031)) = box27689_5_gram33_run0 := by decide +kernel

private theorem box27689_5_gram33_run : box27689_5_gram32_left.bind (run row27689Orientation.signs 1 0x7031) = box27689_5_gram33_run0 :=
  box27689_5_gram33_run0_eq

private def box27689_5_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram33_run0 0 0 3 7 (46320131791667) false).map Grid.toRows)
private def box27689_5_gram33_left : Option (Grid 12) := box27689_5_gram33_leftRows.map Grid.ofRows
private theorem box27689_5_gram33_left_eq : splitChild? row27689Orientation.signs box27689_5_gram33_run0 0 0 3 7 (46320131791667) false = box27689_5_gram33_left := by decide +kernel

private def box27689_5_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram33_run0 0 0 3 7 (46320131791667) true).map Grid.toRows)
private def box27689_5_gram33_right : Option (Grid 12) := box27689_5_gram33_rightRows.map Grid.ofRows
private theorem box27689_5_gram33_right_eq : splitChild? row27689Orientation.signs box27689_5_gram33_run0 0 0 3 7 (46320131791667) true = box27689_5_gram33_right := by decide +kernel

private def box27689_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram33_left.bind (run row27689Orientation.signs 23 0x52b6b573b27352733210b3942173b4902130321075a3b0832173537140313270213043b9b3878073437170313270))).map Grid.toRows)
private def box27689_5_gram34_run0 : Option (Grid 12) := box27689_5_gram34_run0Rows.map Grid.ofRows
private theorem box27689_5_gram34_run0_eq : (box27689_5_gram33_left.bind (run row27689Orientation.signs 23 0x52b6b573b27352733210b3942173b4902130321075a3b0832173537140313270213043b9b3878073437170313270)) = box27689_5_gram34_run0 := by decide +kernel

private theorem box27689_5_gram34_run : box27689_5_gram33_left.bind (run row27689Orientation.signs 23 0x52b6b573b27352733210b3942173b4902130321075a3b0832173537140313270213043b9b3878073437170313270) = box27689_5_gram34_run0 :=
  box27689_5_gram34_run0_eq

def box27689_5_gram34 : Tree 12 := .close 23 0x52b6b573b27352733210b3942173b4902130321075a3b0832173537140313270213043b9b3878073437170313270
private theorem box27689_5_gram34_checked : box27689_5_gram34.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram33_left = true :=
  Tree.checkToFrom_close_eq box27689_5_gram34_run (by decide +kernel)

private def box27689_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram33_right.bind (run row27689Orientation.signs 12 0x50737051b17575a3b573507353717051504175a35471a387))).map Grid.toRows)
private def box27689_5_gram35_run0 : Option (Grid 12) := box27689_5_gram35_run0Rows.map Grid.ofRows
private theorem box27689_5_gram35_run0_eq : (box27689_5_gram33_right.bind (run row27689Orientation.signs 12 0x50737051b17575a3b573507353717051504175a35471a387)) = box27689_5_gram35_run0 := by decide +kernel

private theorem box27689_5_gram35_run : box27689_5_gram33_right.bind (run row27689Orientation.signs 12 0x50737051b17575a3b573507353717051504175a35471a387) = box27689_5_gram35_run0 :=
  box27689_5_gram35_run0_eq

private def box27689_5_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram35_run0 0 0 1 7 (-54049981301891) false).map Grid.toRows)
private def box27689_5_gram35_left : Option (Grid 12) := box27689_5_gram35_leftRows.map Grid.ofRows
private theorem box27689_5_gram35_left_eq : splitChild? row27689Orientation.signs box27689_5_gram35_run0 0 0 1 7 (-54049981301891) false = box27689_5_gram35_left := by decide +kernel

private def box27689_5_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram35_run0 0 0 1 7 (-54049981301891) true).map Grid.toRows)
private def box27689_5_gram35_right : Option (Grid 12) := box27689_5_gram35_rightRows.map Grid.ofRows
private theorem box27689_5_gram35_right_eq : splitChild? row27689Orientation.signs box27689_5_gram35_run0 0 0 1 7 (-54049981301891) true = box27689_5_gram35_right := by decide +kernel

private def box27689_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram35_left.bind (run row27689Orientation.signs 7 0xb375b17575a3b173537170517031))).map Grid.toRows)
private def box27689_5_gram36_run0 : Option (Grid 12) := box27689_5_gram36_run0Rows.map Grid.ofRows
private theorem box27689_5_gram36_run0_eq : (box27689_5_gram35_left.bind (run row27689Orientation.signs 7 0xb375b17575a3b173537170517031)) = box27689_5_gram36_run0 := by decide +kernel

private theorem box27689_5_gram36_run : box27689_5_gram35_left.bind (run row27689Orientation.signs 7 0xb375b17575a3b173537170517031) = box27689_5_gram36_run0 :=
  box27689_5_gram36_run0_eq

private def box27689_5_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram36_run0 0 0 3 7 (57726157990841) false).map Grid.toRows)
private def box27689_5_gram36_left : Option (Grid 12) := box27689_5_gram36_leftRows.map Grid.ofRows
private theorem box27689_5_gram36_left_eq : splitChild? row27689Orientation.signs box27689_5_gram36_run0 0 0 3 7 (57726157990841) false = box27689_5_gram36_left := by decide +kernel

private def box27689_5_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram36_run0 0 0 3 7 (57726157990841) true).map Grid.toRows)
private def box27689_5_gram36_right : Option (Grid 12) := box27689_5_gram36_rightRows.map Grid.ofRows
private theorem box27689_5_gram36_right_eq : splitChild? row27689Orientation.signs box27689_5_gram36_run0 0 0 3 7 (57726157990841) true = box27689_5_gram36_right := by decide +kernel

private def box27689_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram36_left.bind (run row27689Orientation.signs 11 0x7352327052b675a3b573b2735273b371537170313270))).map Grid.toRows)
private def box27689_5_gram37_run0 : Option (Grid 12) := box27689_5_gram37_run0Rows.map Grid.ofRows
private theorem box27689_5_gram37_run0_eq : (box27689_5_gram36_left.bind (run row27689Orientation.signs 11 0x7352327052b675a3b573b2735273b371537170313270)) = box27689_5_gram37_run0 := by decide +kernel

private theorem box27689_5_gram37_run : box27689_5_gram36_left.bind (run row27689Orientation.signs 11 0x7352327052b675a3b573b2735273b371537170313270) = box27689_5_gram37_run0 :=
  box27689_5_gram37_run0_eq

def box27689_5_gram37 : Tree 12 := .close 11 0x7352327052b675a3b573b2735273b371537170313270
private theorem box27689_5_gram37_checked : box27689_5_gram37.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram36_left = true :=
  Tree.checkToFrom_close_eq box27689_5_gram37_run (by decide +kernel)

private def box27689_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram36_right.bind (run row27689Orientation.signs 13 0xa273a25353a2a3523270a38752b6b573b273a273527370313270))).map Grid.toRows)
private def box27689_5_gram38_run0 : Option (Grid 12) := box27689_5_gram38_run0Rows.map Grid.ofRows
private theorem box27689_5_gram38_run0_eq : (box27689_5_gram36_right.bind (run row27689Orientation.signs 13 0xa273a25353a2a3523270a38752b6b573b273a273527370313270)) = box27689_5_gram38_run0 := by decide +kernel

private theorem box27689_5_gram38_run : box27689_5_gram36_right.bind (run row27689Orientation.signs 13 0xa273a25353a2a3523270a38752b6b573b273a273527370313270) = box27689_5_gram38_run0 :=
  box27689_5_gram38_run0_eq

def box27689_5_gram38 : Tree 12 := .close 13 0xa273a25353a2a3523270a38752b6b573b273a273527370313270
private theorem box27689_5_gram38_checked : box27689_5_gram38.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram36_right = true :=
  Tree.checkToFrom_close_eq box27689_5_gram38_run (by decide +kernel)

def box27689_5_gram36 : Tree 12 := .split 7 0xb375b17575a3b173537170517031 3 7 (57726157990841) box27689_5_gram37 box27689_5_gram38
private theorem box27689_5_gram36_checked : box27689_5_gram36.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram35_left = true :=
  Tree.checkToFrom_split_eq box27689_5_gram36_run box27689_5_gram36_left_eq box27689_5_gram36_right_eq box27689_5_gram37_checked box27689_5_gram38_checked

private def box27689_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram35_right.bind (run row27689Orientation.signs 21 0x327575a353a2a3527352327052b6b273a2735273b571537170513270b375b17575a3b173537170517031))).map Grid.toRows)
private def box27689_5_gram39_run0 : Option (Grid 12) := box27689_5_gram39_run0Rows.map Grid.ofRows
private theorem box27689_5_gram39_run0_eq : (box27689_5_gram35_right.bind (run row27689Orientation.signs 21 0x327575a353a2a3527352327052b6b273a2735273b571537170513270b375b17575a3b173537170517031)) = box27689_5_gram39_run0 := by decide +kernel

private theorem box27689_5_gram39_run : box27689_5_gram35_right.bind (run row27689Orientation.signs 21 0x327575a353a2a3527352327052b6b273a2735273b571537170513270b375b17575a3b173537170517031) = box27689_5_gram39_run0 :=
  box27689_5_gram39_run0_eq

def box27689_5_gram39 : Tree 12 := .close 21 0x327575a353a2a3527352327052b6b273a2735273b571537170513270b375b17575a3b173537170517031
private theorem box27689_5_gram39_checked : box27689_5_gram39.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram35_right = true :=
  Tree.checkToFrom_close_eq box27689_5_gram39_run (by decide +kernel)

def box27689_5_gram35 : Tree 12 := .split 12 0x50737051b17575a3b573507353717051504175a35471a387 1 7 (-54049981301891) box27689_5_gram36 box27689_5_gram39
private theorem box27689_5_gram35_checked : box27689_5_gram35.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram33_right = true :=
  Tree.checkToFrom_split_eq box27689_5_gram35_run box27689_5_gram35_left_eq box27689_5_gram35_right_eq box27689_5_gram36_checked box27689_5_gram39_checked

def box27689_5_gram33 : Tree 12 := .split 1 0x7031 3 7 (46320131791667) box27689_5_gram34 box27689_5_gram35
private theorem box27689_5_gram33_checked : box27689_5_gram33.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram32_left = true :=
  Tree.checkToFrom_split_eq box27689_5_gram33_run box27689_5_gram33_left_eq box27689_5_gram33_right_eq box27689_5_gram34_checked box27689_5_gram35_checked

private def box27689_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram32_right.bind (run row27689Orientation.signs 29 0xa17575a375325371321052b6b571b271213032105273b1732173b37121303210b17575a3b173217321303210217332702130a187b57353717031))).map Grid.toRows)
private def box27689_5_gram40_run0 : Option (Grid 12) := box27689_5_gram40_run0Rows.map Grid.ofRows
private theorem box27689_5_gram40_run0_eq : (box27689_5_gram32_right.bind (run row27689Orientation.signs 29 0xa17575a375325371321052b6b571b271213032105273b1732173b37121303210b17575a3b173217321303210217332702130a187b57353717031)) = box27689_5_gram40_run0 := by decide +kernel

private theorem box27689_5_gram40_run : box27689_5_gram32_right.bind (run row27689Orientation.signs 29 0xa17575a375325371321052b6b571b271213032105273b1732173b37121303210b17575a3b173217321303210217332702130a187b57353717031) = box27689_5_gram40_run0 :=
  box27689_5_gram40_run0_eq

def box27689_5_gram40 : Tree 12 := .close 29 0xa17575a375325371321052b6b571b271213032105273b1732173b37121303210b17575a3b173217321303210217332702130a187b57353717031
private theorem box27689_5_gram40_checked : box27689_5_gram40.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram32_right = true :=
  Tree.checkToFrom_close_eq box27689_5_gram40_run (by decide +kernel)

def box27689_5_gram32 : Tree 12 := .split 5 0xb49343a7a471b38775a3 1 7 (-42361172280489) box27689_5_gram33 box27689_5_gram40
private theorem box27689_5_gram32_checked : box27689_5_gram32.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram31_left = true :=
  Tree.checkToFrom_split_eq box27689_5_gram32_run box27689_5_gram32_left_eq box27689_5_gram32_right_eq box27689_5_gram33_checked box27689_5_gram40_checked

private def box27689_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram31_right.bind (run row27689Orientation.signs 1 0xa387))).map Grid.toRows)
private def box27689_5_gram41_run0 : Option (Grid 12) := box27689_5_gram41_run0Rows.map Grid.ofRows
private theorem box27689_5_gram41_run0_eq : (box27689_5_gram31_right.bind (run row27689Orientation.signs 1 0xa387)) = box27689_5_gram41_run0 := by decide +kernel

private theorem box27689_5_gram41_run : box27689_5_gram31_right.bind (run row27689Orientation.signs 1 0xa387) = box27689_5_gram41_run0 :=
  box27689_5_gram41_run0_eq

private def box27689_5_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram41_run0 0 0 1 7 (-42361172280489) false).map Grid.toRows)
private def box27689_5_gram41_left : Option (Grid 12) := box27689_5_gram41_leftRows.map Grid.ofRows
private theorem box27689_5_gram41_left_eq : splitChild? row27689Orientation.signs box27689_5_gram41_run0 0 0 1 7 (-42361172280489) false = box27689_5_gram41_left := by decide +kernel

private def box27689_5_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram41_run0 0 0 1 7 (-42361172280489) true).map Grid.toRows)
private def box27689_5_gram41_right : Option (Grid 12) := box27689_5_gram41_rightRows.map Grid.ofRows
private theorem box27689_5_gram41_right_eq : splitChild? row27689Orientation.signs box27689_5_gram41_run0 0 0 1 7 (-42361172280489) true = box27689_5_gram41_right := by decide +kernel

private def box27689_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram41_left.bind (run row27689Orientation.signs 4 0x75a375a1a471a187))).map Grid.toRows)
private def box27689_5_gram42_run0 : Option (Grid 12) := box27689_5_gram42_run0Rows.map Grid.ofRows
private theorem box27689_5_gram42_run0_eq : (box27689_5_gram41_left.bind (run row27689Orientation.signs 4 0x75a375a1a471a187)) = box27689_5_gram42_run0 := by decide +kernel

private theorem box27689_5_gram42_run : box27689_5_gram41_left.bind (run row27689Orientation.signs 4 0x75a375a1a471a187) = box27689_5_gram42_run0 :=
  box27689_5_gram42_run0_eq

private def box27689_5_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram42_run0 0 0 3 7 (91944236588365) false).map Grid.toRows)
private def box27689_5_gram42_left : Option (Grid 12) := box27689_5_gram42_leftRows.map Grid.ofRows
private theorem box27689_5_gram42_left_eq : splitChild? row27689Orientation.signs box27689_5_gram42_run0 0 0 3 7 (91944236588365) false = box27689_5_gram42_left := by decide +kernel

private def box27689_5_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram42_run0 0 0 3 7 (91944236588365) true).map Grid.toRows)
private def box27689_5_gram42_right : Option (Grid 12) := box27689_5_gram42_rightRows.map Grid.ofRows
private theorem box27689_5_gram42_right_eq : splitChild? row27689Orientation.signs box27689_5_gram42_run0 0 0 3 7 (91944236588365) true = box27689_5_gram42_right := by decide +kernel

private def box27689_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram42_left.bind (run row27689Orientation.signs 9 0xb375b17575a3507343a7a38775a3b5737031))).map Grid.toRows)
private def box27689_5_gram43_run0 : Option (Grid 12) := box27689_5_gram43_run0Rows.map Grid.ofRows
private theorem box27689_5_gram43_run0_eq : (box27689_5_gram42_left.bind (run row27689Orientation.signs 9 0xb375b17575a3507343a7a38775a3b5737031)) = box27689_5_gram43_run0 := by decide +kernel

private theorem box27689_5_gram43_run : box27689_5_gram42_left.bind (run row27689Orientation.signs 9 0xb375b17575a3507343a7a38775a3b5737031) = box27689_5_gram43_run0 :=
  box27689_5_gram43_run0_eq

private def box27689_5_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram43_run0 0 0 1 7 (-54049981301891) false).map Grid.toRows)
private def box27689_5_gram43_left : Option (Grid 12) := box27689_5_gram43_leftRows.map Grid.ofRows
private theorem box27689_5_gram43_left_eq : splitChild? row27689Orientation.signs box27689_5_gram43_run0 0 0 1 7 (-54049981301891) false = box27689_5_gram43_left := by decide +kernel

private def box27689_5_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram43_run0 0 0 1 7 (-54049981301891) true).map Grid.toRows)
private def box27689_5_gram43_right : Option (Grid 12) := box27689_5_gram43_rightRows.map Grid.ofRows
private theorem box27689_5_gram43_right_eq : splitChild? row27689Orientation.signs box27689_5_gram43_run0 0 0 1 7 (-54049981301891) true = box27689_5_gram43_right := by decide +kernel

private def box27689_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram43_left.bind (run row27689Orientation.signs 28 0xb175617575a321735371705176213270b375617575a3217353717051327061a575a3b19370515031a1878173914386715371437182717031))).map Grid.toRows)
private def box27689_5_gram44_run0 : Option (Grid 12) := box27689_5_gram44_run0Rows.map Grid.ofRows
private theorem box27689_5_gram44_run0_eq : (box27689_5_gram43_left.bind (run row27689Orientation.signs 28 0xb175617575a321735371705176213270b375617575a3217353717051327061a575a3b19370515031a1878173914386715371437182717031)) = box27689_5_gram44_run0 := by decide +kernel

private theorem box27689_5_gram44_run : box27689_5_gram43_left.bind (run row27689Orientation.signs 28 0xb175617575a321735371705176213270b375617575a3217353717051327061a575a3b19370515031a1878173914386715371437182717031) = box27689_5_gram44_run0 :=
  box27689_5_gram44_run0_eq

private def box27689_5_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram44_run0 0 0 3 7 (80538210389190) false).map Grid.toRows)
private def box27689_5_gram44_left : Option (Grid 12) := box27689_5_gram44_leftRows.map Grid.ofRows
private theorem box27689_5_gram44_left_eq : splitChild? row27689Orientation.signs box27689_5_gram44_run0 0 0 3 7 (80538210389190) false = box27689_5_gram44_left := by decide +kernel

private def box27689_5_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram44_run0 0 0 3 7 (80538210389190) true).map Grid.toRows)
private def box27689_5_gram44_right : Option (Grid 12) := box27689_5_gram44_rightRows.map Grid.ofRows
private theorem box27689_5_gram44_right_eq : splitChild? row27689Orientation.signs box27689_5_gram44_run0 0 0 3 7 (80538210389190) true = box27689_5_gram44_right := by decide +kernel

private def box27689_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram44_left.bind (run row27689Orientation.signs 25 0xb275b26575a352a3a273b562b5715371b261b2a8a38752b6b175617575a3b193ba73b573b273827352739143437176213270))).map Grid.toRows)
private def box27689_5_gram45_run0 : Option (Grid 12) := box27689_5_gram45_run0Rows.map Grid.ofRows
private theorem box27689_5_gram45_run0_eq : (box27689_5_gram44_left.bind (run row27689Orientation.signs 25 0xb275b26575a352a3a273b562b5715371b261b2a8a38752b6b175617575a3b193ba73b573b273827352739143437176213270)) = box27689_5_gram45_run0 := by decide +kernel

private theorem box27689_5_gram45_run : box27689_5_gram44_left.bind (run row27689Orientation.signs 25 0xb275b26575a352a3a273b562b5715371b261b2a8a38752b6b175617575a3b193ba73b573b273827352739143437176213270) = box27689_5_gram45_run0 :=
  box27689_5_gram45_run0_eq

def box27689_5_gram45 : Tree 12 := .close 25 0xb275b26575a352a3a273b562b5715371b261b2a8a38752b6b175617575a3b193ba73b573b273827352739143437176213270
private theorem box27689_5_gram45_checked : box27689_5_gram45.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram44_left = true :=
  Tree.checkToFrom_close_eq box27689_5_gram45_run (by decide +kernel)

private def box27689_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram44_right.bind (run row27689Orientation.signs 32 0x70b6b07676b5b785b765b06575a3b083857380736072b56276b1b2816081b5715371b26170517621218085a7a38752b6b175617575a3b193b573b2738273527381738073914386b153714371703176213270))).map Grid.toRows)
private def box27689_5_gram46_run0 : Option (Grid 12) := box27689_5_gram46_run0Rows.map Grid.ofRows
private theorem box27689_5_gram46_run0_eq : (box27689_5_gram44_right.bind (run row27689Orientation.signs 32 0x70b6b07676b5b785b765b06575a3b083857380736072b56276b1b2816081b5715371b26170517621218085a7a38752b6b175617575a3b193b573b2738273527381738073914386b153714371703176213270)) = box27689_5_gram46_run0 := by decide +kernel

private def box27689_5_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram46_run0.bind (run row27689Orientation.signs 9 0x70b6b07676b5b785b765b06575a3b0838573))).map Grid.toRows)
private def box27689_5_gram46_run32 : Option (Grid 12) := box27689_5_gram46_run32Rows.map Grid.ofRows
private theorem box27689_5_gram46_run32_eq : (box27689_5_gram46_run0.bind (run row27689Orientation.signs 9 0x70b6b07676b5b785b765b06575a3b0838573)) = box27689_5_gram46_run32 := by decide +kernel

private theorem box27689_5_gram46_run : box27689_5_gram44_right.bind (run row27689Orientation.signs 41 0x70b6b07676b5b785b765b06575a3b083857380736072b56276b1b2816081b5715371b26170517621218085a7a38752b6b175617575a3b193b573b2738273527381738073914386b153714371703176213270) = box27689_5_gram46_run32 :=
  run_from_eq row27689Orientation.signs 32 9 0x70b6b07676b5b785b765b06575a3b083857380736072b56276b1b2816081b5715371b26170517621218085a7a38752b6b175617575a3b193b573b2738273527381738073914386b153714371703176213270 box27689_5_gram46_run0_eq (box27689_5_gram46_run32_eq)

def box27689_5_gram46 : Tree 12 := .close 41 0x70b6b07676b5b785b765b06575a3b083857380736072b56276b1b2816081b5715371b26170517621218085a7a38752b6b175617575a3b193b573b2738273527381738073914386b153714371703176213270
private theorem box27689_5_gram46_checked : box27689_5_gram46.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram44_right = true :=
  Tree.checkToFrom_close_eq box27689_5_gram46_run (by decide +kernel)

def box27689_5_gram44 : Tree 12 := .split 28 0xb175617575a321735371705176213270b375617575a3217353717051327061a575a3b19370515031a1878173914386715371437182717031 3 7 (80538210389190) box27689_5_gram45 box27689_5_gram46
private theorem box27689_5_gram44_checked : box27689_5_gram44.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram43_left = true :=
  Tree.checkToFrom_split_eq box27689_5_gram44_run box27689_5_gram44_left_eq box27689_5_gram44_right_eq box27689_5_gram45_checked box27689_5_gram46_checked

private def box27689_5_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram43_right.bind (run row27689Orientation.signs 7 0x3270b17575a3b173537170517031))).map Grid.toRows)
private def box27689_5_gram47_run0 : Option (Grid 12) := box27689_5_gram47_run0Rows.map Grid.ofRows
private theorem box27689_5_gram47_run0_eq : (box27689_5_gram43_right.bind (run row27689Orientation.signs 7 0x3270b17575a3b173537170517031)) = box27689_5_gram47_run0 := by decide +kernel

private theorem box27689_5_gram47_run : box27689_5_gram43_right.bind (run row27689Orientation.signs 7 0x3270b17575a3b173537170517031) = box27689_5_gram47_run0 :=
  box27689_5_gram47_run0_eq

private def box27689_5_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram47_run0 0 0 3 7 (80538210389190) false).map Grid.toRows)
private def box27689_5_gram47_left : Option (Grid 12) := box27689_5_gram47_leftRows.map Grid.ofRows
private theorem box27689_5_gram47_left_eq : splitChild? row27689Orientation.signs box27689_5_gram47_run0 0 0 3 7 (80538210389190) false = box27689_5_gram47_left := by decide +kernel

private def box27689_5_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram47_run0 0 0 3 7 (80538210389190) true).map Grid.toRows)
private def box27689_5_gram47_right : Option (Grid 12) := box27689_5_gram47_rightRows.map Grid.ofRows
private theorem box27689_5_gram47_right_eq : splitChild? row27689Orientation.signs box27689_5_gram47_run0 0 0 3 7 (80538210389190) true = box27689_5_gram47_right := by decide +kernel

private def box27689_5_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram47_left.bind (run row27689Orientation.signs 12 0xa3523270a38752b6b573b273a2735273b371537170313270))).map Grid.toRows)
private def box27689_5_gram48_run0 : Option (Grid 12) := box27689_5_gram48_run0Rows.map Grid.ofRows
private theorem box27689_5_gram48_run0_eq : (box27689_5_gram47_left.bind (run row27689Orientation.signs 12 0xa3523270a38752b6b573b273a2735273b371537170313270)) = box27689_5_gram48_run0 := by decide +kernel

private theorem box27689_5_gram48_run : box27689_5_gram47_left.bind (run row27689Orientation.signs 12 0xa3523270a38752b6b573b273a2735273b371537170313270) = box27689_5_gram48_run0 :=
  box27689_5_gram48_run0_eq

def box27689_5_gram48 : Tree 12 := .close 12 0xa3523270a38752b6b573b273a2735273b371537170313270
private theorem box27689_5_gram48_checked : box27689_5_gram48.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram47_left = true :=
  Tree.checkToFrom_close_eq box27689_5_gram48_run (by decide +kernel)

private def box27689_5_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram47_right.bind (run row27689Orientation.signs 16 0x52b65273b562b281b57152b675a3b193b2738273527381732173914353714371))).map Grid.toRows)
private def box27689_5_gram49_run0 : Option (Grid 12) := box27689_5_gram49_run0Rows.map Grid.ofRows
private theorem box27689_5_gram49_run0_eq : (box27689_5_gram47_right.bind (run row27689Orientation.signs 16 0x52b65273b562b281b57152b675a3b193b2738273527381732173914353714371)) = box27689_5_gram49_run0 := by decide +kernel

private theorem box27689_5_gram49_run : box27689_5_gram47_right.bind (run row27689Orientation.signs 16 0x52b65273b562b281b57152b675a3b193b2738273527381732173914353714371) = box27689_5_gram49_run0 :=
  box27689_5_gram49_run0_eq

def box27689_5_gram49 : Tree 12 := .close 16 0x52b65273b562b281b57152b675a3b193b2738273527381732173914353714371
private theorem box27689_5_gram49_checked : box27689_5_gram49.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram47_right = true :=
  Tree.checkToFrom_close_eq box27689_5_gram49_run (by decide +kernel)

def box27689_5_gram47 : Tree 12 := .split 7 0x3270b17575a3b173537170517031 3 7 (80538210389190) box27689_5_gram48 box27689_5_gram49
private theorem box27689_5_gram47_checked : box27689_5_gram47.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram43_right = true :=
  Tree.checkToFrom_split_eq box27689_5_gram47_run box27689_5_gram47_left_eq box27689_5_gram47_right_eq box27689_5_gram48_checked box27689_5_gram49_checked

def box27689_5_gram43 : Tree 12 := .split 9 0xb375b17575a3507343a7a38775a3b5737031 1 7 (-54049981301891) box27689_5_gram44 box27689_5_gram47
private theorem box27689_5_gram43_checked : box27689_5_gram43.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram42_left = true :=
  Tree.checkToFrom_split_eq box27689_5_gram43_run box27689_5_gram43_left_eq box27689_5_gram43_right_eq box27689_5_gram44_checked box27689_5_gram47_checked

private def box27689_5_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram42_right.bind (run row27689Orientation.signs 13 0x75a35471537175a3537175a3537175a35371a38775a350735371))).map Grid.toRows)
private def box27689_5_gram50_run0 : Option (Grid 12) := box27689_5_gram50_run0Rows.map Grid.ofRows
private theorem box27689_5_gram50_run0_eq : (box27689_5_gram42_right.bind (run row27689Orientation.signs 13 0x75a35471537175a3537175a3537175a35371a38775a350735371)) = box27689_5_gram50_run0 := by decide +kernel

private theorem box27689_5_gram50_run : box27689_5_gram42_right.bind (run row27689Orientation.signs 13 0x75a35471537175a3537175a3537175a35371a38775a350735371) = box27689_5_gram50_run0 :=
  box27689_5_gram50_run0_eq

private def box27689_5_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram50_run0 0 0 1 7 (-54049981301891) false).map Grid.toRows)
private def box27689_5_gram50_left : Option (Grid 12) := box27689_5_gram50_leftRows.map Grid.ofRows
private theorem box27689_5_gram50_left_eq : splitChild? row27689Orientation.signs box27689_5_gram50_run0 0 0 1 7 (-54049981301891) false = box27689_5_gram50_left := by decide +kernel

private def box27689_5_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram50_run0 0 0 1 7 (-54049981301891) true).map Grid.toRows)
private def box27689_5_gram50_right : Option (Grid 12) := box27689_5_gram50_rightRows.map Grid.ofRows
private theorem box27689_5_gram50_right_eq : splitChild? row27689Orientation.signs box27689_5_gram50_run0 0 0 1 7 (-54049981301891) true = box27689_5_gram50_right := by decide +kernel

private def box27689_5_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram50_left.bind (run row27689Orientation.signs 32 0x81b6b1768675617575a3b19385739143735143517621218085a7a387617575a382735471537182717351327061a5b37575a38073a1535371437132717351705170315031))).map Grid.toRows)
private def box27689_5_gram51_run0 : Option (Grid 12) := box27689_5_gram51_run0Rows.map Grid.ofRows
private theorem box27689_5_gram51_run0_eq : (box27689_5_gram50_left.bind (run row27689Orientation.signs 32 0x81b6b1768675617575a3b19385739143735143517621218085a7a387617575a382735471537182717351327061a5b37575a38073a1535371437132717351705170315031)) = box27689_5_gram51_run0 := by decide +kernel

private def box27689_5_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram51_run0.bind (run row27689Orientation.signs 2 0x81b6b176))).map Grid.toRows)
private def box27689_5_gram51_run32 : Option (Grid 12) := box27689_5_gram51_run32Rows.map Grid.ofRows
private theorem box27689_5_gram51_run32_eq : (box27689_5_gram51_run0.bind (run row27689Orientation.signs 2 0x81b6b176)) = box27689_5_gram51_run32 := by decide +kernel

private theorem box27689_5_gram51_run : box27689_5_gram50_left.bind (run row27689Orientation.signs 34 0x81b6b1768675617575a3b19385739143735143517621218085a7a387617575a382735471537182717351327061a5b37575a38073a1535371437132717351705170315031) = box27689_5_gram51_run32 :=
  run_from_eq row27689Orientation.signs 32 2 0x81b6b1768675617575a3b19385739143735143517621218085a7a387617575a382735471537182717351327061a5b37575a38073a1535371437132717351705170315031 box27689_5_gram51_run0_eq (box27689_5_gram51_run32_eq)

def box27689_5_gram51 : Tree 12 := .close 34 0x81b6b1768675617575a3b19385739143735143517621218085a7a387617575a382735471537182717351327061a5b37575a38073a1535371437132717351705170315031
private theorem box27689_5_gram51_checked : box27689_5_gram51.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram50_left = true :=
  Tree.checkToFrom_close_eq box27689_5_gram51_run (by decide +kernel)

private def box27689_5_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram50_right.bind (run row27689Orientation.signs 32 0xb094b493b072b781b481b261b176617576212180617575a3b193b0838273537182714031327061a5b37575a381738073a1539143537143714351705170315031))).map Grid.toRows)
private def box27689_5_gram52_run0 : Option (Grid 12) := box27689_5_gram52_run0Rows.map Grid.ofRows
private theorem box27689_5_gram52_run0_eq : (box27689_5_gram50_right.bind (run row27689Orientation.signs 32 0xb094b493b072b781b481b261b176617576212180617575a3b193b0838273537182714031327061a5b37575a381738073a1539143537143714351705170315031)) = box27689_5_gram52_run0 := by decide +kernel

private theorem box27689_5_gram52_run : box27689_5_gram50_right.bind (run row27689Orientation.signs 32 0xb094b493b072b781b481b261b176617576212180617575a3b193b0838273537182714031327061a5b37575a381738073a1539143537143714351705170315031) = box27689_5_gram52_run0 :=
  box27689_5_gram52_run0_eq

def box27689_5_gram52 : Tree 12 := .close 32 0xb094b493b072b781b481b261b176617576212180617575a3b193b0838273537182714031327061a5b37575a381738073a1539143537143714351705170315031
private theorem box27689_5_gram52_checked : box27689_5_gram52.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram50_right = true :=
  Tree.checkToFrom_close_eq box27689_5_gram52_run (by decide +kernel)

def box27689_5_gram50 : Tree 12 := .split 13 0x75a35471537175a3537175a3537175a35371a38775a350735371 1 7 (-54049981301891) box27689_5_gram51 box27689_5_gram52
private theorem box27689_5_gram50_checked : box27689_5_gram50.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram42_right = true :=
  Tree.checkToFrom_split_eq box27689_5_gram50_run box27689_5_gram50_left_eq box27689_5_gram50_right_eq box27689_5_gram51_checked box27689_5_gram52_checked

def box27689_5_gram42 : Tree 12 := .split 4 0x75a375a1a471a187 3 7 (91944236588365) box27689_5_gram43 box27689_5_gram50
private theorem box27689_5_gram42_checked : box27689_5_gram42.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram41_left = true :=
  Tree.checkToFrom_split_eq box27689_5_gram42_run box27689_5_gram42_left_eq box27689_5_gram42_right_eq box27689_5_gram43_checked box27689_5_gram50_checked

private def box27689_5_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram41_right.bind (run row27689Orientation.signs 6 0xb193b37575a3914343717541))).map Grid.toRows)
private def box27689_5_gram53_run0 : Option (Grid 12) := box27689_5_gram53_run0Rows.map Grid.ofRows
private theorem box27689_5_gram53_run0_eq : (box27689_5_gram41_right.bind (run row27689Orientation.signs 6 0xb193b37575a3914343717541)) = box27689_5_gram53_run0 := by decide +kernel

private theorem box27689_5_gram53_run : box27689_5_gram41_right.bind (run row27689Orientation.signs 6 0xb193b37575a3914343717541) = box27689_5_gram53_run0 :=
  box27689_5_gram53_run0_eq

private def box27689_5_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram53_run0 0 0 3 7 (91944236588365) false).map Grid.toRows)
private def box27689_5_gram53_left : Option (Grid 12) := box27689_5_gram53_leftRows.map Grid.ofRows
private theorem box27689_5_gram53_left_eq : splitChild? row27689Orientation.signs box27689_5_gram53_run0 0 0 3 7 (91944236588365) false = box27689_5_gram53_left := by decide +kernel

private def box27689_5_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram53_run0 0 0 3 7 (91944236588365) true).map Grid.toRows)
private def box27689_5_gram53_right : Option (Grid 12) := box27689_5_gram53_rightRows.map Grid.ofRows
private theorem box27689_5_gram53_right_eq : splitChild? row27689Orientation.signs box27689_5_gram53_run0 0 0 3 7 (91944236588365) true = box27689_5_gram53_right := by decide +kernel

private def box27689_5_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram53_left.bind (run row27689Orientation.signs 4 0x75a3a387b1735371))).map Grid.toRows)
private def box27689_5_gram54_run0 : Option (Grid 12) := box27689_5_gram54_run0Rows.map Grid.ofRows
private theorem box27689_5_gram54_run0_eq : (box27689_5_gram53_left.bind (run row27689Orientation.signs 4 0x75a3a387b1735371)) = box27689_5_gram54_run0 := by decide +kernel

private theorem box27689_5_gram54_run : box27689_5_gram53_left.bind (run row27689Orientation.signs 4 0x75a3a387b1735371) = box27689_5_gram54_run0 :=
  box27689_5_gram54_run0_eq

private def box27689_5_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram54_run0 0 0 1 7 (-30672363259088) false).map Grid.toRows)
private def box27689_5_gram54_left : Option (Grid 12) := box27689_5_gram54_leftRows.map Grid.ofRows
private theorem box27689_5_gram54_left_eq : splitChild? row27689Orientation.signs box27689_5_gram54_run0 0 0 1 7 (-30672363259088) false = box27689_5_gram54_left := by decide +kernel

private def box27689_5_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram54_run0 0 0 1 7 (-30672363259088) true).map Grid.toRows)
private def box27689_5_gram54_right : Option (Grid 12) := box27689_5_gram54_rightRows.map Grid.ofRows
private theorem box27689_5_gram54_right_eq : splitChild? row27689Orientation.signs box27689_5_gram54_run0 0 0 1 7 (-30672363259088) true = box27689_5_gram54_right := by decide +kernel

private def box27689_5_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram54_left.bind (run row27689Orientation.signs 23 0x715252b652a3b2732173b57132a0b375b17575a3a273a073b571a051705150313270a187a1758173507353717031))).map Grid.toRows)
private def box27689_5_gram55_run0 : Option (Grid 12) := box27689_5_gram55_run0Rows.map Grid.ofRows
private theorem box27689_5_gram55_run0_eq : (box27689_5_gram54_left.bind (run row27689Orientation.signs 23 0x715252b652a3b2732173b57132a0b375b17575a3a273a073b571a051705150313270a187a1758173507353717031)) = box27689_5_gram55_run0 := by decide +kernel

private theorem box27689_5_gram55_run : box27689_5_gram54_left.bind (run row27689Orientation.signs 23 0x715252b652a3b2732173b57132a0b375b17575a3a273a073b571a051705150313270a187a1758173507353717031) = box27689_5_gram55_run0 :=
  box27689_5_gram55_run0_eq

def box27689_5_gram55 : Tree 12 := .close 23 0x715252b652a3b2732173b57132a0b375b17575a3a273a073b571a051705150313270a187a1758173507353717031
private theorem box27689_5_gram55_checked : box27689_5_gram55.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram54_left = true :=
  Tree.checkToFrom_close_eq box27689_5_gram55_run (by decide +kernel)

private def box27689_5_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram54_right.bind (run row27689Orientation.signs 3 0x738181748173))).map Grid.toRows)
private def box27689_5_gram56_run0 : Option (Grid 12) := box27689_5_gram56_run0Rows.map Grid.ofRows
private theorem box27689_5_gram56_run0_eq : (box27689_5_gram54_right.bind (run row27689Orientation.signs 3 0x738181748173)) = box27689_5_gram56_run0 := by decide +kernel

private theorem box27689_5_gram56_run : box27689_5_gram54_right.bind (run row27689Orientation.signs 3 0x738181748173) = box27689_5_gram56_run0 :=
  box27689_5_gram56_run0_eq

def box27689_5_gram56 : Tree 12 := .close 3 0x738181748173
private theorem box27689_5_gram56_checked : box27689_5_gram56.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram54_right = true :=
  Tree.checkToFrom_close_eq box27689_5_gram56_run (by decide +kernel)

def box27689_5_gram54 : Tree 12 := .split 4 0x75a3a387b1735371 1 7 (-30672363259088) box27689_5_gram55 box27689_5_gram56
private theorem box27689_5_gram54_checked : box27689_5_gram54.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram53_left = true :=
  Tree.checkToFrom_split_eq box27689_5_gram54_run box27689_5_gram54_left_eq box27689_5_gram54_right_eq box27689_5_gram55_checked box27689_5_gram56_checked

private def box27689_5_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram53_right.bind (run row27689Orientation.signs 16 0xb573827332a043a761a575a3a073a471a051a387a187a1758173807350737031))).map Grid.toRows)
private def box27689_5_gram57_run0 : Option (Grid 12) := box27689_5_gram57_run0Rows.map Grid.ofRows
private theorem box27689_5_gram57_run0_eq : (box27689_5_gram53_right.bind (run row27689Orientation.signs 16 0xb573827332a043a761a575a3a073a471a051a387a187a1758173807350737031)) = box27689_5_gram57_run0 := by decide +kernel

private theorem box27689_5_gram57_run : box27689_5_gram53_right.bind (run row27689Orientation.signs 16 0xb573827332a043a761a575a3a073a471a051a387a187a1758173807350737031) = box27689_5_gram57_run0 :=
  box27689_5_gram57_run0_eq

private def box27689_5_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram57_run0 0 0 1 7 (-30672363259088) false).map Grid.toRows)
private def box27689_5_gram57_left : Option (Grid 12) := box27689_5_gram57_leftRows.map Grid.ofRows
private theorem box27689_5_gram57_left_eq : splitChild? row27689Orientation.signs box27689_5_gram57_run0 0 0 1 7 (-30672363259088) false = box27689_5_gram57_left := by decide +kernel

private def box27689_5_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram57_run0 0 0 1 7 (-30672363259088) true).map Grid.toRows)
private def box27689_5_gram57_right : Option (Grid 12) := box27689_5_gram57_rightRows.map Grid.ofRows
private theorem box27689_5_gram57_right_eq : splitChild? row27689Orientation.signs box27689_5_gram57_run0 0 0 1 7 (-30672363259088) true = box27689_5_gram57_right := by decide +kernel

private def box27689_5_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram57_left.bind (run row27689Orientation.signs 32 0xb09490a3b493b072b781b481b371b26170515031a940b176617575a3b193b0835371a051403176212180a187b375617575a350a38173217380739143a04380435371437182717031))).map Grid.toRows)
private def box27689_5_gram58_run0 : Option (Grid 12) := box27689_5_gram58_run0Rows.map Grid.ofRows
private theorem box27689_5_gram58_run0_eq : (box27689_5_gram57_left.bind (run row27689Orientation.signs 32 0xb09490a3b493b072b781b481b371b26170515031a940b176617575a3b193b0835371a051403176212180a187b375617575a350a38173217380739143a04380435371437182717031)) = box27689_5_gram58_run0 := by decide +kernel

private def box27689_5_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram58_run0.bind (run row27689Orientation.signs 4 0xb09490a3b493b072))).map Grid.toRows)
private def box27689_5_gram58_run32 : Option (Grid 12) := box27689_5_gram58_run32Rows.map Grid.ofRows
private theorem box27689_5_gram58_run32_eq : (box27689_5_gram58_run0.bind (run row27689Orientation.signs 4 0xb09490a3b493b072)) = box27689_5_gram58_run32 := by decide +kernel

private theorem box27689_5_gram58_run : box27689_5_gram57_left.bind (run row27689Orientation.signs 36 0xb09490a3b493b072b781b481b371b26170515031a940b176617575a3b193b0835371a051403176212180a187b375617575a350a38173217380739143a04380435371437182717031) = box27689_5_gram58_run32 :=
  run_from_eq row27689Orientation.signs 32 4 0xb09490a3b493b072b781b481b371b26170515031a940b176617575a3b193b0835371a051403176212180a187b375617575a350a38173217380739143a04380435371437182717031 box27689_5_gram58_run0_eq (box27689_5_gram58_run32_eq)

def box27689_5_gram58 : Tree 12 := .close 36 0xb09490a3b493b072b781b481b371b26170515031a940b176617575a3b193b0835371a051403176212180a187b375617575a350a38173217380739143a04380435371437182717031
private theorem box27689_5_gram58_checked : box27689_5_gram58.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram57_left = true :=
  Tree.checkToFrom_close_eq box27689_5_gram58_run (by decide +kernel)

private def box27689_5_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram57_right.bind (run row27689Orientation.signs 5 0x31877184817481738471))).map Grid.toRows)
private def box27689_5_gram59_run0 : Option (Grid 12) := box27689_5_gram59_run0Rows.map Grid.ofRows
private theorem box27689_5_gram59_run0_eq : (box27689_5_gram57_right.bind (run row27689Orientation.signs 5 0x31877184817481738471)) = box27689_5_gram59_run0 := by decide +kernel

private theorem box27689_5_gram59_run : box27689_5_gram57_right.bind (run row27689Orientation.signs 5 0x31877184817481738471) = box27689_5_gram59_run0 :=
  box27689_5_gram59_run0_eq

def box27689_5_gram59 : Tree 12 := .close 5 0x31877184817481738471
private theorem box27689_5_gram59_checked : box27689_5_gram59.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram57_right = true :=
  Tree.checkToFrom_close_eq box27689_5_gram59_run (by decide +kernel)

def box27689_5_gram57 : Tree 12 := .split 16 0xb573827332a043a761a575a3a073a471a051a387a187a1758173807350737031 1 7 (-30672363259088) box27689_5_gram58 box27689_5_gram59
private theorem box27689_5_gram57_checked : box27689_5_gram57.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram53_right = true :=
  Tree.checkToFrom_split_eq box27689_5_gram57_run box27689_5_gram57_left_eq box27689_5_gram57_right_eq box27689_5_gram58_checked box27689_5_gram59_checked

def box27689_5_gram53 : Tree 12 := .split 6 0xb193b37575a3914343717541 3 7 (91944236588365) box27689_5_gram54 box27689_5_gram57
private theorem box27689_5_gram53_checked : box27689_5_gram53.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram41_right = true :=
  Tree.checkToFrom_split_eq box27689_5_gram53_run box27689_5_gram53_left_eq box27689_5_gram53_right_eq box27689_5_gram54_checked box27689_5_gram57_checked

def box27689_5_gram41 : Tree 12 := .split 1 0xa387 1 7 (-42361172280489) box27689_5_gram42 box27689_5_gram53
private theorem box27689_5_gram41_checked : box27689_5_gram41.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram31_right = true :=
  Tree.checkToFrom_split_eq box27689_5_gram41_run box27689_5_gram41_left_eq box27689_5_gram41_right_eq box27689_5_gram42_checked box27689_5_gram53_checked

def box27689_5_gram31 : Tree 12 := .split 1 0xa187 3 7 (69132184190016) box27689_5_gram32 box27689_5_gram41
theorem box27689_5_gram31_checked : box27689_5_gram31.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box27689_5_gram31_run box27689_5_gram31_left_eq box27689_5_gram31_right_eq box27689_5_gram32_checked box27689_5_gram41_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
