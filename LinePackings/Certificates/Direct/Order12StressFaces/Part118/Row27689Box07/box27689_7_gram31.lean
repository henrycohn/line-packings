module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box07.Bounds

/-! # Gram checks for row 27689 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27689_7_gram31_run : box27689_7_gram5_right.bind (run row27689Orientation.signs 0 0x0) = box27689_7_gram5_right :=
  run_from_zero row27689Orientation.signs 0 box27689_7_gram5_right

private def box27689_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram5_right 0 0 3 7 (70838004121503) false).map Grid.toRows)
private def box27689_7_gram31_left : Option (Grid 12) := box27689_7_gram31_leftRows.map Grid.ofRows
private theorem box27689_7_gram31_left_eq : splitChild? row27689Orientation.signs box27689_7_gram5_right 0 0 3 7 (70838004121503) false = box27689_7_gram31_left := by decide +kernel

private def box27689_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram5_right 0 0 3 7 (70838004121503) true).map Grid.toRows)
private def box27689_7_gram31_right : Option (Grid 12) := box27689_7_gram31_rightRows.map Grid.ofRows
private theorem box27689_7_gram31_right_eq : splitChild? row27689Orientation.signs box27689_7_gram5_right 0 0 3 7 (70838004121503) true = box27689_7_gram31_right := by decide +kernel

private def box27689_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram31_left.bind (run row27689Orientation.signs 5 0xb173b175b573b38775a3))).map Grid.toRows)
private def box27689_7_gram32_run0 : Option (Grid 12) := box27689_7_gram32_run0Rows.map Grid.ofRows
private theorem box27689_7_gram32_run0_eq : (box27689_7_gram31_left.bind (run row27689Orientation.signs 5 0xb173b175b573b38775a3)) = box27689_7_gram32_run0 := by decide +kernel

private theorem box27689_7_gram32_run : box27689_7_gram31_left.bind (run row27689Orientation.signs 5 0xb173b175b573b38775a3) = box27689_7_gram32_run0 :=
  box27689_7_gram32_run0_eq

private def box27689_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram32_run0 0 0 1 7 (-44346197587930) false).map Grid.toRows)
private def box27689_7_gram32_left : Option (Grid 12) := box27689_7_gram32_leftRows.map Grid.ofRows
private theorem box27689_7_gram32_left_eq : splitChild? row27689Orientation.signs box27689_7_gram32_run0 0 0 1 7 (-44346197587930) false = box27689_7_gram32_left := by decide +kernel

private def box27689_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram32_run0 0 0 1 7 (-44346197587930) true).map Grid.toRows)
private def box27689_7_gram32_right : Option (Grid 12) := box27689_7_gram32_rightRows.map Grid.ofRows
private theorem box27689_7_gram32_right_eq : splitChild? row27689Orientation.signs box27689_7_gram32_run0 0 0 1 7 (-44346197587930) true = box27689_7_gram32_right := by decide +kernel

private def box27689_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram32_left.bind (run row27689Orientation.signs 6 0x43a7a471a187a087b4717031))).map Grid.toRows)
private def box27689_7_gram33_run0 : Option (Grid 12) := box27689_7_gram33_run0Rows.map Grid.ofRows
private theorem box27689_7_gram33_run0_eq : (box27689_7_gram32_left.bind (run row27689Orientation.signs 6 0x43a7a471a187a087b4717031)) = box27689_7_gram33_run0 := by decide +kernel

private theorem box27689_7_gram33_run : box27689_7_gram32_left.bind (run row27689Orientation.signs 6 0x43a7a471a187a087b4717031) = box27689_7_gram33_run0 :=
  box27689_7_gram33_run0_eq

private def box27689_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram33_run0 0 0 3 7 (48187109742757) false).map Grid.toRows)
private def box27689_7_gram33_left : Option (Grid 12) := box27689_7_gram33_leftRows.map Grid.ofRows
private theorem box27689_7_gram33_left_eq : splitChild? row27689Orientation.signs box27689_7_gram33_run0 0 0 3 7 (48187109742757) false = box27689_7_gram33_left := by decide +kernel

private def box27689_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram33_run0 0 0 3 7 (48187109742757) true).map Grid.toRows)
private def box27689_7_gram33_right : Option (Grid 12) := box27689_7_gram33_rightRows.map Grid.ofRows
private theorem box27689_7_gram33_right_eq : splitChild? row27689Orientation.signs box27689_7_gram33_run0 0 0 3 7 (48187109742757) true = box27689_7_gram33_right := by decide +kernel

private def box27689_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram33_left.bind (run row27689Orientation.signs 8 0xb0834031327043b9b387807343717031))).map Grid.toRows)
private def box27689_7_gram34_run0 : Option (Grid 12) := box27689_7_gram34_run0Rows.map Grid.ofRows
private theorem box27689_7_gram34_run0_eq : (box27689_7_gram33_left.bind (run row27689Orientation.signs 8 0xb0834031327043b9b387807343717031)) = box27689_7_gram34_run0 := by decide +kernel

private theorem box27689_7_gram34_run : box27689_7_gram33_left.bind (run row27689Orientation.signs 8 0xb0834031327043b9b387807343717031) = box27689_7_gram34_run0 :=
  box27689_7_gram34_run0_eq

private def box27689_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram34_run0 0 0 1 7 (-55945995645505) false).map Grid.toRows)
private def box27689_7_gram34_left : Option (Grid 12) := box27689_7_gram34_leftRows.map Grid.ofRows
private theorem box27689_7_gram34_left_eq : splitChild? row27689Orientation.signs box27689_7_gram34_run0 0 0 1 7 (-55945995645505) false = box27689_7_gram34_left := by decide +kernel

private def box27689_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram34_run0 0 0 1 7 (-55945995645505) true).map Grid.toRows)
private def box27689_7_gram34_right : Option (Grid 12) := box27689_7_gram34_rightRows.map Grid.ofRows
private theorem box27689_7_gram34_right_eq : splitChild? row27689Orientation.signs box27689_7_gram34_run0 0 0 1 7 (-55945995645505) true = box27689_7_gram34_right := by decide +kernel

private def box27689_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram34_left.bind (run row27689Orientation.signs 15 0x52b6b2735273b5717341327043b9b175b394b17475a3537143717031b490))).map Grid.toRows)
private def box27689_7_gram35_run0 : Option (Grid 12) := box27689_7_gram35_run0Rows.map Grid.ofRows
private theorem box27689_7_gram35_run0_eq : (box27689_7_gram34_left.bind (run row27689Orientation.signs 15 0x52b6b2735273b5717341327043b9b175b394b17475a3537143717031b490)) = box27689_7_gram35_run0 := by decide +kernel

private theorem box27689_7_gram35_run : box27689_7_gram34_left.bind (run row27689Orientation.signs 15 0x52b6b2735273b5717341327043b9b175b394b17475a3537143717031b490) = box27689_7_gram35_run0 :=
  box27689_7_gram35_run0_eq

def box27689_7_gram35 : Tree 12 := .close 15 0x52b6b2735273b5717341327043b9b175b394b17475a3537143717031b490
private theorem box27689_7_gram35_checked : box27689_7_gram35.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram34_left = true :=
  Tree.checkToFrom_close_eq box27689_7_gram35_run (by decide +kernel)

private def box27689_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram34_right.bind (run row27689Orientation.signs 12 0x52b6b573b273527353713210b39475a321734371b4902130))).map Grid.toRows)
private def box27689_7_gram36_run0 : Option (Grid 12) := box27689_7_gram36_run0Rows.map Grid.ofRows
private theorem box27689_7_gram36_run0_eq : (box27689_7_gram34_right.bind (run row27689Orientation.signs 12 0x52b6b573b273527353713210b39475a321734371b4902130)) = box27689_7_gram36_run0 := by decide +kernel

private theorem box27689_7_gram36_run : box27689_7_gram34_right.bind (run row27689Orientation.signs 12 0x52b6b573b273527353713210b39475a321734371b4902130) = box27689_7_gram36_run0 :=
  box27689_7_gram36_run0_eq

def box27689_7_gram36 : Tree 12 := .close 12 0x52b6b573b273527353713210b39475a321734371b4902130
private theorem box27689_7_gram36_checked : box27689_7_gram36.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram34_right = true :=
  Tree.checkToFrom_close_eq box27689_7_gram36_run (by decide +kernel)

def box27689_7_gram34 : Tree 12 := .split 8 0xb0834031327043b9b387807343717031 1 7 (-55945995645505) box27689_7_gram35 box27689_7_gram36
private theorem box27689_7_gram34_checked : box27689_7_gram34.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram33_left = true :=
  Tree.checkToFrom_split_eq box27689_7_gram34_run box27689_7_gram34_left_eq box27689_7_gram34_right_eq box27689_7_gram35_checked box27689_7_gram36_checked

private def box27689_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram33_right.bind (run row27689Orientation.signs 2 0xb387a387))).map Grid.toRows)
private def box27689_7_gram37_run0 : Option (Grid 12) := box27689_7_gram37_run0Rows.map Grid.ofRows
private theorem box27689_7_gram37_run0_eq : (box27689_7_gram33_right.bind (run row27689Orientation.signs 2 0xb387a387)) = box27689_7_gram37_run0 := by decide +kernel

private theorem box27689_7_gram37_run : box27689_7_gram33_right.bind (run row27689Orientation.signs 2 0xb387a387) = box27689_7_gram37_run0 :=
  box27689_7_gram37_run0_eq

private def box27689_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram37_run0 0 0 1 7 (-55945995645505) false).map Grid.toRows)
private def box27689_7_gram37_left : Option (Grid 12) := box27689_7_gram37_leftRows.map Grid.ofRows
private theorem box27689_7_gram37_left_eq : splitChild? row27689Orientation.signs box27689_7_gram37_run0 0 0 1 7 (-55945995645505) false = box27689_7_gram37_left := by decide +kernel

private def box27689_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram37_run0 0 0 1 7 (-55945995645505) true).map Grid.toRows)
private def box27689_7_gram37_right : Option (Grid 12) := box27689_7_gram37_rightRows.map Grid.ofRows
private theorem box27689_7_gram37_right_eq : splitChild? row27689Orientation.signs box27689_7_gram37_run0 0 0 1 7 (-55945995645505) true = box27689_7_gram37_right := by decide +kernel

private def box27689_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram37_left.bind (run row27689Orientation.signs 3 0x914040314371))).map Grid.toRows)
private def box27689_7_gram38_run0 : Option (Grid 12) := box27689_7_gram38_run0Rows.map Grid.ofRows
private theorem box27689_7_gram38_run0_eq : (box27689_7_gram37_left.bind (run row27689Orientation.signs 3 0x914040314371)) = box27689_7_gram38_run0 := by decide +kernel

private theorem box27689_7_gram38_run : box27689_7_gram37_left.bind (run row27689Orientation.signs 3 0x914040314371) = box27689_7_gram38_run0 :=
  box27689_7_gram38_run0_eq

private def box27689_7_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram38_run0 0 0 3 7 (59512556932130) false).map Grid.toRows)
private def box27689_7_gram38_left : Option (Grid 12) := box27689_7_gram38_leftRows.map Grid.ofRows
private theorem box27689_7_gram38_left_eq : splitChild? row27689Orientation.signs box27689_7_gram38_run0 0 0 3 7 (59512556932130) false = box27689_7_gram38_left := by decide +kernel

private def box27689_7_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram38_run0 0 0 3 7 (59512556932130) true).map Grid.toRows)
private def box27689_7_gram38_right : Option (Grid 12) := box27689_7_gram38_rightRows.map Grid.ofRows
private theorem box27689_7_gram38_right_eq : splitChild? row27689Orientation.signs box27689_7_gram38_run0 0 0 3 7 (59512556932130) true = box27689_7_gram38_right := by decide +kernel

private def box27689_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram38_left.bind (run row27689Orientation.signs 19 0x753232a052b675a352a3b273a273a073b57153713270b387a387b17575a3b193914343717031))).map Grid.toRows)
private def box27689_7_gram39_run0 : Option (Grid 12) := box27689_7_gram39_run0Rows.map Grid.ofRows
private theorem box27689_7_gram39_run0_eq : (box27689_7_gram38_left.bind (run row27689Orientation.signs 19 0x753232a052b675a352a3b273a273a073b57153713270b387a387b17575a3b193914343717031)) = box27689_7_gram39_run0 := by decide +kernel

private theorem box27689_7_gram39_run : box27689_7_gram38_left.bind (run row27689Orientation.signs 19 0x753232a052b675a352a3b273a273a073b57153713270b387a387b17575a3b193914343717031) = box27689_7_gram39_run0 :=
  box27689_7_gram39_run0_eq

def box27689_7_gram39 : Tree 12 := .close 19 0x753232a052b675a352a3b273a273a073b57153713270b387a387b17575a3b193914343717031
private theorem box27689_7_gram39_checked : box27689_7_gram39.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram38_left = true :=
  Tree.checkToFrom_close_eq box27689_7_gram39_run (by decide +kernel)

private def box27689_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram38_right.bind (run row27689Orientation.signs 30 0x21b721a72175b26575a35273a25353a2b562a15252b6b26575a352a3b273a27352732173b57153713270b387a387a187b17575a3b193914343717031))).map Grid.toRows)
private def box27689_7_gram40_run0 : Option (Grid 12) := box27689_7_gram40_run0Rows.map Grid.ofRows
private theorem box27689_7_gram40_run0_eq : (box27689_7_gram38_right.bind (run row27689Orientation.signs 30 0x21b721a72175b26575a35273a25353a2b562a15252b6b26575a352a3b273a27352732173b57153713270b387a387a187b17575a3b193914343717031)) = box27689_7_gram40_run0 := by decide +kernel

private theorem box27689_7_gram40_run : box27689_7_gram38_right.bind (run row27689Orientation.signs 30 0x21b721a72175b26575a35273a25353a2b562a15252b6b26575a352a3b273a27352732173b57153713270b387a387a187b17575a3b193914343717031) = box27689_7_gram40_run0 :=
  box27689_7_gram40_run0_eq

def box27689_7_gram40 : Tree 12 := .close 30 0x21b721a72175b26575a35273a25353a2b562a15252b6b26575a352a3b273a27352732173b57153713270b387a387a187b17575a3b193914343717031
private theorem box27689_7_gram40_checked : box27689_7_gram40.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram38_right = true :=
  Tree.checkToFrom_close_eq box27689_7_gram40_run (by decide +kernel)

def box27689_7_gram38 : Tree 12 := .split 3 0x914040314371 3 7 (59512556932130) box27689_7_gram39 box27689_7_gram40
private theorem box27689_7_gram38_checked : box27689_7_gram38.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram37_left = true :=
  Tree.checkToFrom_split_eq box27689_7_gram38_run box27689_7_gram38_left_eq box27689_7_gram38_right_eq box27689_7_gram39_checked box27689_7_gram40_checked

private def box27689_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram37_right.bind (run row27689Orientation.signs 18 0x70515031b375b17575a3b17350735371705175a350735371705175a3b573507353717031))).map Grid.toRows)
private def box27689_7_gram41_run0 : Option (Grid 12) := box27689_7_gram41_run0Rows.map Grid.ofRows
private theorem box27689_7_gram41_run0_eq : (box27689_7_gram37_right.bind (run row27689Orientation.signs 18 0x70515031b375b17575a3b17350735371705175a350735371705175a3b573507353717031)) = box27689_7_gram41_run0 := by decide +kernel

private theorem box27689_7_gram41_run : box27689_7_gram37_right.bind (run row27689Orientation.signs 18 0x70515031b375b17575a3b17350735371705175a350735371705175a3b573507353717031) = box27689_7_gram41_run0 :=
  box27689_7_gram41_run0_eq

private def box27689_7_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram41_run0 0 0 3 7 (59512556932130) false).map Grid.toRows)
private def box27689_7_gram41_left : Option (Grid 12) := box27689_7_gram41_leftRows.map Grid.ofRows
private theorem box27689_7_gram41_left_eq : splitChild? row27689Orientation.signs box27689_7_gram41_run0 0 0 3 7 (59512556932130) false = box27689_7_gram41_left := by decide +kernel

private def box27689_7_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram41_run0 0 0 3 7 (59512556932130) true).map Grid.toRows)
private def box27689_7_gram41_right : Option (Grid 12) := box27689_7_gram41_rightRows.map Grid.ofRows
private theorem box27689_7_gram41_right_eq : splitChild? row27689Orientation.signs box27689_7_gram41_run0 0 0 3 7 (59512556932130) true = box27689_7_gram41_right := by decide +kernel

private def box27689_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram41_left.bind (run row27689Orientation.signs 15 0x7532537132a0a38752b675a3b573b273a2735273a073b371537170313270))).map Grid.toRows)
private def box27689_7_gram42_run0 : Option (Grid 12) := box27689_7_gram42_run0Rows.map Grid.ofRows
private theorem box27689_7_gram42_run0_eq : (box27689_7_gram41_left.bind (run row27689Orientation.signs 15 0x7532537132a0a38752b675a3b573b273a2735273a073b371537170313270)) = box27689_7_gram42_run0 := by decide +kernel

private theorem box27689_7_gram42_run : box27689_7_gram41_left.bind (run row27689Orientation.signs 15 0x7532537132a0a38752b675a3b573b273a2735273a073b371537170313270) = box27689_7_gram42_run0 :=
  box27689_7_gram42_run0_eq

def box27689_7_gram42 : Tree 12 := .close 15 0x7532537132a0a38752b675a3b573b273a2735273a073b371537170313270
private theorem box27689_7_gram42_checked : box27689_7_gram42.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram41_left = true :=
  Tree.checkToFrom_close_eq box27689_7_gram42_run (by decide +kernel)

private def box27689_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram41_right.bind (run row27689Orientation.signs 10 0xa152a18752b6b573b273a2735273817321733270))).map Grid.toRows)
private def box27689_7_gram43_run0 : Option (Grid 12) := box27689_7_gram43_run0Rows.map Grid.ofRows
private theorem box27689_7_gram43_run0_eq : (box27689_7_gram41_right.bind (run row27689Orientation.signs 10 0xa152a18752b6b573b273a2735273817321733270)) = box27689_7_gram43_run0 := by decide +kernel

private theorem box27689_7_gram43_run : box27689_7_gram41_right.bind (run row27689Orientation.signs 10 0xa152a18752b6b573b273a2735273817321733270) = box27689_7_gram43_run0 :=
  box27689_7_gram43_run0_eq

def box27689_7_gram43 : Tree 12 := .close 10 0xa152a18752b6b573b273a2735273817321733270
private theorem box27689_7_gram43_checked : box27689_7_gram43.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram41_right = true :=
  Tree.checkToFrom_close_eq box27689_7_gram43_run (by decide +kernel)

def box27689_7_gram41 : Tree 12 := .split 18 0x70515031b375b17575a3b17350735371705175a350735371705175a3b573507353717031 3 7 (59512556932130) box27689_7_gram42 box27689_7_gram43
private theorem box27689_7_gram41_checked : box27689_7_gram41.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram37_right = true :=
  Tree.checkToFrom_split_eq box27689_7_gram41_run box27689_7_gram41_left_eq box27689_7_gram41_right_eq box27689_7_gram42_checked box27689_7_gram43_checked

def box27689_7_gram37 : Tree 12 := .split 2 0xb387a387 1 7 (-55945995645505) box27689_7_gram38 box27689_7_gram41
private theorem box27689_7_gram37_checked : box27689_7_gram37.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram33_right = true :=
  Tree.checkToFrom_split_eq box27689_7_gram37_run box27689_7_gram37_left_eq box27689_7_gram37_right_eq box27689_7_gram38_checked box27689_7_gram41_checked

def box27689_7_gram33 : Tree 12 := .split 6 0x43a7a471a187a087b4717031 3 7 (48187109742757) box27689_7_gram34 box27689_7_gram37
private theorem box27689_7_gram33_checked : box27689_7_gram33.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram32_left = true :=
  Tree.checkToFrom_split_eq box27689_7_gram33_run box27689_7_gram33_left_eq box27689_7_gram33_right_eq box27689_7_gram34_checked box27689_7_gram37_checked

private def box27689_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram32_right.bind (run row27689Orientation.signs 27 0x217321303210217321303210217321303210217321303210217332102173b571537121303210b17575a3b173217353713270a1877031))).map Grid.toRows)
private def box27689_7_gram44_run0 : Option (Grid 12) := box27689_7_gram44_run0Rows.map Grid.ofRows
private theorem box27689_7_gram44_run0_eq : (box27689_7_gram32_right.bind (run row27689Orientation.signs 27 0x217321303210217321303210217321303210217321303210217332102173b571537121303210b17575a3b173217353713270a1877031)) = box27689_7_gram44_run0 := by decide +kernel

private theorem box27689_7_gram44_run : box27689_7_gram32_right.bind (run row27689Orientation.signs 27 0x217321303210217321303210217321303210217321303210217332102173b571537121303210b17575a3b173217353713270a1877031) = box27689_7_gram44_run0 :=
  box27689_7_gram44_run0_eq

private def box27689_7_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram44_run0 0 0 3 7 (48187109742757) false).map Grid.toRows)
private def box27689_7_gram44_left : Option (Grid 12) := box27689_7_gram44_leftRows.map Grid.ofRows
private theorem box27689_7_gram44_left_eq : splitChild? row27689Orientation.signs box27689_7_gram44_run0 0 0 3 7 (48187109742757) false = box27689_7_gram44_left := by decide +kernel

private def box27689_7_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram44_run0 0 0 3 7 (48187109742757) true).map Grid.toRows)
private def box27689_7_gram44_right : Option (Grid 12) := box27689_7_gram44_rightRows.map Grid.ofRows
private theorem box27689_7_gram44_right_eq : splitChild? row27689Orientation.signs box27689_7_gram44_run0 0 0 3 7 (48187109742757) true = box27689_7_gram44_right := by decide +kernel

private def box27689_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram44_left.bind (run row27689Orientation.signs 6 0x52b6b27352733210b3872173))).map Grid.toRows)
private def box27689_7_gram45_run0 : Option (Grid 12) := box27689_7_gram45_run0Rows.map Grid.ofRows
private theorem box27689_7_gram45_run0_eq : (box27689_7_gram44_left.bind (run row27689Orientation.signs 6 0x52b6b27352733210b3872173)) = box27689_7_gram45_run0 := by decide +kernel

private theorem box27689_7_gram45_run : box27689_7_gram44_left.bind (run row27689Orientation.signs 6 0x52b6b27352733210b3872173) = box27689_7_gram45_run0 :=
  box27689_7_gram45_run0_eq

def box27689_7_gram45 : Tree 12 := .close 6 0x52b6b27352733210b3872173
private theorem box27689_7_gram45_checked : box27689_7_gram45.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram44_left = true :=
  Tree.checkToFrom_close_eq box27689_7_gram45_run (by decide +kernel)

private def box27689_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram44_right.bind (run row27689Orientation.signs 26 0x73525371321052b621a5a17575a352a3b273a2737532b571b37153713210a38752b6b17575a3b2735273b1732173b37121303210))).map Grid.toRows)
private def box27689_7_gram46_run0 : Option (Grid 12) := box27689_7_gram46_run0Rows.map Grid.ofRows
private theorem box27689_7_gram46_run0_eq : (box27689_7_gram44_right.bind (run row27689Orientation.signs 26 0x73525371321052b621a5a17575a352a3b273a2737532b571b37153713210a38752b6b17575a3b2735273b1732173b37121303210)) = box27689_7_gram46_run0 := by decide +kernel

private theorem box27689_7_gram46_run : box27689_7_gram44_right.bind (run row27689Orientation.signs 26 0x73525371321052b621a5a17575a352a3b273a2737532b571b37153713210a38752b6b17575a3b2735273b1732173b37121303210) = box27689_7_gram46_run0 :=
  box27689_7_gram46_run0_eq

def box27689_7_gram46 : Tree 12 := .close 26 0x73525371321052b621a5a17575a352a3b273a2737532b571b37153713210a38752b6b17575a3b2735273b1732173b37121303210
private theorem box27689_7_gram46_checked : box27689_7_gram46.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram44_right = true :=
  Tree.checkToFrom_close_eq box27689_7_gram46_run (by decide +kernel)

def box27689_7_gram44 : Tree 12 := .split 27 0x217321303210217321303210217321303210217321303210217332102173b571537121303210b17575a3b173217353713270a1877031 3 7 (48187109742757) box27689_7_gram45 box27689_7_gram46
private theorem box27689_7_gram44_checked : box27689_7_gram44.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram32_right = true :=
  Tree.checkToFrom_split_eq box27689_7_gram44_run box27689_7_gram44_left_eq box27689_7_gram44_right_eq box27689_7_gram45_checked box27689_7_gram46_checked

def box27689_7_gram32 : Tree 12 := .split 5 0xb173b175b573b38775a3 1 7 (-44346197587930) box27689_7_gram33 box27689_7_gram44
private theorem box27689_7_gram32_checked : box27689_7_gram32.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram31_left = true :=
  Tree.checkToFrom_split_eq box27689_7_gram32_run box27689_7_gram32_left_eq box27689_7_gram32_right_eq box27689_7_gram33_checked box27689_7_gram44_checked

private def box27689_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram31_right.bind (run row27689Orientation.signs 1 0xa387))).map Grid.toRows)
private def box27689_7_gram47_run0 : Option (Grid 12) := box27689_7_gram47_run0Rows.map Grid.ofRows
private theorem box27689_7_gram47_run0_eq : (box27689_7_gram31_right.bind (run row27689Orientation.signs 1 0xa387)) = box27689_7_gram47_run0 := by decide +kernel

private theorem box27689_7_gram47_run : box27689_7_gram31_right.bind (run row27689Orientation.signs 1 0xa387) = box27689_7_gram47_run0 :=
  box27689_7_gram47_run0_eq

private def box27689_7_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram47_run0 0 0 1 7 (-44346197587930) false).map Grid.toRows)
private def box27689_7_gram47_left : Option (Grid 12) := box27689_7_gram47_leftRows.map Grid.ofRows
private theorem box27689_7_gram47_left_eq : splitChild? row27689Orientation.signs box27689_7_gram47_run0 0 0 1 7 (-44346197587930) false = box27689_7_gram47_left := by decide +kernel

private def box27689_7_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram47_run0 0 0 1 7 (-44346197587930) true).map Grid.toRows)
private def box27689_7_gram47_right : Option (Grid 12) := box27689_7_gram47_rightRows.map Grid.ofRows
private theorem box27689_7_gram47_right_eq : splitChild? row27689Orientation.signs box27689_7_gram47_run0 0 0 1 7 (-44346197587930) true = box27689_7_gram47_right := by decide +kernel

private def box27689_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram47_left.bind (run row27689Orientation.signs 8 0x75a375a1a4719541a187917354718271))).map Grid.toRows)
private def box27689_7_gram48_run0 : Option (Grid 12) := box27689_7_gram48_run0Rows.map Grid.ofRows
private theorem box27689_7_gram48_run0_eq : (box27689_7_gram47_left.bind (run row27689Orientation.signs 8 0x75a375a1a4719541a187917354718271)) = box27689_7_gram48_run0 := by decide +kernel

private theorem box27689_7_gram48_run : box27689_7_gram47_left.bind (run row27689Orientation.signs 8 0x75a375a1a4719541a187917354718271) = box27689_7_gram48_run0 :=
  box27689_7_gram48_run0_eq

private def box27689_7_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram48_run0 0 0 3 7 (93488898500248) false).map Grid.toRows)
private def box27689_7_gram48_left : Option (Grid 12) := box27689_7_gram48_leftRows.map Grid.ofRows
private theorem box27689_7_gram48_left_eq : splitChild? row27689Orientation.signs box27689_7_gram48_run0 0 0 3 7 (93488898500248) false = box27689_7_gram48_left := by decide +kernel

private def box27689_7_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram48_run0 0 0 3 7 (93488898500248) true).map Grid.toRows)
private def box27689_7_gram48_right : Option (Grid 12) := box27689_7_gram48_rightRows.map Grid.ofRows
private theorem box27689_7_gram48_right_eq : splitChild? row27689Orientation.signs box27689_7_gram48_run0 0 0 3 7 (93488898500248) true = box27689_7_gram48_right := by decide +kernel

private def box27689_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram48_left.bind (run row27689Orientation.signs 5 0x5073705175a343a7a387))).map Grid.toRows)
private def box27689_7_gram49_run0 : Option (Grid 12) := box27689_7_gram49_run0Rows.map Grid.ofRows
private theorem box27689_7_gram49_run0_eq : (box27689_7_gram48_left.bind (run row27689Orientation.signs 5 0x5073705175a343a7a387)) = box27689_7_gram49_run0 := by decide +kernel

private theorem box27689_7_gram49_run : box27689_7_gram48_left.bind (run row27689Orientation.signs 5 0x5073705175a343a7a387) = box27689_7_gram49_run0 :=
  box27689_7_gram49_run0_eq

private def box27689_7_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram49_run0 0 0 1 7 (-55945995645505) false).map Grid.toRows)
private def box27689_7_gram49_left : Option (Grid 12) := box27689_7_gram49_leftRows.map Grid.ofRows
private theorem box27689_7_gram49_left_eq : splitChild? row27689Orientation.signs box27689_7_gram49_run0 0 0 1 7 (-55945995645505) false = box27689_7_gram49_left := by decide +kernel

private def box27689_7_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram49_run0 0 0 1 7 (-55945995645505) true).map Grid.toRows)
private def box27689_7_gram49_right : Option (Grid 12) := box27689_7_gram49_rightRows.map Grid.ofRows
private theorem box27689_7_gram49_right_eq : splitChild? row27689Orientation.signs box27689_7_gram49_run0 0 0 1 7 (-55945995645505) true = box27689_7_gram49_right := by decide +kernel

private def box27689_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram49_left.bind (run row27689Orientation.signs 7 0x61a54031a1878173437182717051))).map Grid.toRows)
private def box27689_7_gram50_run0 : Option (Grid 12) := box27689_7_gram50_run0Rows.map Grid.ofRows
private theorem box27689_7_gram50_run0_eq : (box27689_7_gram49_left.bind (run row27689Orientation.signs 7 0x61a54031a1878173437182717051)) = box27689_7_gram50_run0 := by decide +kernel

private theorem box27689_7_gram50_run : box27689_7_gram49_left.bind (run row27689Orientation.signs 7 0x61a54031a1878173437182717051) = box27689_7_gram50_run0 :=
  box27689_7_gram50_run0_eq

private def box27689_7_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram50_run0 0 0 3 7 (82163451310875) false).map Grid.toRows)
private def box27689_7_gram50_left : Option (Grid 12) := box27689_7_gram50_leftRows.map Grid.ofRows
private theorem box27689_7_gram50_left_eq : splitChild? row27689Orientation.signs box27689_7_gram50_run0 0 0 3 7 (82163451310875) false = box27689_7_gram50_left := by decide +kernel

private def box27689_7_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram50_run0 0 0 3 7 (82163451310875) true).map Grid.toRows)
private def box27689_7_gram50_right : Option (Grid 12) := box27689_7_gram50_rightRows.map Grid.ofRows
private theorem box27689_7_gram50_right_eq : splitChild? row27689Orientation.signs box27689_7_gram50_run0 0 0 3 7 (82163451310875) true = box27689_7_gram50_right := by decide +kernel

private def box27689_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram50_left.bind (run row27689Orientation.signs 15 0x715252b6b573b2a875a352a3ba73a273827321733270a387b37553717031))).map Grid.toRows)
private def box27689_7_gram51_run0 : Option (Grid 12) := box27689_7_gram51_run0Rows.map Grid.ofRows
private theorem box27689_7_gram51_run0_eq : (box27689_7_gram50_left.bind (run row27689Orientation.signs 15 0x715252b6b573b2a875a352a3ba73a273827321733270a387b37553717031)) = box27689_7_gram51_run0 := by decide +kernel

private theorem box27689_7_gram51_run : box27689_7_gram50_left.bind (run row27689Orientation.signs 15 0x715252b6b573b2a875a352a3ba73a273827321733270a387b37553717031) = box27689_7_gram51_run0 :=
  box27689_7_gram51_run0_eq

def box27689_7_gram51 : Tree 12 := .close 15 0x715252b6b573b2a875a352a3ba73a273827321733270a387b37553717031
private theorem box27689_7_gram51_checked : box27689_7_gram51.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram50_left = true :=
  Tree.checkToFrom_close_eq box27689_7_gram51_run (by decide +kernel)

private def box27689_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram50_right.bind (run row27689Orientation.signs 26 0x85b995b8b57675a3b573857395439571857154715371762121809840a387617575a3987382738073914353714371973170313270))).map Grid.toRows)
private def box27689_7_gram52_run0 : Option (Grid 12) := box27689_7_gram52_run0Rows.map Grid.ofRows
private theorem box27689_7_gram52_run0_eq : (box27689_7_gram50_right.bind (run row27689Orientation.signs 26 0x85b995b8b57675a3b573857395439571857154715371762121809840a387617575a3987382738073914353714371973170313270)) = box27689_7_gram52_run0 := by decide +kernel

private theorem box27689_7_gram52_run : box27689_7_gram50_right.bind (run row27689Orientation.signs 26 0x85b995b8b57675a3b573857395439571857154715371762121809840a387617575a3987382738073914353714371973170313270) = box27689_7_gram52_run0 :=
  box27689_7_gram52_run0_eq

def box27689_7_gram52 : Tree 12 := .close 26 0x85b995b8b57675a3b573857395439571857154715371762121809840a387617575a3987382738073914353714371973170313270
private theorem box27689_7_gram52_checked : box27689_7_gram52.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram50_right = true :=
  Tree.checkToFrom_close_eq box27689_7_gram52_run (by decide +kernel)

def box27689_7_gram50 : Tree 12 := .split 7 0x61a54031a1878173437182717051 3 7 (82163451310875) box27689_7_gram51 box27689_7_gram52
private theorem box27689_7_gram50_checked : box27689_7_gram50.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram49_left = true :=
  Tree.checkToFrom_split_eq box27689_7_gram50_run box27689_7_gram50_left_eq box27689_7_gram50_right_eq box27689_7_gram51_checked box27689_7_gram52_checked

private def box27689_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram49_right.bind (run row27689Orientation.signs 11 0x61a5b37575a3b5735371a18775a38173537170517031))).map Grid.toRows)
private def box27689_7_gram53_run0 : Option (Grid 12) := box27689_7_gram53_run0Rows.map Grid.ofRows
private theorem box27689_7_gram53_run0_eq : (box27689_7_gram49_right.bind (run row27689Orientation.signs 11 0x61a5b37575a3b5735371a18775a38173537170517031)) = box27689_7_gram53_run0 := by decide +kernel

private theorem box27689_7_gram53_run : box27689_7_gram49_right.bind (run row27689Orientation.signs 11 0x61a5b37575a3b5735371a18775a38173537170517031) = box27689_7_gram53_run0 :=
  box27689_7_gram53_run0_eq

private def box27689_7_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram53_run0 0 0 3 7 (82163451310875) false).map Grid.toRows)
private def box27689_7_gram53_left : Option (Grid 12) := box27689_7_gram53_leftRows.map Grid.ofRows
private theorem box27689_7_gram53_left_eq : splitChild? row27689Orientation.signs box27689_7_gram53_run0 0 0 3 7 (82163451310875) false = box27689_7_gram53_left := by decide +kernel

private def box27689_7_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram53_run0 0 0 3 7 (82163451310875) true).map Grid.toRows)
private def box27689_7_gram53_right : Option (Grid 12) := box27689_7_gram53_rightRows.map Grid.ofRows
private theorem box27689_7_gram53_right_eq : splitChild? row27689Orientation.signs box27689_7_gram53_run0 0 0 3 7 (82163451310875) true = box27689_7_gram53_right := by decide +kernel

private def box27689_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram53_left.bind (run row27689Orientation.signs 26 0x6572765276b1762152b6b175617575a352a3b193b573b273a273217376213270a387b375617575a3217391435371437170313270))).map Grid.toRows)
private def box27689_7_gram54_run0 : Option (Grid 12) := box27689_7_gram54_run0Rows.map Grid.ofRows
private theorem box27689_7_gram54_run0_eq : (box27689_7_gram53_left.bind (run row27689Orientation.signs 26 0x6572765276b1762152b6b175617575a352a3b193b573b273a273217376213270a387b375617575a3217391435371437170313270)) = box27689_7_gram54_run0 := by decide +kernel

private theorem box27689_7_gram54_run : box27689_7_gram53_left.bind (run row27689Orientation.signs 26 0x6572765276b1762152b6b175617575a352a3b193b573b273a273217376213270a387b375617575a3217391435371437170313270) = box27689_7_gram54_run0 :=
  box27689_7_gram54_run0_eq

def box27689_7_gram54 : Tree 12 := .close 26 0x6572765276b1762152b6b175617575a352a3b193b573b273a273217376213270a387b375617575a3217391435371437170313270
private theorem box27689_7_gram54_checked : box27689_7_gram54.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram53_left = true :=
  Tree.checkToFrom_close_eq box27689_7_gram54_run (by decide +kernel)

private def box27689_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram53_right.bind (run row27689Orientation.signs 32 0x765276b1b78152b6b576b176617575a352a3b193a273b281b5715371762121803270a387b375b175617575a3b193b57382738173807391435371437170313270))).map Grid.toRows)
private def box27689_7_gram55_run0 : Option (Grid 12) := box27689_7_gram55_run0Rows.map Grid.ofRows
private theorem box27689_7_gram55_run0_eq : (box27689_7_gram53_right.bind (run row27689Orientation.signs 32 0x765276b1b78152b6b576b176617575a352a3b193a273b281b5715371762121803270a387b375b175617575a3b193b57382738173807391435371437170313270)) = box27689_7_gram55_run0 := by decide +kernel

private theorem box27689_7_gram55_run : box27689_7_gram53_right.bind (run row27689Orientation.signs 32 0x765276b1b78152b6b576b176617575a352a3b193a273b281b5715371762121803270a387b375b175617575a3b193b57382738173807391435371437170313270) = box27689_7_gram55_run0 :=
  box27689_7_gram55_run0_eq

def box27689_7_gram55 : Tree 12 := .close 32 0x765276b1b78152b6b576b176617575a352a3b193a273b281b5715371762121803270a387b375b175617575a3b193b57382738173807391435371437170313270
private theorem box27689_7_gram55_checked : box27689_7_gram55.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram53_right = true :=
  Tree.checkToFrom_close_eq box27689_7_gram55_run (by decide +kernel)

def box27689_7_gram53 : Tree 12 := .split 11 0x61a5b37575a3b5735371a18775a38173537170517031 3 7 (82163451310875) box27689_7_gram54 box27689_7_gram55
private theorem box27689_7_gram53_checked : box27689_7_gram53.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram49_right = true :=
  Tree.checkToFrom_split_eq box27689_7_gram53_run box27689_7_gram53_left_eq box27689_7_gram53_right_eq box27689_7_gram54_checked box27689_7_gram55_checked

def box27689_7_gram49 : Tree 12 := .split 5 0x5073705175a343a7a387 1 7 (-55945995645505) box27689_7_gram50 box27689_7_gram53
private theorem box27689_7_gram49_checked : box27689_7_gram49.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram48_left = true :=
  Tree.checkToFrom_split_eq box27689_7_gram49_run box27689_7_gram49_left_eq box27689_7_gram49_right_eq box27689_7_gram50_checked box27689_7_gram53_checked

private def box27689_7_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram48_right.bind (run row27689Orientation.signs 6 0x75a3537175a3a38750735371))).map Grid.toRows)
private def box27689_7_gram56_run0 : Option (Grid 12) := box27689_7_gram56_run0Rows.map Grid.ofRows
private theorem box27689_7_gram56_run0_eq : (box27689_7_gram48_right.bind (run row27689Orientation.signs 6 0x75a3537175a3a38750735371)) = box27689_7_gram56_run0 := by decide +kernel

private theorem box27689_7_gram56_run : box27689_7_gram48_right.bind (run row27689Orientation.signs 6 0x75a3537175a3a38750735371) = box27689_7_gram56_run0 :=
  box27689_7_gram56_run0_eq

private def box27689_7_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram56_run0 0 0 1 7 (-55945995645505) false).map Grid.toRows)
private def box27689_7_gram56_left : Option (Grid 12) := box27689_7_gram56_leftRows.map Grid.ofRows
private theorem box27689_7_gram56_left_eq : splitChild? row27689Orientation.signs box27689_7_gram56_run0 0 0 1 7 (-55945995645505) false = box27689_7_gram56_left := by decide +kernel

private def box27689_7_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram56_run0 0 0 1 7 (-55945995645505) true).map Grid.toRows)
private def box27689_7_gram56_right : Option (Grid 12) := box27689_7_gram56_rightRows.map Grid.ofRows
private theorem box27689_7_gram56_right_eq : splitChild? row27689Orientation.signs box27689_7_gram56_run0 0 0 1 7 (-55945995645505) true = box27689_7_gram56_right := by decide +kernel

private def box27689_7_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram56_left.bind (run row27689Orientation.signs 6 0x53a7a38773a575a353717531))).map Grid.toRows)
private def box27689_7_gram57_run0 : Option (Grid 12) := box27689_7_gram57_run0Rows.map Grid.ofRows
private theorem box27689_7_gram57_run0_eq : (box27689_7_gram56_left.bind (run row27689Orientation.signs 6 0x53a7a38773a575a353717531)) = box27689_7_gram57_run0 := by decide +kernel

private theorem box27689_7_gram57_run : box27689_7_gram56_left.bind (run row27689Orientation.signs 6 0x53a7a38773a575a353717531) = box27689_7_gram57_run0 :=
  box27689_7_gram57_run0_eq

def box27689_7_gram57 : Tree 12 := .close 6 0x53a7a38773a575a353717531
private theorem box27689_7_gram57_checked : box27689_7_gram57.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram56_left = true :=
  Tree.checkToFrom_close_eq box27689_7_gram57_run (by decide +kernel)

private def box27689_7_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram56_right.bind (run row27689Orientation.signs 32 0xb084807370b2b072b781b2614031b490b176617575a3b193b083b072b781b3715371b261435170517621b1766175b19376212180b375617575a38273807391435471327061a570515031a1878173537143717031))).map Grid.toRows)
private def box27689_7_gram58_run0 : Option (Grid 12) := box27689_7_gram58_run0Rows.map Grid.ofRows
private theorem box27689_7_gram58_run0_eq : (box27689_7_gram56_right.bind (run row27689Orientation.signs 32 0xb084807370b2b072b781b2614031b490b176617575a3b193b083b072b781b3715371b261435170517621b1766175b19376212180b375617575a38273807391435471327061a570515031a1878173537143717031)) = box27689_7_gram58_run0 := by decide +kernel

private def box27689_7_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram58_run0.bind (run row27689Orientation.signs 10 0xb084807370b2b072b781b2614031b490b1766175))).map Grid.toRows)
private def box27689_7_gram58_run32 : Option (Grid 12) := box27689_7_gram58_run32Rows.map Grid.ofRows
private theorem box27689_7_gram58_run32_eq : (box27689_7_gram58_run0.bind (run row27689Orientation.signs 10 0xb084807370b2b072b781b2614031b490b1766175)) = box27689_7_gram58_run32 := by decide +kernel

private theorem box27689_7_gram58_run : box27689_7_gram56_right.bind (run row27689Orientation.signs 42 0xb084807370b2b072b781b2614031b490b176617575a3b193b083b072b781b3715371b261435170517621b1766175b19376212180b375617575a38273807391435471327061a570515031a1878173537143717031) = box27689_7_gram58_run32 :=
  run_from_eq row27689Orientation.signs 32 10 0xb084807370b2b072b781b2614031b490b176617575a3b193b083b072b781b3715371b261435170517621b1766175b19376212180b375617575a38273807391435471327061a570515031a1878173537143717031 box27689_7_gram58_run0_eq (box27689_7_gram58_run32_eq)

def box27689_7_gram58 : Tree 12 := .close 42 0xb084807370b2b072b781b2614031b490b176617575a3b193b083b072b781b3715371b261435170517621b1766175b19376212180b375617575a38273807391435471327061a570515031a1878173537143717031
private theorem box27689_7_gram58_checked : box27689_7_gram58.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram56_right = true :=
  Tree.checkToFrom_close_eq box27689_7_gram58_run (by decide +kernel)

def box27689_7_gram56 : Tree 12 := .split 6 0x75a3537175a3a38750735371 1 7 (-55945995645505) box27689_7_gram57 box27689_7_gram58
private theorem box27689_7_gram56_checked : box27689_7_gram56.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram48_right = true :=
  Tree.checkToFrom_split_eq box27689_7_gram56_run box27689_7_gram56_left_eq box27689_7_gram56_right_eq box27689_7_gram57_checked box27689_7_gram58_checked

def box27689_7_gram48 : Tree 12 := .split 8 0x75a375a1a4719541a187917354718271 3 7 (93488898500248) box27689_7_gram49 box27689_7_gram56
private theorem box27689_7_gram48_checked : box27689_7_gram48.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram47_left = true :=
  Tree.checkToFrom_split_eq box27689_7_gram48_run box27689_7_gram48_left_eq box27689_7_gram48_right_eq box27689_7_gram49_checked box27689_7_gram56_checked

private def box27689_7_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram47_right.bind (run row27689Orientation.signs 8 0xb1939174b375b17597b4b17475a37541))).map Grid.toRows)
private def box27689_7_gram59_run0 : Option (Grid 12) := box27689_7_gram59_run0Rows.map Grid.ofRows
private theorem box27689_7_gram59_run0_eq : (box27689_7_gram47_right.bind (run row27689Orientation.signs 8 0xb1939174b375b17597b4b17475a37541)) = box27689_7_gram59_run0 := by decide +kernel

private theorem box27689_7_gram59_run : box27689_7_gram47_right.bind (run row27689Orientation.signs 8 0xb1939174b375b17597b4b17475a37541) = box27689_7_gram59_run0 :=
  box27689_7_gram59_run0_eq

private def box27689_7_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram59_run0 0 0 3 7 (93488898500248) false).map Grid.toRows)
private def box27689_7_gram59_left : Option (Grid 12) := box27689_7_gram59_leftRows.map Grid.ofRows
private theorem box27689_7_gram59_left_eq : splitChild? row27689Orientation.signs box27689_7_gram59_run0 0 0 3 7 (93488898500248) false = box27689_7_gram59_left := by decide +kernel

private def box27689_7_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram59_run0 0 0 3 7 (93488898500248) true).map Grid.toRows)
private def box27689_7_gram59_right : Option (Grid 12) := box27689_7_gram59_rightRows.map Grid.ofRows
private theorem box27689_7_gram59_right_eq : splitChild? row27689Orientation.signs box27689_7_gram59_run0 0 0 3 7 (93488898500248) true = box27689_7_gram59_right := by decide +kernel

private def box27689_7_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram59_left.bind (run row27689Orientation.signs 4 0x75a3a387b173b371))).map Grid.toRows)
private def box27689_7_gram60_run0 : Option (Grid 12) := box27689_7_gram60_run0Rows.map Grid.ofRows
private theorem box27689_7_gram60_run0_eq : (box27689_7_gram59_left.bind (run row27689Orientation.signs 4 0x75a3a387b173b371)) = box27689_7_gram60_run0 := by decide +kernel

private theorem box27689_7_gram60_run : box27689_7_gram59_left.bind (run row27689Orientation.signs 4 0x75a3a387b173b371) = box27689_7_gram60_run0 :=
  box27689_7_gram60_run0_eq

private def box27689_7_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram60_run0 0 0 1 7 (-32746399530355) false).map Grid.toRows)
private def box27689_7_gram60_left : Option (Grid 12) := box27689_7_gram60_leftRows.map Grid.ofRows
private theorem box27689_7_gram60_left_eq : splitChild? row27689Orientation.signs box27689_7_gram60_run0 0 0 1 7 (-32746399530355) false = box27689_7_gram60_left := by decide +kernel

private def box27689_7_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram60_run0 0 0 1 7 (-32746399530355) true).map Grid.toRows)
private def box27689_7_gram60_right : Option (Grid 12) := box27689_7_gram60_rightRows.map Grid.ofRows
private theorem box27689_7_gram60_right_eq : splitChild? row27689Orientation.signs box27689_7_gram60_run0 0 0 1 7 (-32746399530355) true = box27689_7_gram60_right := by decide +kernel

private def box27689_7_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram60_left.bind (run row27689Orientation.signs 21 0x32a0b17575a3a273a051503132a0a273a073b5715371a05150313270a187a17575a38173507353717031))).map Grid.toRows)
private def box27689_7_gram61_run0 : Option (Grid 12) := box27689_7_gram61_run0Rows.map Grid.ofRows
private theorem box27689_7_gram61_run0_eq : (box27689_7_gram60_left.bind (run row27689Orientation.signs 21 0x32a0b17575a3a273a051503132a0a273a073b5715371a05150313270a187a17575a38173507353717031)) = box27689_7_gram61_run0 := by decide +kernel

private theorem box27689_7_gram61_run : box27689_7_gram60_left.bind (run row27689Orientation.signs 21 0x32a0b17575a3a273a051503132a0a273a073b5715371a05150313270a187a17575a38173507353717031) = box27689_7_gram61_run0 :=
  box27689_7_gram61_run0_eq

private def box27689_7_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram61_run0 0 0 3 7 (82163451310875) false).map Grid.toRows)
private def box27689_7_gram61_left : Option (Grid 12) := box27689_7_gram61_leftRows.map Grid.ofRows
private theorem box27689_7_gram61_left_eq : splitChild? row27689Orientation.signs box27689_7_gram61_run0 0 0 3 7 (82163451310875) false = box27689_7_gram61_left := by decide +kernel

private def box27689_7_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram61_run0 0 0 3 7 (82163451310875) true).map Grid.toRows)
private def box27689_7_gram61_right : Option (Grid 12) := box27689_7_gram61_rightRows.map Grid.ofRows
private theorem box27689_7_gram61_right_eq : splitChild? row27689Orientation.signs box27689_7_gram61_run0 0 0 3 7 (82163451310875) true = box27689_7_gram61_right := by decide +kernel

private def box27689_7_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram61_left.bind (run row27689Orientation.signs 11 0xa152a18752b652a3b573b273a27381732173b3715371))).map Grid.toRows)
private def box27689_7_gram62_run0 : Option (Grid 12) := box27689_7_gram62_run0Rows.map Grid.ofRows
private theorem box27689_7_gram62_run0_eq : (box27689_7_gram61_left.bind (run row27689Orientation.signs 11 0xa152a18752b652a3b573b273a27381732173b3715371)) = box27689_7_gram62_run0 := by decide +kernel

private theorem box27689_7_gram62_run : box27689_7_gram61_left.bind (run row27689Orientation.signs 11 0xa152a18752b652a3b573b273a27381732173b3715371) = box27689_7_gram62_run0 :=
  box27689_7_gram62_run0_eq

def box27689_7_gram62 : Tree 12 := .close 11 0xa152a18752b652a3b573b273a27381732173b3715371
private theorem box27689_7_gram62_checked : box27689_7_gram62.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram61_left = true :=
  Tree.checkToFrom_close_eq box27689_7_gram62_run (by decide +kernel)

private def box27689_7_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram61_right.bind (run row27689Orientation.signs 7 0x52b652a3a273b2a8a387ba738273))).map Grid.toRows)
private def box27689_7_gram63_run0 : Option (Grid 12) := box27689_7_gram63_run0Rows.map Grid.ofRows
private theorem box27689_7_gram63_run0_eq : (box27689_7_gram61_right.bind (run row27689Orientation.signs 7 0x52b652a3a273b2a8a387ba738273)) = box27689_7_gram63_run0 := by decide +kernel

private theorem box27689_7_gram63_run : box27689_7_gram61_right.bind (run row27689Orientation.signs 7 0x52b652a3a273b2a8a387ba738273) = box27689_7_gram63_run0 :=
  box27689_7_gram63_run0_eq

def box27689_7_gram63 : Tree 12 := .close 7 0x52b652a3a273b2a8a387ba738273
private theorem box27689_7_gram63_checked : box27689_7_gram63.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram61_right = true :=
  Tree.checkToFrom_close_eq box27689_7_gram63_run (by decide +kernel)

def box27689_7_gram61 : Tree 12 := .split 21 0x32a0b17575a3a273a051503132a0a273a073b5715371a05150313270a187a17575a38173507353717031 3 7 (82163451310875) box27689_7_gram62 box27689_7_gram63
private theorem box27689_7_gram61_checked : box27689_7_gram61.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram60_left = true :=
  Tree.checkToFrom_split_eq box27689_7_gram61_run box27689_7_gram61_left_eq box27689_7_gram61_right_eq box27689_7_gram62_checked box27689_7_gram63_checked

private def box27689_7_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram60_right.bind (run row27689Orientation.signs 3 0x817373818174))).map Grid.toRows)
private def box27689_7_gram64_run0 : Option (Grid 12) := box27689_7_gram64_run0Rows.map Grid.ofRows
private theorem box27689_7_gram64_run0_eq : (box27689_7_gram60_right.bind (run row27689Orientation.signs 3 0x817373818174)) = box27689_7_gram64_run0 := by decide +kernel

private theorem box27689_7_gram64_run : box27689_7_gram60_right.bind (run row27689Orientation.signs 3 0x817373818174) = box27689_7_gram64_run0 :=
  box27689_7_gram64_run0_eq

def box27689_7_gram64 : Tree 12 := .close 3 0x817373818174
private theorem box27689_7_gram64_checked : box27689_7_gram64.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram60_right = true :=
  Tree.checkToFrom_close_eq box27689_7_gram64_run (by decide +kernel)

def box27689_7_gram60 : Tree 12 := .split 4 0x75a3a387b173b371 1 7 (-32746399530355) box27689_7_gram61 box27689_7_gram64
private theorem box27689_7_gram60_checked : box27689_7_gram60.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram59_left = true :=
  Tree.checkToFrom_split_eq box27689_7_gram60_run box27689_7_gram60_left_eq box27689_7_gram60_right_eq box27689_7_gram61_checked box27689_7_gram64_checked

private def box27689_7_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram59_right.bind (run row27689Orientation.signs 7 0x43a7a471a387a187827381738073))).map Grid.toRows)
private def box27689_7_gram65_run0 : Option (Grid 12) := box27689_7_gram65_run0Rows.map Grid.ofRows
private theorem box27689_7_gram65_run0_eq : (box27689_7_gram59_right.bind (run row27689Orientation.signs 7 0x43a7a471a387a187827381738073)) = box27689_7_gram65_run0 := by decide +kernel

private theorem box27689_7_gram65_run : box27689_7_gram59_right.bind (run row27689Orientation.signs 7 0x43a7a471a387a187827381738073) = box27689_7_gram65_run0 :=
  box27689_7_gram65_run0_eq

private def box27689_7_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram65_run0 0 0 1 7 (-32746399530355) false).map Grid.toRows)
private def box27689_7_gram65_left : Option (Grid 12) := box27689_7_gram65_leftRows.map Grid.ofRows
private theorem box27689_7_gram65_left_eq : splitChild? row27689Orientation.signs box27689_7_gram65_run0 0 0 1 7 (-32746399530355) false = box27689_7_gram65_left := by decide +kernel

private def box27689_7_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram65_run0 0 0 1 7 (-32746399530355) true).map Grid.toRows)
private def box27689_7_gram65_right : Option (Grid 12) := box27689_7_gram65_rightRows.map Grid.ofRows
private theorem box27689_7_gram65_right_eq : splitChild? row27689Orientation.signs box27689_7_gram65_run0 0 0 1 7 (-32746399530355) true = box27689_7_gram65_right := by decide +kernel

private def box27689_7_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram65_left.bind (run row27689Orientation.signs 32 0xb094b072b781b481b261b490b1766175b493b193b072b781b37176212180b276b176617575a3b193b0835371827176212180b375617575a3b5735371827161a540312180a18775a38173807391438043437182717031))).map Grid.toRows)
private def box27689_7_gram66_run0 : Option (Grid 12) := box27689_7_gram66_run0Rows.map Grid.ofRows
private theorem box27689_7_gram66_run0_eq : (box27689_7_gram65_left.bind (run row27689Orientation.signs 32 0xb094b072b781b481b261b490b1766175b493b193b072b781b37176212180b276b176617575a3b193b0835371827176212180b375617575a3b5735371827161a540312180a18775a38173807391438043437182717031)) = box27689_7_gram66_run0 := by decide +kernel

private def box27689_7_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram66_run0.bind (run row27689Orientation.signs 11 0xb094b072b781b481b261b490b1766175b493b193b072))).map Grid.toRows)
private def box27689_7_gram66_run32 : Option (Grid 12) := box27689_7_gram66_run32Rows.map Grid.ofRows
private theorem box27689_7_gram66_run32_eq : (box27689_7_gram66_run0.bind (run row27689Orientation.signs 11 0xb094b072b781b481b261b490b1766175b493b193b072)) = box27689_7_gram66_run32 := by decide +kernel

private theorem box27689_7_gram66_run : box27689_7_gram65_left.bind (run row27689Orientation.signs 43 0xb094b072b781b481b261b490b1766175b493b193b072b781b37176212180b276b176617575a3b193b0835371827176212180b375617575a3b5735371827161a540312180a18775a38173807391438043437182717031) = box27689_7_gram66_run32 :=
  run_from_eq row27689Orientation.signs 32 11 0xb094b072b781b481b261b490b1766175b493b193b072b781b37176212180b276b176617575a3b193b0835371827176212180b375617575a3b5735371827161a540312180a18775a38173807391438043437182717031 box27689_7_gram66_run0_eq (box27689_7_gram66_run32_eq)

def box27689_7_gram66 : Tree 12 := .close 43 0xb094b072b781b481b261b490b1766175b493b193b072b781b37176212180b276b176617575a3b193b0835371827176212180b375617575a3b5735371827161a540312180a18775a38173807391438043437182717031
private theorem box27689_7_gram66_checked : box27689_7_gram66.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram65_left = true :=
  Tree.checkToFrom_close_eq box27689_7_gram66_run (by decide +kernel)

private def box27689_7_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram65_right.bind (run row27689Orientation.signs 4 0x8031817480737031))).map Grid.toRows)
private def box27689_7_gram67_run0 : Option (Grid 12) := box27689_7_gram67_run0Rows.map Grid.ofRows
private theorem box27689_7_gram67_run0_eq : (box27689_7_gram65_right.bind (run row27689Orientation.signs 4 0x8031817480737031)) = box27689_7_gram67_run0 := by decide +kernel

private theorem box27689_7_gram67_run : box27689_7_gram65_right.bind (run row27689Orientation.signs 4 0x8031817480737031) = box27689_7_gram67_run0 :=
  box27689_7_gram67_run0_eq

def box27689_7_gram67 : Tree 12 := .close 4 0x8031817480737031
private theorem box27689_7_gram67_checked : box27689_7_gram67.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram65_right = true :=
  Tree.checkToFrom_close_eq box27689_7_gram67_run (by decide +kernel)

def box27689_7_gram65 : Tree 12 := .split 7 0x43a7a471a387a187827381738073 1 7 (-32746399530355) box27689_7_gram66 box27689_7_gram67
private theorem box27689_7_gram65_checked : box27689_7_gram65.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram59_right = true :=
  Tree.checkToFrom_split_eq box27689_7_gram65_run box27689_7_gram65_left_eq box27689_7_gram65_right_eq box27689_7_gram66_checked box27689_7_gram67_checked

def box27689_7_gram59 : Tree 12 := .split 8 0xb1939174b375b17597b4b17475a37541 3 7 (93488898500248) box27689_7_gram60 box27689_7_gram65
private theorem box27689_7_gram59_checked : box27689_7_gram59.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram47_right = true :=
  Tree.checkToFrom_split_eq box27689_7_gram59_run box27689_7_gram59_left_eq box27689_7_gram59_right_eq box27689_7_gram60_checked box27689_7_gram65_checked

def box27689_7_gram47 : Tree 12 := .split 1 0xa387 1 7 (-44346197587930) box27689_7_gram48 box27689_7_gram59
private theorem box27689_7_gram47_checked : box27689_7_gram47.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram31_right = true :=
  Tree.checkToFrom_split_eq box27689_7_gram47_run box27689_7_gram47_left_eq box27689_7_gram47_right_eq box27689_7_gram48_checked box27689_7_gram59_checked

def box27689_7_gram31 : Tree 12 := .split 0 0x0 3 7 (70838004121503) box27689_7_gram32 box27689_7_gram47
theorem box27689_7_gram31_checked : box27689_7_gram31.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box27689_7_gram31_run box27689_7_gram31_left_eq box27689_7_gram31_right_eq box27689_7_gram32_checked box27689_7_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
