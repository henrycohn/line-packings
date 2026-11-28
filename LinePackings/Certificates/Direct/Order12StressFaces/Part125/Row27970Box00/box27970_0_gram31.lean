module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box00.Bounds

/-! # Gram checks for row 27970 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27970_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram1_right.bind (run row27970Orientation.signs 1 0xb093))).map Grid.toRows)
private def box27970_0_gram31_run0 : Option (Grid 12) := box27970_0_gram31_run0Rows.map Grid.ofRows
private theorem box27970_0_gram31_run0_eq : (box27970_0_gram1_right.bind (run row27970Orientation.signs 1 0xb093)) = box27970_0_gram31_run0 := by decide +kernel

private theorem box27970_0_gram31_run : box27970_0_gram1_right.bind (run row27970Orientation.signs 1 0xb093) = box27970_0_gram31_run0 :=
  box27970_0_gram31_run0_eq

private def box27970_0_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram31_run0 0 0 1 11 (61246738316794) false).map Grid.toRows)
private def box27970_0_gram31_left : Option (Grid 12) := box27970_0_gram31_leftRows.map Grid.ofRows
private theorem box27970_0_gram31_left_eq : splitChild? row27970Orientation.signs box27970_0_gram31_run0 0 0 1 11 (61246738316794) false = box27970_0_gram31_left := by decide +kernel

private def box27970_0_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram31_run0 0 0 1 11 (61246738316794) true).map Grid.toRows)
private def box27970_0_gram31_right : Option (Grid 12) := box27970_0_gram31_rightRows.map Grid.ofRows
private theorem box27970_0_gram31_right_eq : splitChild? row27970Orientation.signs box27970_0_gram31_run0 0 0 1 11 (61246738316794) true = box27970_0_gram31_right := by decide +kernel

private def box27970_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram31_left.bind (run row27970Orientation.signs 4 0x437173b1b781b451))).map Grid.toRows)
private def box27970_0_gram32_run0 : Option (Grid 12) := box27970_0_gram32_run0Rows.map Grid.ofRows
private theorem box27970_0_gram32_run0_eq : (box27970_0_gram31_left.bind (run row27970Orientation.signs 4 0x437173b1b781b451)) = box27970_0_gram32_run0 := by decide +kernel

private theorem box27970_0_gram32_run : box27970_0_gram31_left.bind (run row27970Orientation.signs 4 0x437173b1b781b451) = box27970_0_gram32_run0 :=
  box27970_0_gram32_run0_eq

private def box27970_0_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram32_run0 0 0 3 11 (-61246738316794) false).map Grid.toRows)
private def box27970_0_gram32_left : Option (Grid 12) := box27970_0_gram32_leftRows.map Grid.ofRows
private theorem box27970_0_gram32_left_eq : splitChild? row27970Orientation.signs box27970_0_gram32_run0 0 0 3 11 (-61246738316794) false = box27970_0_gram32_left := by decide +kernel

private def box27970_0_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram32_run0 0 0 3 11 (-61246738316794) true).map Grid.toRows)
private def box27970_0_gram32_right : Option (Grid 12) := box27970_0_gram32_rightRows.map Grid.ofRows
private theorem box27970_0_gram32_right_eq : splitChild? row27970Orientation.signs box27970_0_gram32_run0 0 0 3 11 (-61246738316794) true = box27970_0_gram32_right := by decide +kernel

private def box27970_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram32_left.bind (run row27970Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27970_0_gram33_run0 : Option (Grid 12) := box27970_0_gram33_run0Rows.map Grid.ofRows
private theorem box27970_0_gram33_run0_eq : (box27970_0_gram32_left.bind (run row27970Orientation.signs 1 0x98b3)) = box27970_0_gram33_run0 := by decide +kernel

private theorem box27970_0_gram33_run : box27970_0_gram32_left.bind (run row27970Orientation.signs 1 0x98b3) = box27970_0_gram33_run0 :=
  box27970_0_gram33_run0_eq

private def box27970_0_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram33_run0 0 0 1 11 (37428308195352) false).map Grid.toRows)
private def box27970_0_gram33_left : Option (Grid 12) := box27970_0_gram33_leftRows.map Grid.ofRows
private theorem box27970_0_gram33_left_eq : splitChild? row27970Orientation.signs box27970_0_gram33_run0 0 0 1 11 (37428308195352) false = box27970_0_gram33_left := by decide +kernel

private def box27970_0_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram33_run0 0 0 1 11 (37428308195352) true).map Grid.toRows)
private def box27970_0_gram33_right : Option (Grid 12) := box27970_0_gram33_rightRows.map Grid.ofRows
private theorem box27970_0_gram33_right_eq : splitChild? row27970Orientation.signs box27970_0_gram33_run0 0 0 1 11 (37428308195352) true = box27970_0_gram33_right := by decide +kernel

private def box27970_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram33_left.bind (run row27970Orientation.signs 32 0x6072768161b070b46072b781768161b071b46072768161b06072768161b070b46072b781768161b071b4b453a043607243b1b781768171b470b4b45343b161b0b21043b773b180b150b1b781b451b031))).map Grid.toRows)
private def box27970_0_gram34_run0 : Option (Grid 12) := box27970_0_gram34_run0Rows.map Grid.ofRows
private theorem box27970_0_gram34_run0_eq : (box27970_0_gram33_left.bind (run row27970Orientation.signs 32 0x6072768161b070b46072b781768161b071b46072768161b06072768161b070b46072b781768161b071b4b453a043607243b1b781768171b470b4b45343b161b0b21043b773b180b150b1b781b451b031)) = box27970_0_gram34_run0 := by decide +kernel

private def box27970_0_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram34_run0.bind (run row27970Orientation.signs 8 0x6072768161b070b46072b781768161b0))).map Grid.toRows)
private def box27970_0_gram34_run32 : Option (Grid 12) := box27970_0_gram34_run32Rows.map Grid.ofRows
private theorem box27970_0_gram34_run32_eq : (box27970_0_gram34_run0.bind (run row27970Orientation.signs 8 0x6072768161b070b46072b781768161b0)) = box27970_0_gram34_run32 := by decide +kernel

private theorem box27970_0_gram34_run : box27970_0_gram33_left.bind (run row27970Orientation.signs 40 0x6072768161b070b46072b781768161b071b46072768161b06072768161b070b46072b781768161b071b4b453a043607243b1b781768171b470b4b45343b161b0b21043b773b180b150b1b781b451b031) = box27970_0_gram34_run32 :=
  run_from_eq row27970Orientation.signs 32 8 0x6072768161b070b46072b781768161b071b46072768161b06072768161b070b46072b781768161b071b4b453a043607243b1b781768171b470b4b45343b161b0b21043b773b180b150b1b781b451b031 box27970_0_gram34_run0_eq (box27970_0_gram34_run32_eq)

private def box27970_0_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram34_run32 0 0 3 11 (-85065168438236) false).map Grid.toRows)
private def box27970_0_gram34_left : Option (Grid 12) := box27970_0_gram34_leftRows.map Grid.ofRows
private theorem box27970_0_gram34_left_eq : splitChild? row27970Orientation.signs box27970_0_gram34_run32 0 0 3 11 (-85065168438236) false = box27970_0_gram34_left := by decide +kernel

private def box27970_0_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram34_run32 0 0 3 11 (-85065168438236) true).map Grid.toRows)
private def box27970_0_gram34_right : Option (Grid 12) := box27970_0_gram34_rightRows.map Grid.ofRows
private theorem box27970_0_gram34_right_eq : splitChild? row27970Orientation.signs box27970_0_gram34_run32 0 0 3 11 (-85065168438236) true = box27970_0_gram34_right := by decide +kernel

private def box27970_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram34_left.bind (run row27970Orientation.signs 15 0x654165a064a0643061306120631063b960a9a0b6ba53607270b1b0319680))).map Grid.toRows)
private def box27970_0_gram35_run0 : Option (Grid 12) := box27970_0_gram35_run0Rows.map Grid.ofRows
private theorem box27970_0_gram35_run0_eq : (box27970_0_gram34_left.bind (run row27970Orientation.signs 15 0x654165a064a0643061306120631063b960a9a0b6ba53607270b1b0319680)) = box27970_0_gram35_run0 := by decide +kernel

private theorem box27970_0_gram35_run : box27970_0_gram34_left.bind (run row27970Orientation.signs 15 0x654165a064a0643061306120631063b960a9a0b6ba53607270b1b0319680) = box27970_0_gram35_run0 :=
  box27970_0_gram35_run0_eq

def box27970_0_gram35 : Tree 12 := .close 15 0x654165a064a0643061306120631063b960a9a0b6ba53607270b1b0319680
private theorem box27970_0_gram35_checked : box27970_0_gram35.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram34_left = true :=
  Tree.checkToFrom_close_eq box27970_0_gram35_run (by decide +kernel)

private def box27970_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram34_right.bind (run row27970Orientation.signs 22 0x827121b082a0a860b260a8b960a9a2b6a0b671b498b3ba53b453a543607253b143b180b17681b03161b09680))).map Grid.toRows)
private def box27970_0_gram36_run0 : Option (Grid 12) := box27970_0_gram36_run0Rows.map Grid.ofRows
private theorem box27970_0_gram36_run0_eq : (box27970_0_gram34_right.bind (run row27970Orientation.signs 22 0x827121b082a0a860b260a8b960a9a2b6a0b671b498b3ba53b453a543607253b143b180b17681b03161b09680)) = box27970_0_gram36_run0 := by decide +kernel

private theorem box27970_0_gram36_run : box27970_0_gram34_right.bind (run row27970Orientation.signs 22 0x827121b082a0a860b260a8b960a9a2b6a0b671b498b3ba53b453a543607253b143b180b17681b03161b09680) = box27970_0_gram36_run0 :=
  box27970_0_gram36_run0_eq

def box27970_0_gram36 : Tree 12 := .close 22 0x827121b082a0a860b260a8b960a9a2b6a0b671b498b3ba53b453a543607253b143b180b17681b03161b09680
private theorem box27970_0_gram36_checked : box27970_0_gram36.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram34_right = true :=
  Tree.checkToFrom_close_eq box27970_0_gram36_run (by decide +kernel)

def box27970_0_gram34 : Tree 12 := .split 40 0x6072768161b070b46072b781768161b071b46072768161b06072768161b070b46072b781768161b071b4b453a043607243b1b781768171b470b4b45343b161b0b21043b773b180b150b1b781b451b031 3 11 (-85065168438236) box27970_0_gram35 box27970_0_gram36
private theorem box27970_0_gram34_checked : box27970_0_gram34.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram33_left = true :=
  Tree.checkToFrom_split_eq box27970_0_gram34_run box27970_0_gram34_left_eq box27970_0_gram34_right_eq box27970_0_gram35_checked box27970_0_gram36_checked

private def box27970_0_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram33_right.bind (run row27970Orientation.signs 13 0x71b4b78171b4b78171b4b78171b4b78171b4b78175b471b4b451))).map Grid.toRows)
private def box27970_0_gram37_run0 : Option (Grid 12) := box27970_0_gram37_run0Rows.map Grid.ofRows
private theorem box27970_0_gram37_run0_eq : (box27970_0_gram33_right.bind (run row27970Orientation.signs 13 0x71b4b78171b4b78171b4b78171b4b78171b4b78175b471b4b451)) = box27970_0_gram37_run0 := by decide +kernel

private theorem box27970_0_gram37_run : box27970_0_gram33_right.bind (run row27970Orientation.signs 13 0x71b4b78171b4b78171b4b78171b4b78171b4b78175b471b4b451) = box27970_0_gram37_run0 :=
  box27970_0_gram37_run0_eq

private def box27970_0_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram37_run0 0 0 3 11 (-85065168438236) false).map Grid.toRows)
private def box27970_0_gram37_left : Option (Grid 12) := box27970_0_gram37_leftRows.map Grid.ofRows
private theorem box27970_0_gram37_left_eq : splitChild? row27970Orientation.signs box27970_0_gram37_run0 0 0 3 11 (-85065168438236) false = box27970_0_gram37_left := by decide +kernel

private def box27970_0_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram37_run0 0 0 3 11 (-85065168438236) true).map Grid.toRows)
private def box27970_0_gram37_right : Option (Grid 12) := box27970_0_gram37_rightRows.map Grid.ofRows
private theorem box27970_0_gram37_right_eq : splitChild? row27970Orientation.signs box27970_0_gram37_run0 0 0 3 11 (-85065168438236) true = box27970_0_gram37_right := by decide +kernel

private def box27970_0_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram37_left.bind (run row27970Orientation.signs 18 0x40a9a0b6ba43607270b1b781768161b0a3b9a09571b494b381b3ba4343b140b1b781b031))).map Grid.toRows)
private def box27970_0_gram38_run0 : Option (Grid 12) := box27970_0_gram38_run0Rows.map Grid.ofRows
private theorem box27970_0_gram38_run0_eq : (box27970_0_gram37_left.bind (run row27970Orientation.signs 18 0x40a9a0b6ba43607270b1b781768161b0a3b9a09571b494b381b3ba4343b140b1b781b031)) = box27970_0_gram38_run0 := by decide +kernel

private theorem box27970_0_gram38_run : box27970_0_gram37_left.bind (run row27970Orientation.signs 18 0x40a9a0b6ba43607270b1b781768161b0a3b9a09571b494b381b3ba4343b140b1b781b031) = box27970_0_gram38_run0 :=
  box27970_0_gram38_run0_eq

def box27970_0_gram38 : Tree 12 := .close 18 0x40a9a0b6ba43607270b1b781768161b0a3b9a09571b494b381b3ba4343b140b1b781b031
private theorem box27970_0_gram38_checked : box27970_0_gram38.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram37_left = true :=
  Tree.checkToFrom_close_eq box27970_0_gram38_run (by decide +kernel)

private def box27970_0_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram37_right.bind (run row27970Orientation.signs 22 0x321032a821b7a2b6b2a6a253ba43a5438271527121b0b2105210a8b9a3b9b2a698b3ba4375b143b150b1b031))).map Grid.toRows)
private def box27970_0_gram39_run0 : Option (Grid 12) := box27970_0_gram39_run0Rows.map Grid.ofRows
private theorem box27970_0_gram39_run0_eq : (box27970_0_gram37_right.bind (run row27970Orientation.signs 22 0x321032a821b7a2b6b2a6a253ba43a5438271527121b0b2105210a8b9a3b9b2a698b3ba4375b143b150b1b031)) = box27970_0_gram39_run0 := by decide +kernel

private theorem box27970_0_gram39_run : box27970_0_gram37_right.bind (run row27970Orientation.signs 22 0x321032a821b7a2b6b2a6a253ba43a5438271527121b0b2105210a8b9a3b9b2a698b3ba4375b143b150b1b031) = box27970_0_gram39_run0 :=
  box27970_0_gram39_run0_eq

def box27970_0_gram39 : Tree 12 := .close 22 0x321032a821b7a2b6b2a6a253ba43a5438271527121b0b2105210a8b9a3b9b2a698b3ba4375b143b150b1b031
private theorem box27970_0_gram39_checked : box27970_0_gram39.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram37_right = true :=
  Tree.checkToFrom_close_eq box27970_0_gram39_run (by decide +kernel)

def box27970_0_gram37 : Tree 12 := .split 13 0x71b4b78171b4b78171b4b78171b4b78171b4b78175b471b4b451 3 11 (-85065168438236) box27970_0_gram38 box27970_0_gram39
private theorem box27970_0_gram37_checked : box27970_0_gram37.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram33_right = true :=
  Tree.checkToFrom_split_eq box27970_0_gram37_run box27970_0_gram37_left_eq box27970_0_gram37_right_eq box27970_0_gram38_checked box27970_0_gram39_checked

def box27970_0_gram33 : Tree 12 := .split 1 0x98b3 1 11 (37428308195352) box27970_0_gram34 box27970_0_gram37
private theorem box27970_0_gram33_checked : box27970_0_gram33.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram32_left = true :=
  Tree.checkToFrom_split_eq box27970_0_gram33_run box27970_0_gram33_left_eq box27970_0_gram33_right_eq box27970_0_gram34_checked box27970_0_gram37_checked

private def box27970_0_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram32_right.bind (run row27970Orientation.signs 16 0xb12021a8a2b6b2a682b3ba43b04343b1b210a8b9b39898b3ba53b45343b1b031))).map Grid.toRows)
private def box27970_0_gram40_run0 : Option (Grid 12) := box27970_0_gram40_run0Rows.map Grid.ofRows
private theorem box27970_0_gram40_run0_eq : (box27970_0_gram32_right.bind (run row27970Orientation.signs 16 0xb12021a8a2b6b2a682b3ba43b04343b1b210a8b9b39898b3ba53b45343b1b031)) = box27970_0_gram40_run0 := by decide +kernel

private theorem box27970_0_gram40_run : box27970_0_gram32_right.bind (run row27970Orientation.signs 16 0xb12021a8a2b6b2a682b3ba43b04343b1b210a8b9b39898b3ba53b45343b1b031) = box27970_0_gram40_run0 :=
  box27970_0_gram40_run0_eq

def box27970_0_gram40 : Tree 12 := .close 16 0xb12021a8a2b6b2a682b3ba43b04343b1b210a8b9b39898b3ba53b45343b1b031
private theorem box27970_0_gram40_checked : box27970_0_gram40.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram32_right = true :=
  Tree.checkToFrom_close_eq box27970_0_gram40_run (by decide +kernel)

def box27970_0_gram32 : Tree 12 := .split 4 0x437173b1b781b451 3 11 (-61246738316794) box27970_0_gram33 box27970_0_gram40
private theorem box27970_0_gram32_checked : box27970_0_gram32.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram31_left = true :=
  Tree.checkToFrom_split_eq box27970_0_gram32_run box27970_0_gram32_left_eq box27970_0_gram32_right_eq box27970_0_gram33_checked box27970_0_gram40_checked

private def box27970_0_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram31_right.bind (run row27970Orientation.signs 2 0x75b4b451))).map Grid.toRows)
private def box27970_0_gram41_run0 : Option (Grid 12) := box27970_0_gram41_run0Rows.map Grid.ofRows
private theorem box27970_0_gram41_run0_eq : (box27970_0_gram31_right.bind (run row27970Orientation.signs 2 0x75b4b451)) = box27970_0_gram41_run0 := by decide +kernel

private theorem box27970_0_gram41_run : box27970_0_gram31_right.bind (run row27970Orientation.signs 2 0x75b4b451) = box27970_0_gram41_run0 :=
  box27970_0_gram41_run0_eq

private def box27970_0_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram41_run0 0 0 3 11 (-61246738316794) false).map Grid.toRows)
private def box27970_0_gram41_left : Option (Grid 12) := box27970_0_gram41_leftRows.map Grid.ofRows
private theorem box27970_0_gram41_left_eq : splitChild? row27970Orientation.signs box27970_0_gram41_run0 0 0 3 11 (-61246738316794) false = box27970_0_gram41_left := by decide +kernel

private def box27970_0_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram41_run0 0 0 3 11 (-61246738316794) true).map Grid.toRows)
private def box27970_0_gram41_right : Option (Grid 12) := box27970_0_gram41_rightRows.map Grid.ofRows
private theorem box27970_0_gram41_right_eq : splitChild? row27970Orientation.signs box27970_0_gram41_run0 0 0 3 11 (-61246738316794) true = box27970_0_gram41_right := by decide +kernel

private theorem box27970_0_gram42_run : box27970_0_gram41_left.bind (run row27970Orientation.signs 0 0x0) = box27970_0_gram41_left :=
  run_from_zero row27970Orientation.signs 0 box27970_0_gram41_left

private def box27970_0_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram41_left 0 0 1 11 (85065168438236) false).map Grid.toRows)
private def box27970_0_gram42_left : Option (Grid 12) := box27970_0_gram42_leftRows.map Grid.ofRows
private theorem box27970_0_gram42_left_eq : splitChild? row27970Orientation.signs box27970_0_gram41_left 0 0 1 11 (85065168438236) false = box27970_0_gram42_left := by decide +kernel

private def box27970_0_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram41_left 0 0 1 11 (85065168438236) true).map Grid.toRows)
private def box27970_0_gram42_right : Option (Grid 12) := box27970_0_gram42_rightRows.map Grid.ofRows
private theorem box27970_0_gram42_right_eq : splitChild? row27970Orientation.signs box27970_0_gram41_left 0 0 1 11 (85065168438236) true = box27970_0_gram42_right := by decide +kernel

private def box27970_0_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram42_left.bind (run row27970Orientation.signs 9 0x5274b04375b143b1b78143b861b452b1b451))).map Grid.toRows)
private def box27970_0_gram43_run0 : Option (Grid 12) := box27970_0_gram43_run0Rows.map Grid.ofRows
private theorem box27970_0_gram43_run0_eq : (box27970_0_gram42_left.bind (run row27970Orientation.signs 9 0x5274b04375b143b1b78143b861b452b1b451)) = box27970_0_gram43_run0 := by decide +kernel

private theorem box27970_0_gram43_run : box27970_0_gram42_left.bind (run row27970Orientation.signs 9 0x5274b04375b143b1b78143b861b452b1b451) = box27970_0_gram43_run0 :=
  box27970_0_gram43_run0_eq

private def box27970_0_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram43_run0 0 0 3 11 (-85065168438236) false).map Grid.toRows)
private def box27970_0_gram43_left : Option (Grid 12) := box27970_0_gram43_leftRows.map Grid.ofRows
private theorem box27970_0_gram43_left_eq : splitChild? row27970Orientation.signs box27970_0_gram43_run0 0 0 3 11 (-85065168438236) false = box27970_0_gram43_left := by decide +kernel

private def box27970_0_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram43_run0 0 0 3 11 (-85065168438236) true).map Grid.toRows)
private def box27970_0_gram43_right : Option (Grid 12) := box27970_0_gram43_rightRows.map Grid.ofRows
private theorem box27970_0_gram43_right_eq : splitChild? row27970Orientation.signs box27970_0_gram43_run0 0 0 3 11 (-85065168438236) true = box27970_0_gram43_right := by decide +kernel

private def box27970_0_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram43_left.bind (run row27970Orientation.signs 9 0x527475b1b78161b8a39598b391b381b353b1))).map Grid.toRows)
private def box27970_0_gram44_run0 : Option (Grid 12) := box27970_0_gram44_run0Rows.map Grid.ofRows
private theorem box27970_0_gram44_run0_eq : (box27970_0_gram43_left.bind (run row27970Orientation.signs 9 0x527475b1b78161b8a39598b391b381b353b1)) = box27970_0_gram44_run0 := by decide +kernel

private theorem box27970_0_gram44_run : box27970_0_gram43_left.bind (run row27970Orientation.signs 9 0x527475b1b78161b8a39598b391b381b353b1) = box27970_0_gram44_run0 :=
  box27970_0_gram44_run0_eq

private def box27970_0_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram44_run0 0 0 1 11 (73155953377515) false).map Grid.toRows)
private def box27970_0_gram44_left : Option (Grid 12) := box27970_0_gram44_leftRows.map Grid.ofRows
private theorem box27970_0_gram44_left_eq : splitChild? row27970Orientation.signs box27970_0_gram44_run0 0 0 1 11 (73155953377515) false = box27970_0_gram44_left := by decide +kernel

private def box27970_0_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram44_run0 0 0 1 11 (73155953377515) true).map Grid.toRows)
private def box27970_0_gram44_right : Option (Grid 12) := box27970_0_gram44_rightRows.map Grid.ofRows
private theorem box27970_0_gram44_right_eq : splitChild? row27970Orientation.signs box27970_0_gram44_run0 0 0 1 11 (73155953377515) true = box27970_0_gram44_right := by decide +kernel

private def box27970_0_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram44_left.bind (run row27970Orientation.signs 31 0xa193a1839183a182a8628162a2818271826161b021b0a840a8b9a3b9a0b6b2a6a09571b480b481b3a253ba43a14384b153b143b160b140b1b781b451b031))).map Grid.toRows)
private def box27970_0_gram45_run0 : Option (Grid 12) := box27970_0_gram45_run0Rows.map Grid.ofRows
private theorem box27970_0_gram45_run0_eq : (box27970_0_gram44_left.bind (run row27970Orientation.signs 31 0xa193a1839183a182a8628162a2818271826161b021b0a840a8b9a3b9a0b6b2a6a09571b480b481b3a253ba43a14384b153b143b160b140b1b781b451b031)) = box27970_0_gram45_run0 := by decide +kernel

private theorem box27970_0_gram45_run : box27970_0_gram44_left.bind (run row27970Orientation.signs 31 0xa193a1839183a182a8628162a2818271826161b021b0a840a8b9a3b9a0b6b2a6a09571b480b481b3a253ba43a14384b153b143b160b140b1b781b451b031) = box27970_0_gram45_run0 :=
  box27970_0_gram45_run0_eq

def box27970_0_gram45 : Tree 12 := .close 31 0xa193a1839183a182a8628162a2818271826161b021b0a840a8b9a3b9a0b6b2a6a09571b480b481b3a253ba43a14384b153b143b160b140b1b781b451b031
private theorem box27970_0_gram45_checked : box27970_0_gram45.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram44_left = true :=
  Tree.checkToFrom_close_eq box27970_0_gram45_run (by decide +kernel)

private def box27970_0_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram44_right.bind (run row27970Orientation.signs 17 0xb21021b7b2a6a25352b1b78152b021b0a3b9b2a671b481b3ba53a25353b150b1b031))).map Grid.toRows)
private def box27970_0_gram46_run0 : Option (Grid 12) := box27970_0_gram46_run0Rows.map Grid.ofRows
private theorem box27970_0_gram46_run0_eq : (box27970_0_gram44_right.bind (run row27970Orientation.signs 17 0xb21021b7b2a6a25352b1b78152b021b0a3b9b2a671b481b3ba53a25353b150b1b031)) = box27970_0_gram46_run0 := by decide +kernel

private theorem box27970_0_gram46_run : box27970_0_gram44_right.bind (run row27970Orientation.signs 17 0xb21021b7b2a6a25352b1b78152b021b0a3b9b2a671b481b3ba53a25353b150b1b031) = box27970_0_gram46_run0 :=
  box27970_0_gram46_run0_eq

def box27970_0_gram46 : Tree 12 := .close 17 0xb21021b7b2a6a25352b1b78152b021b0a3b9b2a671b481b3ba53a25353b150b1b031
private theorem box27970_0_gram46_checked : box27970_0_gram46.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram44_right = true :=
  Tree.checkToFrom_close_eq box27970_0_gram46_run (by decide +kernel)

def box27970_0_gram44 : Tree 12 := .split 9 0x527475b1b78161b8a39598b391b381b353b1 1 11 (73155953377515) box27970_0_gram45 box27970_0_gram46
private theorem box27970_0_gram44_checked : box27970_0_gram44.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram43_left = true :=
  Tree.checkToFrom_split_eq box27970_0_gram44_run box27970_0_gram44_left_eq box27970_0_gram44_right_eq box27970_0_gram45_checked box27970_0_gram46_checked

private def box27970_0_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram43_right.bind (run row27970Orientation.signs 21 0x321032ba21b7a2b6b2a6a253ba43b78152b021b0b2105210a3b9b2a681b3a253ba4353b143b150b1b031))).map Grid.toRows)
private def box27970_0_gram47_run0 : Option (Grid 12) := box27970_0_gram47_run0Rows.map Grid.ofRows
private theorem box27970_0_gram47_run0_eq : (box27970_0_gram43_right.bind (run row27970Orientation.signs 21 0x321032ba21b7a2b6b2a6a253ba43b78152b021b0b2105210a3b9b2a681b3a253ba4353b143b150b1b031)) = box27970_0_gram47_run0 := by decide +kernel

private theorem box27970_0_gram47_run : box27970_0_gram43_right.bind (run row27970Orientation.signs 21 0x321032ba21b7a2b6b2a6a253ba43b78152b021b0b2105210a3b9b2a681b3a253ba4353b143b150b1b031) = box27970_0_gram47_run0 :=
  box27970_0_gram47_run0_eq

def box27970_0_gram47 : Tree 12 := .close 21 0x321032ba21b7a2b6b2a6a253ba43b78152b021b0b2105210a3b9b2a681b3a253ba4353b143b150b1b031
private theorem box27970_0_gram47_checked : box27970_0_gram47.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram43_right = true :=
  Tree.checkToFrom_close_eq box27970_0_gram47_run (by decide +kernel)

def box27970_0_gram43 : Tree 12 := .split 9 0x5274b04375b143b1b78143b861b452b1b451 3 11 (-85065168438236) box27970_0_gram44 box27970_0_gram47
private theorem box27970_0_gram43_checked : box27970_0_gram43.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram42_left = true :=
  Tree.checkToFrom_split_eq box27970_0_gram43_run box27970_0_gram43_left_eq box27970_0_gram43_right_eq box27970_0_gram44_checked box27970_0_gram47_checked

private def box27970_0_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram42_right.bind (run row27970Orientation.signs 24 0xb154b4515274b154b4517541b154b45171b4b154b781b45171b4b154b451b154b451b154b451b15475b1b781b451b051))).map Grid.toRows)
private def box27970_0_gram48_run0 : Option (Grid 12) := box27970_0_gram48_run0Rows.map Grid.ofRows
private theorem box27970_0_gram48_run0_eq : (box27970_0_gram42_right.bind (run row27970Orientation.signs 24 0xb154b4515274b154b4517541b154b45171b4b154b781b45171b4b154b451b154b451b154b451b15475b1b781b451b051)) = box27970_0_gram48_run0 := by decide +kernel

private theorem box27970_0_gram48_run : box27970_0_gram42_right.bind (run row27970Orientation.signs 24 0xb154b4515274b154b4517541b154b45171b4b154b781b45171b4b154b451b154b451b154b451b15475b1b781b451b051) = box27970_0_gram48_run0 :=
  box27970_0_gram48_run0_eq

private def box27970_0_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram48_run0 0 0 3 11 (-85065168438236) false).map Grid.toRows)
private def box27970_0_gram48_left : Option (Grid 12) := box27970_0_gram48_leftRows.map Grid.ofRows
private theorem box27970_0_gram48_left_eq : splitChild? row27970Orientation.signs box27970_0_gram48_run0 0 0 3 11 (-85065168438236) false = box27970_0_gram48_left := by decide +kernel

private def box27970_0_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram48_run0 0 0 3 11 (-85065168438236) true).map Grid.toRows)
private def box27970_0_gram48_right : Option (Grid 12) := box27970_0_gram48_rightRows.map Grid.ofRows
private theorem box27970_0_gram48_right_eq : splitChild? row27970Orientation.signs box27970_0_gram48_run0 0 0 3 11 (-85065168438236) true = box27970_0_gram48_right := by decide +kernel

private def box27970_0_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram48_left.bind (run row27970Orientation.signs 6 0xb741534143b884b143b152b1))).map Grid.toRows)
private def box27970_0_gram49_run0 : Option (Grid 12) := box27970_0_gram49_run0Rows.map Grid.ofRows
private theorem box27970_0_gram49_run0_eq : (box27970_0_gram48_left.bind (run row27970Orientation.signs 6 0xb741534143b884b143b152b1)) = box27970_0_gram49_run0 := by decide +kernel

private theorem box27970_0_gram49_run : box27970_0_gram48_left.bind (run row27970Orientation.signs 6 0xb741534143b884b143b152b1) = box27970_0_gram49_run0 :=
  box27970_0_gram49_run0_eq

private def box27970_0_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram49_run0 0 0 3 11 (-96974383498957) false).map Grid.toRows)
private def box27970_0_gram49_left : Option (Grid 12) := box27970_0_gram49_leftRows.map Grid.ofRows
private theorem box27970_0_gram49_left_eq : splitChild? row27970Orientation.signs box27970_0_gram49_run0 0 0 3 11 (-96974383498957) false = box27970_0_gram49_left := by decide +kernel

private def box27970_0_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram49_run0 0 0 3 11 (-96974383498957) true).map Grid.toRows)
private def box27970_0_gram49_right : Option (Grid 12) := box27970_0_gram49_rightRows.map Grid.ofRows
private theorem box27970_0_gram49_right_eq : splitChild? row27970Orientation.signs box27970_0_gram49_run0 0 0 3 11 (-96974383498957) true = box27970_0_gram49_right := by decide +kernel

private def box27970_0_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram49_left.bind (run row27970Orientation.signs 32 0x52a9a2b6a25352b19281b2718271923021303210b2a692a632a552b45274a25352b042b021b0a3b9b2a6ba53a253b05350b1a3b952b6527465a3ba5342b0a3b963b9b2a695b39683ba53a253b05350b153414031a3b963b943b863b498b391b3ba53b05343b150b1b031))).map Grid.toRows)
private def box27970_0_gram50_run0 : Option (Grid 12) := box27970_0_gram50_run0Rows.map Grid.ofRows
private theorem box27970_0_gram50_run0_eq : (box27970_0_gram49_left.bind (run row27970Orientation.signs 32 0x52a9a2b6a25352b19281b2718271923021303210b2a692a632a552b45274a25352b042b021b0a3b9b2a6ba53a253b05350b1a3b952b6527465a3ba5342b0a3b963b9b2a695b39683ba53a253b05350b153414031a3b963b943b863b498b391b3ba53b05343b150b1b031)) = box27970_0_gram50_run0 := by decide +kernel

private def box27970_0_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram50_run0.bind (run row27970Orientation.signs 21 0x52a9a2b6a25352b19281b2718271923021303210b2a692a632a552b45274a25352b042b021b0a3b9b2a6))).map Grid.toRows)
private def box27970_0_gram50_run32 : Option (Grid 12) := box27970_0_gram50_run32Rows.map Grid.ofRows
private theorem box27970_0_gram50_run32_eq : (box27970_0_gram50_run0.bind (run row27970Orientation.signs 21 0x52a9a2b6a25352b19281b2718271923021303210b2a692a632a552b45274a25352b042b021b0a3b9b2a6)) = box27970_0_gram50_run32 := by decide +kernel

private theorem box27970_0_gram50_run : box27970_0_gram49_left.bind (run row27970Orientation.signs 53 0x52a9a2b6a25352b19281b2718271923021303210b2a692a632a552b45274a25352b042b021b0a3b9b2a6ba53a253b05350b1a3b952b6527465a3ba5342b0a3b963b9b2a695b39683ba53a253b05350b153414031a3b963b943b863b498b391b3ba53b05343b150b1b031) = box27970_0_gram50_run32 :=
  run_from_eq row27970Orientation.signs 32 21 0x52a9a2b6a25352b19281b2718271923021303210b2a692a632a552b45274a25352b042b021b0a3b9b2a6ba53a253b05350b1a3b952b6527465a3ba5342b0a3b963b9b2a695b39683ba53a253b05350b153414031a3b963b943b863b498b391b3ba53b05343b150b1b031 box27970_0_gram50_run0_eq (box27970_0_gram50_run32_eq)

def box27970_0_gram50 : Tree 12 := .close 53 0x52a9a2b6a25352b19281b2718271923021303210b2a692a632a552b45274a25352b042b021b0a3b9b2a6ba53a253b05350b1a3b952b6527465a3ba5342b0a3b963b9b2a695b39683ba53a253b05350b153414031a3b963b943b863b498b391b3ba53b05343b150b1b031
private theorem box27970_0_gram50_checked : box27970_0_gram50.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram49_left = true :=
  Tree.checkToFrom_close_eq box27970_0_gram50_run (by decide +kernel)

private def box27970_0_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram49_right.bind (run row27970Orientation.signs 30 0xb0a4b0a2a072ba6270b1a781b281a281827121b0a8b9b2a670b4a184ba53a253a05350b140b15341b031a8b9a3b998b381b3ba53a143b04353b143b1))).map Grid.toRows)
private def box27970_0_gram51_run0 : Option (Grid 12) := box27970_0_gram51_run0Rows.map Grid.ofRows
private theorem box27970_0_gram51_run0_eq : (box27970_0_gram49_right.bind (run row27970Orientation.signs 30 0xb0a4b0a2a072ba6270b1a781b281a281827121b0a8b9b2a670b4a184ba53a253a05350b140b15341b031a8b9a3b998b381b3ba53a143b04353b143b1)) = box27970_0_gram51_run0 := by decide +kernel

private theorem box27970_0_gram51_run : box27970_0_gram49_right.bind (run row27970Orientation.signs 30 0xb0a4b0a2a072ba6270b1a781b281a281827121b0a8b9b2a670b4a184ba53a253a05350b140b15341b031a8b9a3b998b381b3ba53a143b04353b143b1) = box27970_0_gram51_run0 :=
  box27970_0_gram51_run0_eq

def box27970_0_gram51 : Tree 12 := .close 30 0xb0a4b0a2a072ba6270b1a781b281a281827121b0a8b9b2a670b4a184ba53a253a05350b140b15341b031a8b9a3b998b381b3ba53a143b04353b143b1
private theorem box27970_0_gram51_checked : box27970_0_gram51.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram49_right = true :=
  Tree.checkToFrom_close_eq box27970_0_gram51_run (by decide +kernel)

def box27970_0_gram49 : Tree 12 := .split 6 0xb741534143b884b143b152b1 3 11 (-96974383498957) box27970_0_gram50 box27970_0_gram51
private theorem box27970_0_gram49_checked : box27970_0_gram49.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram48_left = true :=
  Tree.checkToFrom_split_eq box27970_0_gram49_run box27970_0_gram49_left_eq box27970_0_gram49_right_eq box27970_0_gram50_checked box27970_0_gram51_checked

private def box27970_0_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram48_right.bind (run row27970Orientation.signs 26 0x321021b821b7b2a632a55274ba53a25352b142b1b781b281827152b021b0b2a6a395b15481b3ba53a25353b152b150b1b451b031))).map Grid.toRows)
private def box27970_0_gram52_run0 : Option (Grid 12) := box27970_0_gram52_run0Rows.map Grid.ofRows
private theorem box27970_0_gram52_run0_eq : (box27970_0_gram48_right.bind (run row27970Orientation.signs 26 0x321021b821b7b2a632a55274ba53a25352b142b1b781b281827152b021b0b2a6a395b15481b3ba53a25353b152b150b1b451b031)) = box27970_0_gram52_run0 := by decide +kernel

private theorem box27970_0_gram52_run : box27970_0_gram48_right.bind (run row27970Orientation.signs 26 0x321021b821b7b2a632a55274ba53a25352b142b1b781b281827152b021b0b2a6a395b15481b3ba53a25353b152b150b1b451b031) = box27970_0_gram52_run0 :=
  box27970_0_gram52_run0_eq

def box27970_0_gram52 : Tree 12 := .close 26 0x321021b821b7b2a632a55274ba53a25352b142b1b781b281827152b021b0b2a6a395b15481b3ba53a25353b152b150b1b451b031
private theorem box27970_0_gram52_checked : box27970_0_gram52.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram48_right = true :=
  Tree.checkToFrom_close_eq box27970_0_gram52_run (by decide +kernel)

def box27970_0_gram48 : Tree 12 := .split 24 0xb154b4515274b154b4517541b154b45171b4b154b781b45171b4b154b451b154b451b154b451b15475b1b781b451b051 3 11 (-85065168438236) box27970_0_gram49 box27970_0_gram52
private theorem box27970_0_gram48_checked : box27970_0_gram48.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram42_right = true :=
  Tree.checkToFrom_split_eq box27970_0_gram48_run box27970_0_gram48_left_eq box27970_0_gram48_right_eq box27970_0_gram49_checked box27970_0_gram52_checked

def box27970_0_gram42 : Tree 12 := .split 0 0x0 1 11 (85065168438236) box27970_0_gram43 box27970_0_gram48
private theorem box27970_0_gram42_checked : box27970_0_gram42.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram41_left = true :=
  Tree.checkToFrom_split_eq box27970_0_gram42_run box27970_0_gram42_left_eq box27970_0_gram42_right_eq box27970_0_gram43_checked box27970_0_gram48_checked

private def box27970_0_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram41_right.bind (run row27970Orientation.signs 31 0xa8b9a3b9b39898b3ba53a3b9b39898b391b3ba53a3b9b39898b3ba53b39898b3b39898b391b8b39898b381b3b39898b3b0315210b39898b3b043504343b1))).map Grid.toRows)
private def box27970_0_gram53_run0 : Option (Grid 12) := box27970_0_gram53_run0Rows.map Grid.ofRows
private theorem box27970_0_gram53_run0_eq : (box27970_0_gram41_right.bind (run row27970Orientation.signs 31 0xa8b9a3b9b39898b3ba53a3b9b39898b391b3ba53a3b9b39898b3ba53b39898b3b39898b391b8b39898b381b3b39898b3b0315210b39898b3b043504343b1)) = box27970_0_gram53_run0 := by decide +kernel

private theorem box27970_0_gram53_run : box27970_0_gram41_right.bind (run row27970Orientation.signs 31 0xa8b9a3b9b39898b3ba53a3b9b39898b391b3ba53a3b9b39898b3ba53b39898b3b39898b391b8b39898b381b3b39898b3b0315210b39898b3b043504343b1) = box27970_0_gram53_run0 :=
  box27970_0_gram53_run0_eq

private def box27970_0_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram53_run0 0 0 1 11 (85065168438236) false).map Grid.toRows)
private def box27970_0_gram53_left : Option (Grid 12) := box27970_0_gram53_leftRows.map Grid.ofRows
private theorem box27970_0_gram53_left_eq : splitChild? row27970Orientation.signs box27970_0_gram53_run0 0 0 1 11 (85065168438236) false = box27970_0_gram53_left := by decide +kernel

private def box27970_0_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram53_run0 0 0 1 11 (85065168438236) true).map Grid.toRows)
private def box27970_0_gram53_right : Option (Grid 12) := box27970_0_gram53_rightRows.map Grid.ofRows
private theorem box27970_0_gram53_right_eq : splitChild? row27970Orientation.signs box27970_0_gram53_run0 0 0 1 11 (85065168438236) true = box27970_0_gram53_right := by decide +kernel

private def box27970_0_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram53_left.bind (run row27970Orientation.signs 17 0xb21021a8a2b6b2a6a19494b382b391b38193a253ba43a54353b143b1b451b031b210))).map Grid.toRows)
private def box27970_0_gram54_run0 : Option (Grid 12) := box27970_0_gram54_run0Rows.map Grid.ofRows
private theorem box27970_0_gram54_run0_eq : (box27970_0_gram53_left.bind (run row27970Orientation.signs 17 0xb21021a8a2b6b2a6a19494b382b391b38193a253ba43a54353b143b1b451b031b210)) = box27970_0_gram54_run0 := by decide +kernel

private theorem box27970_0_gram54_run : box27970_0_gram53_left.bind (run row27970Orientation.signs 17 0xb21021a8a2b6b2a6a19494b382b391b38193a253ba43a54353b143b1b451b031b210) = box27970_0_gram54_run0 :=
  box27970_0_gram54_run0_eq

def box27970_0_gram54 : Tree 12 := .close 17 0xb21021a8a2b6b2a6a19494b382b391b38193a253ba43a54353b143b1b451b031b210
private theorem box27970_0_gram54_checked : box27970_0_gram54.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram53_left = true :=
  Tree.checkToFrom_close_eq box27970_0_gram54_run (by decide +kernel)

private def box27970_0_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_gram53_right.bind (run row27970Orientation.signs 14 0x706260b170919781768161b097b861a8a18491b381b384b1b451b031))).map Grid.toRows)
private def box27970_0_gram55_run0 : Option (Grid 12) := box27970_0_gram55_run0Rows.map Grid.ofRows
private theorem box27970_0_gram55_run0_eq : (box27970_0_gram53_right.bind (run row27970Orientation.signs 14 0x706260b170919781768161b097b861a8a18491b381b384b1b451b031)) = box27970_0_gram55_run0 := by decide +kernel

private theorem box27970_0_gram55_run : box27970_0_gram53_right.bind (run row27970Orientation.signs 14 0x706260b170919781768161b097b861a8a18491b381b384b1b451b031) = box27970_0_gram55_run0 :=
  box27970_0_gram55_run0_eq

def box27970_0_gram55 : Tree 12 := .close 14 0x706260b170919781768161b097b861a8a18491b381b384b1b451b031
private theorem box27970_0_gram55_checked : box27970_0_gram55.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram53_right = true :=
  Tree.checkToFrom_close_eq box27970_0_gram55_run (by decide +kernel)

def box27970_0_gram53 : Tree 12 := .split 31 0xa8b9a3b9b39898b3ba53a3b9b39898b391b3ba53a3b9b39898b3ba53b39898b3b39898b391b8b39898b381b3b39898b3b0315210b39898b3b043504343b1 1 11 (85065168438236) box27970_0_gram54 box27970_0_gram55
private theorem box27970_0_gram53_checked : box27970_0_gram53.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram41_right = true :=
  Tree.checkToFrom_split_eq box27970_0_gram53_run box27970_0_gram53_left_eq box27970_0_gram53_right_eq box27970_0_gram54_checked box27970_0_gram55_checked

def box27970_0_gram41 : Tree 12 := .split 2 0x75b4b451 3 11 (-61246738316794) box27970_0_gram42 box27970_0_gram53
private theorem box27970_0_gram41_checked : box27970_0_gram41.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram31_right = true :=
  Tree.checkToFrom_split_eq box27970_0_gram41_run box27970_0_gram41_left_eq box27970_0_gram41_right_eq box27970_0_gram42_checked box27970_0_gram53_checked

def box27970_0_gram31 : Tree 12 := .split 1 0xb093 1 11 (61246738316794) box27970_0_gram32 box27970_0_gram41
theorem box27970_0_gram31_checked : box27970_0_gram31.checkToFrom row27970Orientation.signs (fun _ => false) box27970_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box27970_0_gram31_run box27970_0_gram31_left_eq box27970_0_gram31_right_eq box27970_0_gram32_checked box27970_0_gram41_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
