module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12138Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12138Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12138 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12138_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12138Pattern row12138Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box12138_2_start : Option (Grid 12) := box12138_2_startRows.map Grid.ofRows
private theorem box12138_2_start_eq : (some (angleStart row12138Pattern row12138Cuts (206004498580110, 206373934487043))) = box12138_2_start := by decide +kernel

private def box12138_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_2_start.bind (run row12138Orientation.signs 32 0x65b22130321061a7219772b6b2766032927121303210a1b7219772b6b276b132927121303210219772b6b27621303210219772b642a6b276439192712130321096a764a772b6b27692b5b194a9749174b173))).map Grid.toRows)
private def box12138_2_gram0_run0 : Option (Grid 12) := box12138_2_gram0_run0Rows.map Grid.ofRows
private theorem box12138_2_gram0_run0_eq : (box12138_2_start.bind (run row12138Orientation.signs 32 0x65b22130321061a7219772b6b2766032927121303210a1b7219772b6b276b132927121303210219772b6b27621303210219772b642a6b276439192712130321096a764a772b6b27692b5b194a9749174b173)) = box12138_2_gram0_run0 := by decide +kernel

private def box12138_2_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_2_gram0_run0.bind (run row12138Orientation.signs 9 0x65b22130321061a7219772b6b27660329271))).map Grid.toRows)
private def box12138_2_gram0_run32 : Option (Grid 12) := box12138_2_gram0_run32Rows.map Grid.ofRows
private theorem box12138_2_gram0_run32_eq : (box12138_2_gram0_run0.bind (run row12138Orientation.signs 9 0x65b22130321061a7219772b6b27660329271)) = box12138_2_gram0_run32 := by decide +kernel

private theorem box12138_2_gram0_run : box12138_2_start.bind (run row12138Orientation.signs 41 0x65b22130321061a7219772b6b2766032927121303210a1b7219772b6b276b132927121303210219772b6b27621303210219772b642a6b276439192712130321096a764a772b6b27692b5b194a9749174b173) = box12138_2_gram0_run32 :=
  run_from_eq row12138Orientation.signs 32 9 0x65b22130321061a7219772b6b2766032927121303210a1b7219772b6b276b132927121303210219772b6b27621303210219772b642a6b276439192712130321096a764a772b6b27692b5b194a9749174b173 box12138_2_gram0_run0_eq (box12138_2_gram0_run32_eq)

private def box12138_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_2_gram0_run32 0 0 8 10 (-110381260328178) false).map Grid.toRows)
private def box12138_2_gram0_left : Option (Grid 12) := box12138_2_gram0_leftRows.map Grid.ofRows
private theorem box12138_2_gram0_left_eq : splitChild? row12138Orientation.signs box12138_2_gram0_run32 0 0 8 10 (-110381260328178) false = box12138_2_gram0_left := by decide +kernel

private def box12138_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_2_gram0_run32 0 0 8 10 (-110381260328178) true).map Grid.toRows)
private def box12138_2_gram0_right : Option (Grid 12) := box12138_2_gram0_rightRows.map Grid.ofRows
private theorem box12138_2_gram0_right_eq : splitChild? row12138Orientation.signs box12138_2_gram0_run32 0 0 8 10 (-110381260328178) true = box12138_2_gram0_right := by decide +kernel

private def box12138_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_2_gram0_left.bind (run row12138Orientation.signs 12 0x645264714271726161a961a74297a197a9b6a98596716120))).map Grid.toRows)
private def box12138_2_gram1_run0 : Option (Grid 12) := box12138_2_gram1_run0Rows.map Grid.ofRows
private theorem box12138_2_gram1_run0_eq : (box12138_2_gram0_left.bind (run row12138Orientation.signs 12 0x645264714271726161a961a74297a197a9b6a98596716120)) = box12138_2_gram1_run0 := by decide +kernel

private theorem box12138_2_gram1_run : box12138_2_gram0_left.bind (run row12138Orientation.signs 12 0x645264714271726161a961a74297a197a9b6a98596716120) = box12138_2_gram1_run0 :=
  box12138_2_gram1_run0_eq

def box12138_2_gram1 : Tree 12 := .close 12 0x645264714271726161a961a74297a197a9b6a98596716120
private theorem box12138_2_gram1_checked : box12138_2_gram1.checkToFrom row12138Orientation.signs (fun _ => false) box12138_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box12138_2_gram1_run (by decide +kernel)

private def box12138_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_2_gram0_right.bind (run row12138Orientation.signs 26 0x5194a07440319580431090414031431086b9649796714031431061a7403161204310a1b74297b132703260329271403121303210))).map Grid.toRows)
private def box12138_2_gram2_run0 : Option (Grid 12) := box12138_2_gram2_run0Rows.map Grid.ofRows
private theorem box12138_2_gram2_run0_eq : (box12138_2_gram0_right.bind (run row12138Orientation.signs 26 0x5194a07440319580431090414031431086b9649796714031431061a7403161204310a1b74297b132703260329271403121303210)) = box12138_2_gram2_run0 := by decide +kernel

private theorem box12138_2_gram2_run : box12138_2_gram0_right.bind (run row12138Orientation.signs 26 0x5194a07440319580431090414031431086b9649796714031431061a7403161204310a1b74297b132703260329271403121303210) = box12138_2_gram2_run0 :=
  box12138_2_gram2_run0_eq

private def box12138_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_2_gram2_run0 0 0 8 11 (-109264431953044) false).map Grid.toRows)
private def box12138_2_gram2_left : Option (Grid 12) := box12138_2_gram2_leftRows.map Grid.ofRows
private theorem box12138_2_gram2_left_eq : splitChild? row12138Orientation.signs box12138_2_gram2_run0 0 0 8 11 (-109264431953044) false = box12138_2_gram2_left := by decide +kernel

private def box12138_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_2_gram2_run0 0 0 8 11 (-109264431953044) true).map Grid.toRows)
private def box12138_2_gram2_right : Option (Grid 12) := box12138_2_gram2_rightRows.map Grid.ofRows
private theorem box12138_2_gram2_right_eq : splitChild? row12138Orientation.signs box12138_2_gram2_run0 0 0 8 11 (-109264431953044) true = box12138_2_gram2_right := by decide +kernel

private def box12138_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_2_gram2_left.bind (run row12138Orientation.signs 1 0xb598))).map Grid.toRows)
private def box12138_2_gram3_run0 : Option (Grid 12) := box12138_2_gram3_run0Rows.map Grid.ofRows
private theorem box12138_2_gram3_run0_eq : (box12138_2_gram2_left.bind (run row12138Orientation.signs 1 0xb598)) = box12138_2_gram3_run0 := by decide +kernel

private theorem box12138_2_gram3_run : box12138_2_gram2_left.bind (run row12138Orientation.signs 1 0xb598) = box12138_2_gram3_run0 :=
  box12138_2_gram3_run0_eq

def box12138_2_gram3 : Tree 12 := .close 1 0xb598
private theorem box12138_2_gram3_checked : box12138_2_gram3.checkToFrom row12138Orientation.signs (fun _ => false) box12138_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box12138_2_gram3_run (by decide +kernel)

private theorem box12138_2_gram4_run : box12138_2_gram2_right.bind (run row12138Orientation.signs 0 0x0) = box12138_2_gram2_right :=
  run_from_zero row12138Orientation.signs 0 box12138_2_gram2_right

private def box12138_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_2_gram2_right 0 0 8 10 (-65222684207078) false).map Grid.toRows)
private def box12138_2_gram4_left : Option (Grid 12) := box12138_2_gram4_leftRows.map Grid.ofRows
private theorem box12138_2_gram4_left_eq : splitChild? row12138Orientation.signs box12138_2_gram2_right 0 0 8 10 (-65222684207078) false = box12138_2_gram4_left := by decide +kernel

private def box12138_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_2_gram2_right 0 0 8 10 (-65222684207078) true).map Grid.toRows)
private def box12138_2_gram4_right : Option (Grid 12) := box12138_2_gram4_rightRows.map Grid.ofRows
private theorem box12138_2_gram4_right_eq : splitChild? row12138Orientation.signs box12138_2_gram2_right 0 0 8 10 (-65222684207078) true = box12138_2_gram4_right := by decide +kernel

private def box12138_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_2_gram4_left.bind (run row12138Orientation.signs 2 0x819484a6))).map Grid.toRows)
private def box12138_2_gram5_run0 : Option (Grid 12) := box12138_2_gram5_run0Rows.map Grid.ofRows
private theorem box12138_2_gram5_run0_eq : (box12138_2_gram4_left.bind (run row12138Orientation.signs 2 0x819484a6)) = box12138_2_gram5_run0 := by decide +kernel

private theorem box12138_2_gram5_run : box12138_2_gram4_left.bind (run row12138Orientation.signs 2 0x819484a6) = box12138_2_gram5_run0 :=
  box12138_2_gram5_run0_eq

private def box12138_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_2_gram5_run0 0 0 8 11 (-64664270019511) false).map Grid.toRows)
private def box12138_2_gram5_left : Option (Grid 12) := box12138_2_gram5_leftRows.map Grid.ofRows
private theorem box12138_2_gram5_left_eq : splitChild? row12138Orientation.signs box12138_2_gram5_run0 0 0 8 11 (-64664270019511) false = box12138_2_gram5_left := by decide +kernel

private def box12138_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_2_gram5_run0 0 0 8 11 (-64664270019511) true).map Grid.toRows)
private def box12138_2_gram5_right : Option (Grid 12) := box12138_2_gram5_rightRows.map Grid.ofRows
private theorem box12138_2_gram5_right_eq : splitChild? row12138Orientation.signs box12138_2_gram5_run0 0 0 8 11 (-64664270019511) true = box12138_2_gram5_right := by decide +kernel

private def box12138_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_2_gram5_left.bind (run row12138Orientation.signs 7 0x805181b951b995b8b598b19881b3))).map Grid.toRows)
private def box12138_2_gram6_run0 : Option (Grid 12) := box12138_2_gram6_run0Rows.map Grid.ofRows
private theorem box12138_2_gram6_run0_eq : (box12138_2_gram5_left.bind (run row12138Orientation.signs 7 0x805181b951b995b8b598b19881b3)) = box12138_2_gram6_run0 := by decide +kernel

private theorem box12138_2_gram6_run : box12138_2_gram5_left.bind (run row12138Orientation.signs 7 0x805181b951b995b8b598b19881b3) = box12138_2_gram6_run0 :=
  box12138_2_gram6_run0_eq

def box12138_2_gram6 : Tree 12 := .close 7 0x805181b951b995b8b598b19881b3
private theorem box12138_2_gram6_checked : box12138_2_gram6.checkToFrom row12138Orientation.signs (fun _ => false) box12138_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box12138_2_gram6_run (by decide +kernel)

private def box12138_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_2_gram5_right.bind (run row12138Orientation.signs 15 0x6452647142717261612061b960849671642061206084846086ba86a787ba))).map Grid.toRows)
private def box12138_2_gram7_run0 : Option (Grid 12) := box12138_2_gram7_run0Rows.map Grid.ofRows
private theorem box12138_2_gram7_run0_eq : (box12138_2_gram5_right.bind (run row12138Orientation.signs 15 0x6452647142717261612061b960849671642061206084846086ba86a787ba)) = box12138_2_gram7_run0 := by decide +kernel

private theorem box12138_2_gram7_run : box12138_2_gram5_right.bind (run row12138Orientation.signs 15 0x6452647142717261612061b960849671642061206084846086ba86a787ba) = box12138_2_gram7_run0 :=
  box12138_2_gram7_run0_eq

def box12138_2_gram7 : Tree 12 := .close 15 0x6452647142717261612061b960849671642061206084846086ba86a787ba
private theorem box12138_2_gram7_checked : box12138_2_gram7.checkToFrom row12138Orientation.signs (fun _ => false) box12138_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box12138_2_gram7_run (by decide +kernel)

def box12138_2_gram5 : Tree 12 := .split 2 0x819484a6 8 11 (-64664270019511) box12138_2_gram6 box12138_2_gram7
private theorem box12138_2_gram5_checked : box12138_2_gram5.checkToFrom row12138Orientation.signs (fun _ => false) box12138_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box12138_2_gram5_run box12138_2_gram5_left_eq box12138_2_gram5_right_eq box12138_2_gram6_checked box12138_2_gram7_checked

private def box12138_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_2_gram4_right.bind (run row12138Orientation.signs 12 0xa9b6a976a9649671647161b99671612060a886a787baa085))).map Grid.toRows)
private def box12138_2_gram8_run0 : Option (Grid 12) := box12138_2_gram8_run0Rows.map Grid.ofRows
private theorem box12138_2_gram8_run0_eq : (box12138_2_gram4_right.bind (run row12138Orientation.signs 12 0xa9b6a976a9649671647161b99671612060a886a787baa085)) = box12138_2_gram8_run0 := by decide +kernel

private theorem box12138_2_gram8_run : box12138_2_gram4_right.bind (run row12138Orientation.signs 12 0xa9b6a976a9649671647161b99671612060a886a787baa085) = box12138_2_gram8_run0 :=
  box12138_2_gram8_run0_eq

def box12138_2_gram8 : Tree 12 := .close 12 0xa9b6a976a9649671647161b99671612060a886a787baa085
private theorem box12138_2_gram8_checked : box12138_2_gram8.checkToFrom row12138Orientation.signs (fun _ => false) box12138_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box12138_2_gram8_run (by decide +kernel)

def box12138_2_gram4 : Tree 12 := .split 0 0x0 8 10 (-65222684207078) box12138_2_gram5 box12138_2_gram8
private theorem box12138_2_gram4_checked : box12138_2_gram4.checkToFrom row12138Orientation.signs (fun _ => false) box12138_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box12138_2_gram4_run box12138_2_gram4_left_eq box12138_2_gram4_right_eq box12138_2_gram5_checked box12138_2_gram8_checked

def box12138_2_gram2 : Tree 12 := .split 26 0x5194a07440319580431090414031431086b9649796714031431061a7403161204310a1b74297b132703260329271403121303210 8 11 (-109264431953044) box12138_2_gram3 box12138_2_gram4
private theorem box12138_2_gram2_checked : box12138_2_gram2.checkToFrom row12138Orientation.signs (fun _ => false) box12138_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box12138_2_gram2_run box12138_2_gram2_left_eq box12138_2_gram2_right_eq box12138_2_gram3_checked box12138_2_gram4_checked

def box12138_2_gram0 : Tree 12 := .split 41 0x65b22130321061a7219772b6b2766032927121303210a1b7219772b6b276b132927121303210219772b6b27621303210219772b642a6b276439192712130321096a764a772b6b27692b5b194a9749174b173 8 10 (-110381260328178) box12138_2_gram1 box12138_2_gram2
private theorem box12138_2_gram0_checked : box12138_2_gram0.checkToFrom row12138Orientation.signs (fun _ => false) box12138_2_start = true :=
  Tree.checkToFrom_split_eq box12138_2_gram0_run box12138_2_gram0_left_eq box12138_2_gram0_right_eq box12138_2_gram1_checked box12138_2_gram2_checked

def box12138_2 : CoherenceTree 12 := .box box12138_2_gram0

theorem box12138_2_checked : box12138_2.withAngles row12138Pattern row12138Orientation.signs row12138Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12138Pattern) (s := row12138Orientation.signs) (cuts := row12138Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box12138_2_gram0)
    box12138_2_start_eq box12138_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
