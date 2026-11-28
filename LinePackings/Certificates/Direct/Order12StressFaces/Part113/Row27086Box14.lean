module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27086Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27086Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27086 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27086_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27086Pattern row27086Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box27086_14_start : Option (Grid 12) := box27086_14_startRows.map Grid.ofRows
private theorem box27086_14_start_eq : (some (angleStart row27086Pattern row27086Cuts (208959985835573, 209329421742506))) = box27086_14_start := by decide +kernel

private def box27086_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_14_start.bind (run row27086Orientation.signs 13 0xa25332102150502164ba63a8a986a0b4a573a0436052b0419041))).map Grid.toRows)
private def box27086_14_gram0_run0 : Option (Grid 12) := box27086_14_gram0_run0Rows.map Grid.ofRows
private theorem box27086_14_gram0_run0_eq : (box27086_14_start.bind (run row27086Orientation.signs 13 0xa25332102150502164ba63a8a986a0b4a573a0436052b0419041)) = box27086_14_gram0_run0 := by decide +kernel

private theorem box27086_14_gram0_run : box27086_14_start.bind (run row27086Orientation.signs 13 0xa25332102150502164ba63a8a986a0b4a573a0436052b0419041) = box27086_14_gram0_run0 :=
  box27086_14_gram0_run0_eq

private def box27086_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_14_gram0_run0 0 0 0 6 (125248379162900) false).map Grid.toRows)
private def box27086_14_gram0_left : Option (Grid 12) := box27086_14_gram0_leftRows.map Grid.ofRows
private theorem box27086_14_gram0_left_eq : splitChild? row27086Orientation.signs box27086_14_gram0_run0 0 0 0 6 (125248379162900) false = box27086_14_gram0_left := by decide +kernel

private def box27086_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_14_gram0_run0 0 0 0 6 (125248379162900) true).map Grid.toRows)
private def box27086_14_gram0_right : Option (Grid 12) := box27086_14_gram0_rightRows.map Grid.ofRows
private theorem box27086_14_gram0_right_eq : splitChild? row27086Orientation.signs box27086_14_gram0_run0 0 0 0 6 (125248379162900) true = box27086_14_gram0_right := by decide +kernel

private def box27086_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_14_gram0_left.bind (run row27086Orientation.signs 2 0xa0629062))).map Grid.toRows)
private def box27086_14_gram1_run0 : Option (Grid 12) := box27086_14_gram1_run0Rows.map Grid.ofRows
private theorem box27086_14_gram1_run0_eq : (box27086_14_gram0_left.bind (run row27086Orientation.signs 2 0xa0629062)) = box27086_14_gram1_run0 := by decide +kernel

private theorem box27086_14_gram1_run : box27086_14_gram0_left.bind (run row27086Orientation.signs 2 0xa0629062) = box27086_14_gram1_run0 :=
  box27086_14_gram1_run0_eq

private def box27086_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_14_gram1_run0 0 0 4 6 (-133202044065257) false).map Grid.toRows)
private def box27086_14_gram1_left : Option (Grid 12) := box27086_14_gram1_leftRows.map Grid.ofRows
private theorem box27086_14_gram1_left_eq : splitChild? row27086Orientation.signs box27086_14_gram1_run0 0 0 4 6 (-133202044065257) false = box27086_14_gram1_left := by decide +kernel

private def box27086_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_14_gram1_run0 0 0 4 6 (-133202044065257) true).map Grid.toRows)
private def box27086_14_gram1_right : Option (Grid 12) := box27086_14_gram1_rightRows.map Grid.ofRows
private theorem box27086_14_gram1_right_eq : splitChild? row27086Orientation.signs box27086_14_gram1_run0 0 0 4 6 (-133202044065257) true = box27086_14_gram1_right := by decide +kernel

private def box27086_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_14_gram1_left.bind (run row27086Orientation.signs 32 0x3210324021404230321042a6324164a0a240214042a6a062423164a0a2902140321042a660a4a062423164a0a2902190a94090b642a6b0a460a4a06260a4a06260a4))).map Grid.toRows)
private def box27086_14_gram2_run0 : Option (Grid 12) := box27086_14_gram2_run0Rows.map Grid.ofRows
private theorem box27086_14_gram2_run0_eq : (box27086_14_gram1_left.bind (run row27086Orientation.signs 32 0x3210324021404230321042a6324164a0a240214042a6a062423164a0a2902140321042a660a4a062423164a0a2902190a94090b642a6b0a460a4a06260a4a06260a4)) = box27086_14_gram2_run0 := by decide +kernel

private def box27086_14_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_14_gram2_run0.bind (run row27086Orientation.signs 1 0x3210))).map Grid.toRows)
private def box27086_14_gram2_run32 : Option (Grid 12) := box27086_14_gram2_run32Rows.map Grid.ofRows
private theorem box27086_14_gram2_run32_eq : (box27086_14_gram2_run0.bind (run row27086Orientation.signs 1 0x3210)) = box27086_14_gram2_run32 := by decide +kernel

private theorem box27086_14_gram2_run : box27086_14_gram1_left.bind (run row27086Orientation.signs 33 0x3210324021404230321042a6324164a0a240214042a6a062423164a0a2902140321042a660a4a062423164a0a2902190a94090b642a6b0a460a4a06260a4a06260a4) = box27086_14_gram2_run32 :=
  run_from_eq row27086Orientation.signs 32 1 0x3210324021404230321042a6324164a0a240214042a6a062423164a0a2902140321042a660a4a062423164a0a2902190a94090b642a6b0a460a4a06260a4a06260a4 box27086_14_gram2_run0_eq (box27086_14_gram2_run32_eq)

def box27086_14_gram2 : Tree 12 := .close 33 0x3210324021404230321042a6324164a0a240214042a6a062423164a0a2902140321042a660a4a062423164a0a2902190a94090b642a6b0a460a4a06260a4a06260a4
private theorem box27086_14_gram2_checked : box27086_14_gram2.checkToFrom row27086Orientation.signs (fun _ => false) box27086_14_gram1_left = true :=
  Tree.checkToFrom_close_eq box27086_14_gram2_run (by decide +kernel)

private def box27086_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_14_gram1_right.bind (run row27086Orientation.signs 14 0x806480a38493a09284916490a9409340931064ba90a6ba9690a4a964))).map Grid.toRows)
private def box27086_14_gram3_run0 : Option (Grid 12) := box27086_14_gram3_run0Rows.map Grid.ofRows
private theorem box27086_14_gram3_run0_eq : (box27086_14_gram1_right.bind (run row27086Orientation.signs 14 0x806480a38493a09284916490a9409340931064ba90a6ba9690a4a964)) = box27086_14_gram3_run0 := by decide +kernel

private theorem box27086_14_gram3_run : box27086_14_gram1_right.bind (run row27086Orientation.signs 14 0x806480a38493a09284916490a9409340931064ba90a6ba9690a4a964) = box27086_14_gram3_run0 :=
  box27086_14_gram3_run0_eq

def box27086_14_gram3 : Tree 12 := .close 14 0x806480a38493a09284916490a9409340931064ba90a6ba9690a4a964
private theorem box27086_14_gram3_checked : box27086_14_gram3.checkToFrom row27086Orientation.signs (fun _ => false) box27086_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box27086_14_gram3_run (by decide +kernel)

def box27086_14_gram1 : Tree 12 := .split 2 0xa0629062 4 6 (-133202044065257) box27086_14_gram2 box27086_14_gram3
private theorem box27086_14_gram1_checked : box27086_14_gram1.checkToFrom row27086Orientation.signs (fun _ => false) box27086_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box27086_14_gram1_run box27086_14_gram1_left_eq box27086_14_gram1_right_eq box27086_14_gram2_checked box27086_14_gram3_checked

private theorem box27086_14_gram4_run : box27086_14_gram0_right.bind (run row27086Orientation.signs 0 0x0) = box27086_14_gram0_right :=
  run_from_zero row27086Orientation.signs 0 box27086_14_gram0_right

private def box27086_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_14_gram0_right 0 0 4 6 (-133202044065257) false).map Grid.toRows)
private def box27086_14_gram4_left : Option (Grid 12) := box27086_14_gram4_leftRows.map Grid.ofRows
private theorem box27086_14_gram4_left_eq : splitChild? row27086Orientation.signs box27086_14_gram0_right 0 0 4 6 (-133202044065257) false = box27086_14_gram4_left := by decide +kernel

private def box27086_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_14_gram0_right 0 0 4 6 (-133202044065257) true).map Grid.toRows)
private def box27086_14_gram4_right : Option (Grid 12) := box27086_14_gram4_rightRows.map Grid.ofRows
private theorem box27086_14_gram4_right_eq : splitChild? row27086Orientation.signs box27086_14_gram0_right 0 0 4 6 (-133202044065257) true = box27086_14_gram4_right := by decide +kernel

private theorem box27086_14_gram5_run : box27086_14_gram4_left.bind (run row27086Orientation.signs 0 0x0) = box27086_14_gram4_left :=
  run_from_zero row27086Orientation.signs 0 box27086_14_gram4_left

private def box27086_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_14_gram4_left 0 0 0 6 (167288900452703) false).map Grid.toRows)
private def box27086_14_gram5_left : Option (Grid 12) := box27086_14_gram5_leftRows.map Grid.ofRows
private theorem box27086_14_gram5_left_eq : splitChild? row27086Orientation.signs box27086_14_gram4_left 0 0 0 6 (167288900452703) false = box27086_14_gram5_left := by decide +kernel

private def box27086_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_14_gram4_left 0 0 0 6 (167288900452703) true).map Grid.toRows)
private def box27086_14_gram5_right : Option (Grid 12) := box27086_14_gram5_rightRows.map Grid.ofRows
private theorem box27086_14_gram5_right_eq : splitChild? row27086Orientation.signs box27086_14_gram4_left 0 0 0 6 (167288900452703) true = box27086_14_gram5_right := by decide +kernel

private def box27086_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_14_gram5_left.bind (run row27086Orientation.signs 28 0x90b642a6b0a4a062a2902190a94090b6b0a4a062a290a94090b6b0a4a062a290a94090b6b0a4a062a253a53032105021219090b6b0a4a062))).map Grid.toRows)
private def box27086_14_gram6_run0 : Option (Grid 12) := box27086_14_gram6_run0Rows.map Grid.ofRows
private theorem box27086_14_gram6_run0_eq : (box27086_14_gram5_left.bind (run row27086Orientation.signs 28 0x90b642a6b0a4a062a2902190a94090b6b0a4a062a290a94090b6b0a4a062a290a94090b6b0a4a062a253a53032105021219090b6b0a4a062)) = box27086_14_gram6_run0 := by decide +kernel

private theorem box27086_14_gram6_run : box27086_14_gram5_left.bind (run row27086Orientation.signs 28 0x90b642a6b0a4a062a2902190a94090b6b0a4a062a290a94090b6b0a4a062a290a94090b6b0a4a062a253a53032105021219090b6b0a4a062) = box27086_14_gram6_run0 :=
  box27086_14_gram6_run0_eq

private def box27086_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_14_gram6_run0 0 0 4 6 (-171265732903882) false).map Grid.toRows)
private def box27086_14_gram6_left : Option (Grid 12) := box27086_14_gram6_leftRows.map Grid.ofRows
private theorem box27086_14_gram6_left_eq : splitChild? row27086Orientation.signs box27086_14_gram6_run0 0 0 4 6 (-171265732903882) false = box27086_14_gram6_left := by decide +kernel

private def box27086_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_14_gram6_run0 0 0 4 6 (-171265732903882) true).map Grid.toRows)
private def box27086_14_gram6_right : Option (Grid 12) := box27086_14_gram6_rightRows.map Grid.ofRows
private theorem box27086_14_gram6_right_eq : splitChild? row27086Orientation.signs box27086_14_gram6_run0 0 0 4 6 (-171265732903882) true = box27086_14_gram6_right := by decide +kernel

private def box27086_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_14_gram6_left.bind (run row27086Orientation.signs 17 0x312032404230321042a6a2b4329442319321214042a64231a2902190b260a9403210))).map Grid.toRows)
private def box27086_14_gram7_run0 : Option (Grid 12) := box27086_14_gram7_run0Rows.map Grid.ofRows
private theorem box27086_14_gram7_run0_eq : (box27086_14_gram6_left.bind (run row27086Orientation.signs 17 0x312032404230321042a6a2b4329442319321214042a64231a2902190b260a9403210)) = box27086_14_gram7_run0 := by decide +kernel

private theorem box27086_14_gram7_run : box27086_14_gram6_left.bind (run row27086Orientation.signs 17 0x312032404230321042a6a2b4329442319321214042a64231a2902190b260a9403210) = box27086_14_gram7_run0 :=
  box27086_14_gram7_run0_eq

def box27086_14_gram7 : Tree 12 := .close 17 0x312032404230321042a6a2b4329442319321214042a64231a2902190b260a9403210
private theorem box27086_14_gram7_checked : box27086_14_gram7.checkToFrom row27086Orientation.signs (fun _ => false) box27086_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box27086_14_gram7_run (by decide +kernel)

private def box27086_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_14_gram6_right.bind (run row27086Orientation.signs 6 0x423032103241214042a64231))).map Grid.toRows)
private def box27086_14_gram8_run0 : Option (Grid 12) := box27086_14_gram8_run0Rows.map Grid.ofRows
private theorem box27086_14_gram8_run0_eq : (box27086_14_gram6_right.bind (run row27086Orientation.signs 6 0x423032103241214042a64231)) = box27086_14_gram8_run0 := by decide +kernel

private theorem box27086_14_gram8_run : box27086_14_gram6_right.bind (run row27086Orientation.signs 6 0x423032103241214042a64231) = box27086_14_gram8_run0 :=
  box27086_14_gram8_run0_eq

def box27086_14_gram8 : Tree 12 := .close 6 0x423032103241214042a64231
private theorem box27086_14_gram8_checked : box27086_14_gram8.checkToFrom row27086Orientation.signs (fun _ => false) box27086_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box27086_14_gram8_run (by decide +kernel)

def box27086_14_gram6 : Tree 12 := .split 28 0x90b642a6b0a4a062a2902190a94090b6b0a4a062a290a94090b6b0a4a062a290a94090b6b0a4a062a253a53032105021219090b6b0a4a062 4 6 (-171265732903882) box27086_14_gram7 box27086_14_gram8
private theorem box27086_14_gram6_checked : box27086_14_gram6.checkToFrom row27086Orientation.signs (fun _ => false) box27086_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box27086_14_gram6_run box27086_14_gram6_left_eq box27086_14_gram6_right_eq box27086_14_gram7_checked box27086_14_gram8_checked

private def box27086_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_14_gram5_right.bind (run row27086Orientation.signs 6 0x4231321042a6216061406120))).map Grid.toRows)
private def box27086_14_gram9_run0 : Option (Grid 12) := box27086_14_gram9_run0Rows.map Grid.ofRows
private theorem box27086_14_gram9_run0_eq : (box27086_14_gram5_right.bind (run row27086Orientation.signs 6 0x4231321042a6216061406120)) = box27086_14_gram9_run0 := by decide +kernel

private theorem box27086_14_gram9_run : box27086_14_gram5_right.bind (run row27086Orientation.signs 6 0x4231321042a6216061406120) = box27086_14_gram9_run0 :=
  box27086_14_gram9_run0_eq

private def box27086_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_14_gram9_run0 0 0 4 6 (-166972516578648) false).map Grid.toRows)
private def box27086_14_gram9_left : Option (Grid 12) := box27086_14_gram9_leftRows.map Grid.ofRows
private theorem box27086_14_gram9_left_eq : splitChild? row27086Orientation.signs box27086_14_gram9_run0 0 0 4 6 (-166972516578648) false = box27086_14_gram9_left := by decide +kernel

private def box27086_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_14_gram9_run0 0 0 4 6 (-166972516578648) true).map Grid.toRows)
private def box27086_14_gram9_right : Option (Grid 12) := box27086_14_gram9_rightRows.map Grid.ofRows
private theorem box27086_14_gram9_right_eq : splitChild? row27086Orientation.signs box27086_14_gram9_run0 0 0 4 6 (-166972516578648) true = box27086_14_gram9_right := by decide +kernel

private def box27086_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_14_gram9_left.bind (run row27086Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27086_14_gram10_run0 : Option (Grid 12) := box27086_14_gram10_run0Rows.map Grid.ofRows
private theorem box27086_14_gram10_run0_eq : (box27086_14_gram9_left.bind (run row27086Orientation.signs 1 0x6041)) = box27086_14_gram10_run0 := by decide +kernel

private theorem box27086_14_gram10_run : box27086_14_gram9_left.bind (run row27086Orientation.signs 1 0x6041) = box27086_14_gram10_run0 :=
  box27086_14_gram10_run0_eq

def box27086_14_gram10 : Tree 12 := .close 1 0x6041
private theorem box27086_14_gram10_checked : box27086_14_gram10.checkToFrom row27086Orientation.signs (fun _ => false) box27086_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box27086_14_gram10_run (by decide +kernel)

private def box27086_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_14_gram9_right.bind (run row27086Orientation.signs 11 0x32404230321042a6a294329442319321214042a6a964))).map Grid.toRows)
private def box27086_14_gram11_run0 : Option (Grid 12) := box27086_14_gram11_run0Rows.map Grid.ofRows
private theorem box27086_14_gram11_run0_eq : (box27086_14_gram9_right.bind (run row27086Orientation.signs 11 0x32404230321042a6a294329442319321214042a6a964)) = box27086_14_gram11_run0 := by decide +kernel

private theorem box27086_14_gram11_run : box27086_14_gram9_right.bind (run row27086Orientation.signs 11 0x32404230321042a6a294329442319321214042a6a964) = box27086_14_gram11_run0 :=
  box27086_14_gram11_run0_eq

def box27086_14_gram11 : Tree 12 := .close 11 0x32404230321042a6a294329442319321214042a6a964
private theorem box27086_14_gram11_checked : box27086_14_gram11.checkToFrom row27086Orientation.signs (fun _ => false) box27086_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box27086_14_gram11_run (by decide +kernel)

def box27086_14_gram9 : Tree 12 := .split 6 0x4231321042a6216061406120 4 6 (-166972516578648) box27086_14_gram10 box27086_14_gram11
private theorem box27086_14_gram9_checked : box27086_14_gram9.checkToFrom row27086Orientation.signs (fun _ => false) box27086_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box27086_14_gram9_run box27086_14_gram9_left_eq box27086_14_gram9_right_eq box27086_14_gram10_checked box27086_14_gram11_checked

def box27086_14_gram5 : Tree 12 := .split 0 0x0 0 6 (167288900452703) box27086_14_gram6 box27086_14_gram9
private theorem box27086_14_gram5_checked : box27086_14_gram5.checkToFrom row27086Orientation.signs (fun _ => false) box27086_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box27086_14_gram5_run box27086_14_gram5_left_eq box27086_14_gram5_right_eq box27086_14_gram6_checked box27086_14_gram9_checked

private def box27086_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_14_gram4_right.bind (run row27086Orientation.signs 6 0x4231429764ba97a8ba96a964))).map Grid.toRows)
private def box27086_14_gram12_run0 : Option (Grid 12) := box27086_14_gram12_run0Rows.map Grid.ofRows
private theorem box27086_14_gram12_run0_eq : (box27086_14_gram4_right.bind (run row27086Orientation.signs 6 0x4231429764ba97a8ba96a964)) = box27086_14_gram12_run0 := by decide +kernel

private theorem box27086_14_gram12_run : box27086_14_gram4_right.bind (run row27086Orientation.signs 6 0x4231429764ba97a8ba96a964) = box27086_14_gram12_run0 :=
  box27086_14_gram12_run0_eq

private def box27086_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_14_gram12_run0 0 0 0 6 (167288900452703) false).map Grid.toRows)
private def box27086_14_gram12_left : Option (Grid 12) := box27086_14_gram12_leftRows.map Grid.ofRows
private theorem box27086_14_gram12_left_eq : splitChild? row27086Orientation.signs box27086_14_gram12_run0 0 0 0 6 (167288900452703) false = box27086_14_gram12_left := by decide +kernel

private def box27086_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_14_gram12_run0 0 0 0 6 (167288900452703) true).map Grid.toRows)
private def box27086_14_gram12_right : Option (Grid 12) := box27086_14_gram12_rightRows.map Grid.ofRows
private theorem box27086_14_gram12_right_eq : splitChild? row27086Orientation.signs box27086_14_gram12_run0 0 0 0 6 (167288900452703) true = box27086_14_gram12_right := by decide +kernel

private def box27086_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_14_gram12_left.bind (run row27086Orientation.signs 12 0x649064a990a4a062a290a94090b6b096a096b0a490a4a062))).map Grid.toRows)
private def box27086_14_gram13_run0 : Option (Grid 12) := box27086_14_gram13_run0Rows.map Grid.ofRows
private theorem box27086_14_gram13_run0_eq : (box27086_14_gram12_left.bind (run row27086Orientation.signs 12 0x649064a990a4a062a290a94090b6b096a096b0a490a4a062)) = box27086_14_gram13_run0 := by decide +kernel

private theorem box27086_14_gram13_run : box27086_14_gram12_left.bind (run row27086Orientation.signs 12 0x649064a990a4a062a290a94090b6b096a096b0a490a4a062) = box27086_14_gram13_run0 :=
  box27086_14_gram13_run0_eq

def box27086_14_gram13 : Tree 12 := .close 12 0x649064a990a4a062a290a94090b6b096a096b0a490a4a062
private theorem box27086_14_gram13_checked : box27086_14_gram13.checkToFrom row27086Orientation.signs (fun _ => false) box27086_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box27086_14_gram13_run (by decide +kernel)

private theorem box27086_14_gram14_run : box27086_14_gram12_right.bind (run row27086Orientation.signs 0 0x0) = box27086_14_gram12_right :=
  run_from_zero row27086Orientation.signs 0 box27086_14_gram12_right

private def box27086_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_14_gram12_right 0 0 4 6 (-98811325316184) false).map Grid.toRows)
private def box27086_14_gram14_left : Option (Grid 12) := box27086_14_gram14_leftRows.map Grid.ofRows
private theorem box27086_14_gram14_left_eq : splitChild? row27086Orientation.signs box27086_14_gram12_right 0 0 4 6 (-98811325316184) false = box27086_14_gram14_left := by decide +kernel

private def box27086_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_14_gram12_right 0 0 4 6 (-98811325316184) true).map Grid.toRows)
private def box27086_14_gram14_right : Option (Grid 12) := box27086_14_gram14_rightRows.map Grid.ofRows
private theorem box27086_14_gram14_right_eq : splitChild? row27086Orientation.signs box27086_14_gram12_right 0 0 4 6 (-98811325316184) true = box27086_14_gram14_right := by decide +kernel

private def box27086_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_14_gram14_left.bind (run row27086Orientation.signs 16 0x32404230321042a6a294329442312140213042a632a6a39493a8a297a9646340))).map Grid.toRows)
private def box27086_14_gram15_run0 : Option (Grid 12) := box27086_14_gram15_run0Rows.map Grid.ofRows
private theorem box27086_14_gram15_run0_eq : (box27086_14_gram14_left.bind (run row27086Orientation.signs 16 0x32404230321042a6a294329442312140213042a632a6a39493a8a297a9646340)) = box27086_14_gram15_run0 := by decide +kernel

private theorem box27086_14_gram15_run : box27086_14_gram14_left.bind (run row27086Orientation.signs 16 0x32404230321042a6a294329442312140213042a632a6a39493a8a297a9646340) = box27086_14_gram15_run0 :=
  box27086_14_gram15_run0_eq

def box27086_14_gram15 : Tree 12 := .close 16 0x32404230321042a6a294329442312140213042a632a6a39493a8a297a9646340
private theorem box27086_14_gram15_checked : box27086_14_gram15.checkToFrom row27086Orientation.signs (fun _ => false) box27086_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box27086_14_gram15_run (by decide +kernel)

private def box27086_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_14_gram14_right.bind (run row27086Orientation.signs 2 0xa097a964))).map Grid.toRows)
private def box27086_14_gram16_run0 : Option (Grid 12) := box27086_14_gram16_run0Rows.map Grid.ofRows
private theorem box27086_14_gram16_run0_eq : (box27086_14_gram14_right.bind (run row27086Orientation.signs 2 0xa097a964)) = box27086_14_gram16_run0 := by decide +kernel

private theorem box27086_14_gram16_run : box27086_14_gram14_right.bind (run row27086Orientation.signs 2 0xa097a964) = box27086_14_gram16_run0 :=
  box27086_14_gram16_run0_eq

def box27086_14_gram16 : Tree 12 := .close 2 0xa097a964
private theorem box27086_14_gram16_checked : box27086_14_gram16.checkToFrom row27086Orientation.signs (fun _ => false) box27086_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box27086_14_gram16_run (by decide +kernel)

def box27086_14_gram14 : Tree 12 := .split 0 0x0 4 6 (-98811325316184) box27086_14_gram15 box27086_14_gram16
private theorem box27086_14_gram14_checked : box27086_14_gram14.checkToFrom row27086Orientation.signs (fun _ => false) box27086_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box27086_14_gram14_run box27086_14_gram14_left_eq box27086_14_gram14_right_eq box27086_14_gram15_checked box27086_14_gram16_checked

def box27086_14_gram12 : Tree 12 := .split 6 0x4231429764ba97a8ba96a964 0 6 (167288900452703) box27086_14_gram13 box27086_14_gram14
private theorem box27086_14_gram12_checked : box27086_14_gram12.checkToFrom row27086Orientation.signs (fun _ => false) box27086_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box27086_14_gram12_run box27086_14_gram12_left_eq box27086_14_gram12_right_eq box27086_14_gram13_checked box27086_14_gram14_checked

def box27086_14_gram4 : Tree 12 := .split 0 0x0 4 6 (-133202044065257) box27086_14_gram5 box27086_14_gram12
private theorem box27086_14_gram4_checked : box27086_14_gram4.checkToFrom row27086Orientation.signs (fun _ => false) box27086_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box27086_14_gram4_run box27086_14_gram4_left_eq box27086_14_gram4_right_eq box27086_14_gram5_checked box27086_14_gram12_checked

def box27086_14_gram0 : Tree 12 := .split 13 0xa25332102150502164ba63a8a986a0b4a573a0436052b0419041 0 6 (125248379162900) box27086_14_gram1 box27086_14_gram4
private theorem box27086_14_gram0_checked : box27086_14_gram0.checkToFrom row27086Orientation.signs (fun _ => false) box27086_14_start = true :=
  Tree.checkToFrom_split_eq box27086_14_gram0_run box27086_14_gram0_left_eq box27086_14_gram0_right_eq box27086_14_gram1_checked box27086_14_gram4_checked

def box27086_14 : CoherenceTree 12 := .box box27086_14_gram0

theorem box27086_14_checked : box27086_14.withAngles row27086Pattern row27086Orientation.signs row27086Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27086Pattern) (s := row27086Orientation.signs) (cuts := row27086Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27086_14_gram0)
    box27086_14_start_eq box27086_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
