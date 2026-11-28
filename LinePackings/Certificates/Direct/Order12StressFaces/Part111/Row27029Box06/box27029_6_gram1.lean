module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box06.Bounds

/-! # Gram checks for row 27029 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram0_left.bind (run row27029Orientation.signs 1 0xa1b5))).map Grid.toRows)
private def box27029_6_gram1_run0 : Option (Grid 12) := box27029_6_gram1_run0Rows.map Grid.ofRows
private theorem box27029_6_gram1_run0_eq : (box27029_6_gram0_left.bind (run row27029Orientation.signs 1 0xa1b5)) = box27029_6_gram1_run0 := by decide +kernel

private theorem box27029_6_gram1_run : box27029_6_gram0_left.bind (run row27029Orientation.signs 1 0xa1b5) = box27029_6_gram1_run0 :=
  box27029_6_gram1_run0_eq

private def box27029_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram1_run0 0 0 3 11 (-99960511574776) false).map Grid.toRows)
private def box27029_6_gram1_left : Option (Grid 12) := box27029_6_gram1_leftRows.map Grid.ofRows
private theorem box27029_6_gram1_left_eq : splitChild? row27029Orientation.signs box27029_6_gram1_run0 0 0 3 11 (-99960511574776) false = box27029_6_gram1_left := by decide +kernel

private def box27029_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram1_run0 0 0 3 11 (-99960511574776) true).map Grid.toRows)
private def box27029_6_gram1_right : Option (Grid 12) := box27029_6_gram1_rightRows.map Grid.ofRows
private theorem box27029_6_gram1_right_eq : splitChild? row27029Orientation.signs box27029_6_gram1_run0 0 0 3 11 (-99960511574776) true = box27029_6_gram1_right := by decide +kernel

private def box27029_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram1_left.bind (run row27029Orientation.signs 1 0xb483))).map Grid.toRows)
private def box27029_6_gram2_run0 : Option (Grid 12) := box27029_6_gram2_run0Rows.map Grid.ofRows
private theorem box27029_6_gram2_run0_eq : (box27029_6_gram1_left.bind (run row27029Orientation.signs 1 0xb483)) = box27029_6_gram2_run0 := by decide +kernel

private theorem box27029_6_gram2_run : box27029_6_gram1_left.bind (run row27029Orientation.signs 1 0xb483) = box27029_6_gram2_run0 :=
  box27029_6_gram2_run0_eq

private def box27029_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram2_run0 0 0 1 11 (73109067138389) false).map Grid.toRows)
private def box27029_6_gram2_left : Option (Grid 12) := box27029_6_gram2_leftRows.map Grid.ofRows
private theorem box27029_6_gram2_left_eq : splitChild? row27029Orientation.signs box27029_6_gram2_run0 0 0 1 11 (73109067138389) false = box27029_6_gram2_left := by decide +kernel

private def box27029_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram2_run0 0 0 1 11 (73109067138389) true).map Grid.toRows)
private def box27029_6_gram2_right : Option (Grid 12) := box27029_6_gram2_rightRows.map Grid.ofRows
private theorem box27029_6_gram2_right_eq : splitChild? row27029Orientation.signs box27029_6_gram2_run0 0 0 1 11 (73109067138389) true = box27029_6_gram2_right := by decide +kernel

private def box27029_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram2_left.bind (run row27029Orientation.signs 11 0xa741a43174317410a3b873b8a1b771b5ba75b781b751))).map Grid.toRows)
private def box27029_6_gram3_run0 : Option (Grid 12) := box27029_6_gram3_run0Rows.map Grid.ofRows
private theorem box27029_6_gram3_run0_eq : (box27029_6_gram2_left.bind (run row27029Orientation.signs 11 0xa741a43174317410a3b873b8a1b771b5ba75b781b751)) = box27029_6_gram3_run0 := by decide +kernel

private theorem box27029_6_gram3_run : box27029_6_gram2_left.bind (run row27029Orientation.signs 11 0xa741a43174317410a3b873b8a1b771b5ba75b781b751) = box27029_6_gram3_run0 :=
  box27029_6_gram3_run0_eq

def box27029_6_gram3 : Tree 12 := .close 11 0xa741a43174317410a3b873b8a1b771b5ba75b781b751
private theorem box27029_6_gram3_checked : box27029_6_gram3.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box27029_6_gram3_run (by decide +kernel)

private theorem box27029_6_gram4_run : box27029_6_gram2_right.bind (run row27029Orientation.signs 0 0x0) = box27029_6_gram2_right :=
  run_from_zero row27029Orientation.signs 0 box27029_6_gram2_right

private def box27029_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram2_right 0 0 3 11 (-139908713319175) false).map Grid.toRows)
private def box27029_6_gram4_left : Option (Grid 12) := box27029_6_gram4_leftRows.map Grid.ofRows
private theorem box27029_6_gram4_left_eq : splitChild? row27029Orientation.signs box27029_6_gram2_right 0 0 3 11 (-139908713319175) false = box27029_6_gram4_left := by decide +kernel

private def box27029_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram2_right 0 0 3 11 (-139908713319175) true).map Grid.toRows)
private def box27029_6_gram4_right : Option (Grid 12) := box27029_6_gram4_rightRows.map Grid.ofRows
private theorem box27029_6_gram4_right_eq : splitChild? row27029Orientation.signs box27029_6_gram2_right 0 0 3 11 (-139908713319175) true = box27029_6_gram4_right := by decide +kernel

private def box27029_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram4_left.bind (run row27029Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27029_6_gram5_run0 : Option (Grid 12) := box27029_6_gram5_run0Rows.map Grid.ofRows
private theorem box27029_6_gram5_run0_eq : (box27029_6_gram4_left.bind (run row27029Orientation.signs 1 0xb031)) = box27029_6_gram5_run0 := by decide +kernel

private theorem box27029_6_gram5_run : box27029_6_gram4_left.bind (run row27029Orientation.signs 1 0xb031) = box27029_6_gram5_run0 :=
  box27029_6_gram5_run0_eq

def box27029_6_gram5 : Tree 12 := .close 1 0xb031
private theorem box27029_6_gram5_checked : box27029_6_gram5.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box27029_6_gram5_run (by decide +kernel)

private def box27029_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram4_right.bind (run row27029Orientation.signs 8 0xb4a0a051b041a153a053a3b8b043b431))).map Grid.toRows)
private def box27029_6_gram6_run0 : Option (Grid 12) := box27029_6_gram6_run0Rows.map Grid.ofRows
private theorem box27029_6_gram6_run0_eq : (box27029_6_gram4_right.bind (run row27029Orientation.signs 8 0xb4a0a051b041a153a053a3b8b043b431)) = box27029_6_gram6_run0 := by decide +kernel

private theorem box27029_6_gram6_run : box27029_6_gram4_right.bind (run row27029Orientation.signs 8 0xb4a0a051b041a153a053a3b8b043b431) = box27029_6_gram6_run0 :=
  box27029_6_gram6_run0_eq

private def box27029_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram6_run0 0 0 1 11 (95319878363164) false).map Grid.toRows)
private def box27029_6_gram6_left : Option (Grid 12) := box27029_6_gram6_leftRows.map Grid.ofRows
private theorem box27029_6_gram6_left_eq : splitChild? row27029Orientation.signs box27029_6_gram6_run0 0 0 1 11 (95319878363164) false = box27029_6_gram6_left := by decide +kernel

private def box27029_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram6_run0 0 0 1 11 (95319878363164) true).map Grid.toRows)
private def box27029_6_gram6_right : Option (Grid 12) := box27029_6_gram6_rightRows.map Grid.ofRows
private theorem box27029_6_gram6_right_eq : splitChild? row27029Orientation.signs box27029_6_gram6_run0 0 0 1 11 (95319878363164) true = box27029_6_gram6_right := by decide +kernel

private def box27029_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram6_left.bind (run row27029Orientation.signs 11 0xa341a431a143a341a4b8a3b8a1b8ba7584b3b781b751))).map Grid.toRows)
private def box27029_6_gram7_run0 : Option (Grid 12) := box27029_6_gram7_run0Rows.map Grid.ofRows
private theorem box27029_6_gram7_run0_eq : (box27029_6_gram6_left.bind (run row27029Orientation.signs 11 0xa341a431a143a341a4b8a3b8a1b8ba7584b3b781b751)) = box27029_6_gram7_run0 := by decide +kernel

private theorem box27029_6_gram7_run : box27029_6_gram6_left.bind (run row27029Orientation.signs 11 0xa341a431a143a341a4b8a3b8a1b8ba7584b3b781b751) = box27029_6_gram7_run0 :=
  box27029_6_gram7_run0_eq

def box27029_6_gram7 : Tree 12 := .close 11 0xa341a431a143a341a4b8a3b8a1b8ba7584b3b781b751
private theorem box27029_6_gram7_checked : box27029_6_gram7.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box27029_6_gram7_run (by decide +kernel)

private def box27029_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram6_right.bind (run row27029Orientation.signs 7 0xa143a341a4b0a0b1b041b431b031))).map Grid.toRows)
private def box27029_6_gram8_run0 : Option (Grid 12) := box27029_6_gram8_run0Rows.map Grid.ofRows
private theorem box27029_6_gram8_run0_eq : (box27029_6_gram6_right.bind (run row27029Orientation.signs 7 0xa143a341a4b0a0b1b041b431b031)) = box27029_6_gram8_run0 := by decide +kernel

private theorem box27029_6_gram8_run : box27029_6_gram6_right.bind (run row27029Orientation.signs 7 0xa143a341a4b0a0b1b041b431b031) = box27029_6_gram8_run0 :=
  box27029_6_gram8_run0_eq

def box27029_6_gram8 : Tree 12 := .close 7 0xa143a341a4b0a0b1b041b431b031
private theorem box27029_6_gram8_checked : box27029_6_gram8.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box27029_6_gram8_run (by decide +kernel)

def box27029_6_gram6 : Tree 12 := .split 8 0xb4a0a051b041a153a053a3b8b043b431 1 11 (95319878363164) box27029_6_gram7 box27029_6_gram8
private theorem box27029_6_gram6_checked : box27029_6_gram6.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box27029_6_gram6_run box27029_6_gram6_left_eq box27029_6_gram6_right_eq box27029_6_gram7_checked box27029_6_gram8_checked

def box27029_6_gram4 : Tree 12 := .split 0 0x0 3 11 (-139908713319175) box27029_6_gram5 box27029_6_gram6
private theorem box27029_6_gram4_checked : box27029_6_gram4.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box27029_6_gram4_run box27029_6_gram4_left_eq box27029_6_gram4_right_eq box27029_6_gram5_checked box27029_6_gram6_checked

def box27029_6_gram2 : Tree 12 := .split 1 0xb483 1 11 (73109067138389) box27029_6_gram3 box27029_6_gram4
private theorem box27029_6_gram2_checked : box27029_6_gram2.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box27029_6_gram2_run box27029_6_gram2_left_eq box27029_6_gram2_right_eq box27029_6_gram3_checked box27029_6_gram4_checked

private theorem box27029_6_gram9_run : box27029_6_gram1_right.bind (run row27029Orientation.signs 0 0x0) = box27029_6_gram1_right :=
  run_from_zero row27029Orientation.signs 0 box27029_6_gram1_right

private def box27029_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram1_right 0 0 1 11 (73109067138389) false).map Grid.toRows)
private def box27029_6_gram9_left : Option (Grid 12) := box27029_6_gram9_leftRows.map Grid.ofRows
private theorem box27029_6_gram9_left_eq : splitChild? row27029Orientation.signs box27029_6_gram1_right 0 0 1 11 (73109067138389) false = box27029_6_gram9_left := by decide +kernel

private def box27029_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram1_right 0 0 1 11 (73109067138389) true).map Grid.toRows)
private def box27029_6_gram9_right : Option (Grid 12) := box27029_6_gram9_rightRows.map Grid.ofRows
private theorem box27029_6_gram9_right_eq : splitChild? row27029Orientation.signs box27029_6_gram1_right 0 0 1 11 (73109067138389) true = box27029_6_gram9_right := by decide +kernel

private def box27029_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram9_left.bind (run row27029Orientation.signs 32 0xb210b0a8b296925421b3b9a395a380a3428392534253a3b153b132b1a0b184a154a1b3818271b0519341a04150412130a8b781b791a5ba75a17532b154a1b271b751a4514210321095baa1b571b521b5ba75b175b781b751))).map Grid.toRows)
private def box27029_6_gram10_run0 : Option (Grid 12) := box27029_6_gram10_run0Rows.map Grid.ofRows
private theorem box27029_6_gram10_run0_eq : (box27029_6_gram9_left.bind (run row27029Orientation.signs 32 0xb210b0a8b296925421b3b9a395a380a3428392534253a3b153b132b1a0b184a154a1b3818271b0519341a04150412130a8b781b791a5ba75a17532b154a1b271b751a4514210321095baa1b571b521b5ba75b175b781b751)) = box27029_6_gram10_run0 := by decide +kernel

private def box27029_6_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram10_run0.bind (run row27029Orientation.signs 12 0xb210b0a8b296925421b3b9a395a380a3428392534253a3b1))).map Grid.toRows)
private def box27029_6_gram10_run32 : Option (Grid 12) := box27029_6_gram10_run32Rows.map Grid.ofRows
private theorem box27029_6_gram10_run32_eq : (box27029_6_gram10_run0.bind (run row27029Orientation.signs 12 0xb210b0a8b296925421b3b9a395a380a3428392534253a3b1)) = box27029_6_gram10_run32 := by decide +kernel

private theorem box27029_6_gram10_run : box27029_6_gram9_left.bind (run row27029Orientation.signs 44 0xb210b0a8b296925421b3b9a395a380a3428392534253a3b153b132b1a0b184a154a1b3818271b0519341a04150412130a8b781b791a5ba75a17532b154a1b271b751a4514210321095baa1b571b521b5ba75b175b781b751) = box27029_6_gram10_run32 :=
  run_from_eq row27029Orientation.signs 32 12 0xb210b0a8b296925421b3b9a395a380a3428392534253a3b153b132b1a0b184a154a1b3818271b0519341a04150412130a8b781b791a5ba75a17532b154a1b271b751a4514210321095baa1b571b521b5ba75b175b781b751 box27029_6_gram10_run0_eq (box27029_6_gram10_run32_eq)

def box27029_6_gram10 : Tree 12 := .close 44 0xb210b0a8b296925421b3b9a395a380a3428392534253a3b153b132b1a0b184a154a1b3818271b0519341a04150412130a8b781b791a5ba75a17532b154a1b271b751a4514210321095baa1b571b521b5ba75b175b781b751
private theorem box27029_6_gram10_checked : box27029_6_gram10.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box27029_6_gram10_run (by decide +kernel)

private def box27029_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram9_right.bind (run row27029Orientation.signs 1 0xb051))).map Grid.toRows)
private def box27029_6_gram11_run0 : Option (Grid 12) := box27029_6_gram11_run0Rows.map Grid.ofRows
private theorem box27029_6_gram11_run0_eq : (box27029_6_gram9_right.bind (run row27029Orientation.signs 1 0xb051)) = box27029_6_gram11_run0 := by decide +kernel

private theorem box27029_6_gram11_run : box27029_6_gram9_right.bind (run row27029Orientation.signs 1 0xb051) = box27029_6_gram11_run0 :=
  box27029_6_gram11_run0_eq

private def box27029_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram11_run0 0 0 3 11 (-60012309830377) false).map Grid.toRows)
private def box27029_6_gram11_left : Option (Grid 12) := box27029_6_gram11_leftRows.map Grid.ofRows
private theorem box27029_6_gram11_left_eq : splitChild? row27029Orientation.signs box27029_6_gram11_run0 0 0 3 11 (-60012309830377) false = box27029_6_gram11_left := by decide +kernel

private def box27029_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram11_run0 0 0 3 11 (-60012309830377) true).map Grid.toRows)
private def box27029_6_gram11_right : Option (Grid 12) := box27029_6_gram11_rightRows.map Grid.ofRows
private theorem box27029_6_gram11_right_eq : splitChild? row27029Orientation.signs box27029_6_gram11_run0 0 0 3 11 (-60012309830377) true = box27029_6_gram11_right := by decide +kernel

private def box27029_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram11_left.bind (run row27029Orientation.signs 2 0xa3b5b483))).map Grid.toRows)
private def box27029_6_gram12_run0 : Option (Grid 12) := box27029_6_gram12_run0Rows.map Grid.ofRows
private theorem box27029_6_gram12_run0_eq : (box27029_6_gram11_left.bind (run row27029Orientation.signs 2 0xa3b5b483)) = box27029_6_gram12_run0 := by decide +kernel

private theorem box27029_6_gram12_run : box27029_6_gram11_left.bind (run row27029Orientation.signs 2 0xa3b5b483) = box27029_6_gram12_run0 :=
  box27029_6_gram12_run0_eq

private def box27029_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram12_run0 0 0 1 11 (95319878363164) false).map Grid.toRows)
private def box27029_6_gram12_left : Option (Grid 12) := box27029_6_gram12_leftRows.map Grid.ofRows
private theorem box27029_6_gram12_left_eq : splitChild? row27029Orientation.signs box27029_6_gram12_run0 0 0 1 11 (95319878363164) false = box27029_6_gram12_left := by decide +kernel

private def box27029_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram12_run0 0 0 1 11 (95319878363164) true).map Grid.toRows)
private def box27029_6_gram12_right : Option (Grid 12) := box27029_6_gram12_rightRows.map Grid.ofRows
private theorem box27029_6_gram12_right_eq : splitChild? row27029Orientation.signs box27029_6_gram12_run0 0 0 1 11 (95319878363164) true = box27029_6_gram12_right := by decide +kernel

private def box27029_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram12_left.bind (run row27029Orientation.signs 29 0xa3b871a5ba75a143b751a3415041a43171a5a14354a1a341a431a143a341a431a4b3a341b043b4a1a45195baa3b8ba75a175b75171b5b781b431))).map Grid.toRows)
private def box27029_6_gram13_run0 : Option (Grid 12) := box27029_6_gram13_run0Rows.map Grid.ofRows
private theorem box27029_6_gram13_run0_eq : (box27029_6_gram12_left.bind (run row27029Orientation.signs 29 0xa3b871a5ba75a143b751a3415041a43171a5a14354a1a341a431a143a341a431a4b3a341b043b4a1a45195baa3b8ba75a175b75171b5b781b431)) = box27029_6_gram13_run0 := by decide +kernel

private theorem box27029_6_gram13_run : box27029_6_gram12_left.bind (run row27029Orientation.signs 29 0xa3b871a5ba75a143b751a3415041a43171a5a14354a1a341a431a143a341a431a4b3a341b043b4a1a45195baa3b8ba75a175b75171b5b781b431) = box27029_6_gram13_run0 :=
  box27029_6_gram13_run0_eq

private def box27029_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram13_run0 0 0 3 11 (-79883523798596) false).map Grid.toRows)
private def box27029_6_gram13_left : Option (Grid 12) := box27029_6_gram13_leftRows.map Grid.ofRows
private theorem box27029_6_gram13_left_eq : splitChild? row27029Orientation.signs box27029_6_gram13_run0 0 0 3 11 (-79883523798596) false = box27029_6_gram13_left := by decide +kernel

private def box27029_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram13_run0 0 0 3 11 (-79883523798596) true).map Grid.toRows)
private def box27029_6_gram13_right : Option (Grid 12) := box27029_6_gram13_rightRows.map Grid.ofRows
private theorem box27029_6_gram13_right_eq : splitChild? row27029Orientation.signs box27029_6_gram13_run0 0 0 3 11 (-79883523798596) true = box27029_6_gram13_right := by decide +kernel

private def box27029_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram13_left.bind (run row27029Orientation.signs 4 0xa043a431a031a3b8))).map Grid.toRows)
private def box27029_6_gram14_run0 : Option (Grid 12) := box27029_6_gram14_run0Rows.map Grid.ofRows
private theorem box27029_6_gram14_run0_eq : (box27029_6_gram13_left.bind (run row27029Orientation.signs 4 0xa043a431a031a3b8)) = box27029_6_gram14_run0 := by decide +kernel

private theorem box27029_6_gram14_run : box27029_6_gram13_left.bind (run row27029Orientation.signs 4 0xa043a431a031a3b8) = box27029_6_gram14_run0 :=
  box27029_6_gram14_run0_eq

def box27029_6_gram14 : Tree 12 := .close 4 0xa043a431a031a3b8
private theorem box27029_6_gram14_checked : box27029_6_gram14.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box27029_6_gram14_run (by decide +kernel)

private def box27029_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram13_right.bind (run row27029Orientation.signs 32 0x92b6b9a392539352b2818271a341a43121303210a3b871b53295ba7593a495a39253a143b781b751a341a43121b0b2103210a3b871a5ba7593b481b3b253a14353b1b751a341b431a431b0312150))).map Grid.toRows)
private def box27029_6_gram15_run0 : Option (Grid 12) := box27029_6_gram15_run0Rows.map Grid.ofRows
private theorem box27029_6_gram15_run0_eq : (box27029_6_gram13_right.bind (run row27029Orientation.signs 32 0x92b6b9a392539352b2818271a341a43121303210a3b871b53295ba7593a495a39253a143b781b751a341a43121b0b2103210a3b871a5ba7593b481b3b253a14353b1b751a341b431a431b0312150)) = box27029_6_gram15_run0 := by decide +kernel

private def box27029_6_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram15_run0.bind (run row27029Orientation.signs 7 0x92b6b9a392539352b2818271a341))).map Grid.toRows)
private def box27029_6_gram15_run32 : Option (Grid 12) := box27029_6_gram15_run32Rows.map Grid.ofRows
private theorem box27029_6_gram15_run32_eq : (box27029_6_gram15_run0.bind (run row27029Orientation.signs 7 0x92b6b9a392539352b2818271a341)) = box27029_6_gram15_run32 := by decide +kernel

private theorem box27029_6_gram15_run : box27029_6_gram13_right.bind (run row27029Orientation.signs 39 0x92b6b9a392539352b2818271a341a43121303210a3b871b53295ba7593a495a39253a143b781b751a341a43121b0b2103210a3b871a5ba7593b481b3b253a14353b1b751a341b431a431b0312150) = box27029_6_gram15_run32 :=
  run_from_eq row27029Orientation.signs 32 7 0x92b6b9a392539352b2818271a341a43121303210a3b871b53295ba7593a495a39253a143b781b751a341a43121b0b2103210a3b871a5ba7593b481b3b253a14353b1b751a341b431a431b0312150 box27029_6_gram15_run0_eq (box27029_6_gram15_run32_eq)

def box27029_6_gram15 : Tree 12 := .close 39 0x92b6b9a392539352b2818271a341a43121303210a3b871b53295ba7593a495a39253a143b781b751a341a43121b0b2103210a3b871a5ba7593b481b3b253a14353b1b751a341b431a431b0312150
private theorem box27029_6_gram15_checked : box27029_6_gram15.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box27029_6_gram15_run (by decide +kernel)

def box27029_6_gram13 : Tree 12 := .split 29 0xa3b871a5ba75a143b751a3415041a43171a5a14354a1a341a431a143a341a431a4b3a341b043b4a1a45195baa3b8ba75a175b75171b5b781b431 3 11 (-79883523798596) box27029_6_gram14 box27029_6_gram15
private theorem box27029_6_gram13_checked : box27029_6_gram13.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram12_left = true :=
  Tree.checkToFrom_split_eq box27029_6_gram13_run box27029_6_gram13_left_eq box27029_6_gram13_right_eq box27029_6_gram14_checked box27029_6_gram15_checked

private def box27029_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram12_right.bind (run row27029Orientation.signs 1 0xb051))).map Grid.toRows)
private def box27029_6_gram16_run0 : Option (Grid 12) := box27029_6_gram16_run0Rows.map Grid.ofRows
private theorem box27029_6_gram16_run0_eq : (box27029_6_gram12_right.bind (run row27029Orientation.signs 1 0xb051)) = box27029_6_gram16_run0 := by decide +kernel

private theorem box27029_6_gram16_run : box27029_6_gram12_right.bind (run row27029Orientation.signs 1 0xb051) = box27029_6_gram16_run0 :=
  box27029_6_gram16_run0_eq

private def box27029_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram16_run0 0 0 3 11 (-79986410702577) false).map Grid.toRows)
private def box27029_6_gram16_left : Option (Grid 12) := box27029_6_gram16_leftRows.map Grid.ofRows
private theorem box27029_6_gram16_left_eq : splitChild? row27029Orientation.signs box27029_6_gram16_run0 0 0 3 11 (-79986410702577) false = box27029_6_gram16_left := by decide +kernel

private def box27029_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram16_run0 0 0 3 11 (-79986410702577) true).map Grid.toRows)
private def box27029_6_gram16_right : Option (Grid 12) := box27029_6_gram16_rightRows.map Grid.ofRows
private theorem box27029_6_gram16_right_eq : splitChild? row27029Orientation.signs box27029_6_gram16_run0 0 0 3 11 (-79986410702577) true = box27029_6_gram16_right := by decide +kernel

private def box27029_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram16_left.bind (run row27029Orientation.signs 4 0xa053a051a3b8b483))).map Grid.toRows)
private def box27029_6_gram17_run0 : Option (Grid 12) := box27029_6_gram17_run0Rows.map Grid.ofRows
private theorem box27029_6_gram17_run0_eq : (box27029_6_gram16_left.bind (run row27029Orientation.signs 4 0xa053a051a3b8b483)) = box27029_6_gram17_run0 := by decide +kernel

private theorem box27029_6_gram17_run : box27029_6_gram16_left.bind (run row27029Orientation.signs 4 0xa053a051a3b8b483) = box27029_6_gram17_run0 :=
  box27029_6_gram17_run0_eq

private def box27029_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram17_run0 0 0 1 11 (106425283975552) false).map Grid.toRows)
private def box27029_6_gram17_left : Option (Grid 12) := box27029_6_gram17_leftRows.map Grid.ofRows
private theorem box27029_6_gram17_left_eq : splitChild? row27029Orientation.signs box27029_6_gram17_run0 0 0 1 11 (106425283975552) false = box27029_6_gram17_left := by decide +kernel

private def box27029_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram17_run0 0 0 1 11 (106425283975552) true).map Grid.toRows)
private def box27029_6_gram17_right : Option (Grid 12) := box27029_6_gram17_rightRows.map Grid.ofRows
private theorem box27029_6_gram17_right_eq : splitChild? row27029Orientation.signs box27029_6_gram17_run0 0 0 1 11 (106425283975552) true = box27029_6_gram17_right := by decide +kernel

private def box27029_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram17_left.bind (run row27029Orientation.signs 10 0xb1a5ba43a143a341a4b884b3b4a0a0b1b431b031))).map Grid.toRows)
private def box27029_6_gram18_run0 : Option (Grid 12) := box27029_6_gram18_run0Rows.map Grid.ofRows
private theorem box27029_6_gram18_run0_eq : (box27029_6_gram17_left.bind (run row27029Orientation.signs 10 0xb1a5ba43a143a341a4b884b3b4a0a0b1b431b031)) = box27029_6_gram18_run0 := by decide +kernel

private theorem box27029_6_gram18_run : box27029_6_gram17_left.bind (run row27029Orientation.signs 10 0xb1a5ba43a143a341a4b884b3b4a0a0b1b431b031) = box27029_6_gram18_run0 :=
  box27029_6_gram18_run0_eq

def box27029_6_gram18 : Tree 12 := .close 10 0xb1a5ba43a143a341a4b884b3b4a0a0b1b431b031
private theorem box27029_6_gram18_checked : box27029_6_gram18.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box27029_6_gram18_run (by decide +kernel)

private def box27029_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram17_right.bind (run row27029Orientation.signs 9 0xa3b4a4b3a341a4b0b4a0a0b1b051b431b031))).map Grid.toRows)
private def box27029_6_gram19_run0 : Option (Grid 12) := box27029_6_gram19_run0Rows.map Grid.ofRows
private theorem box27029_6_gram19_run0_eq : (box27029_6_gram17_right.bind (run row27029Orientation.signs 9 0xa3b4a4b3a341a4b0b4a0a0b1b051b431b031)) = box27029_6_gram19_run0 := by decide +kernel

private theorem box27029_6_gram19_run : box27029_6_gram17_right.bind (run row27029Orientation.signs 9 0xa3b4a4b3a341a4b0b4a0a0b1b051b431b031) = box27029_6_gram19_run0 :=
  box27029_6_gram19_run0_eq

def box27029_6_gram19 : Tree 12 := .close 9 0xa3b4a4b3a341a4b0b4a0a0b1b051b431b031
private theorem box27029_6_gram19_checked : box27029_6_gram19.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box27029_6_gram19_run (by decide +kernel)

def box27029_6_gram17 : Tree 12 := .split 4 0xa053a051a3b8b483 1 11 (106425283975552) box27029_6_gram18 box27029_6_gram19
private theorem box27029_6_gram17_checked : box27029_6_gram17.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram16_left = true :=
  Tree.checkToFrom_split_eq box27029_6_gram17_run box27029_6_gram17_left_eq box27029_6_gram17_right_eq box27029_6_gram18_checked box27029_6_gram19_checked

private def box27029_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram16_right.bind (run row27029Orientation.signs 1 0xa3b8))).map Grid.toRows)
private def box27029_6_gram20_run0 : Option (Grid 12) := box27029_6_gram20_run0Rows.map Grid.ofRows
private theorem box27029_6_gram20_run0_eq : (box27029_6_gram16_right.bind (run row27029Orientation.signs 1 0xa3b8)) = box27029_6_gram20_run0 := by decide +kernel

private theorem box27029_6_gram20_run : box27029_6_gram16_right.bind (run row27029Orientation.signs 1 0xa3b8) = box27029_6_gram20_run0 :=
  box27029_6_gram20_run0_eq

private def box27029_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram20_run0 0 0 1 11 (106425283975552) false).map Grid.toRows)
private def box27029_6_gram20_left : Option (Grid 12) := box27029_6_gram20_leftRows.map Grid.ofRows
private theorem box27029_6_gram20_left_eq : splitChild? row27029Orientation.signs box27029_6_gram20_run0 0 0 1 11 (106425283975552) false = box27029_6_gram20_left := by decide +kernel

private def box27029_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram20_run0 0 0 1 11 (106425283975552) true).map Grid.toRows)
private def box27029_6_gram20_right : Option (Grid 12) := box27029_6_gram20_rightRows.map Grid.ofRows
private theorem box27029_6_gram20_right_eq : splitChild? row27029Orientation.signs box27029_6_gram20_run0 0 0 1 11 (106425283975552) true = box27029_6_gram20_right := by decide +kernel

private def box27029_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram20_left.bind (run row27029Orientation.signs 32 0xb492b482b96242818271b25192514231213042a9b296329593a491a4a4b3b9a395a39253a3b8ba75a3b495a493a4a4b3b753a3417341321074baa4b8a3b871b574a5ba7593b484b374b354b173b1b781b751a451b43121b0b4107410541073b8a1b871b581b3b25353b150b1b781b751b031))).map Grid.toRows)
private def box27029_6_gram21_run0 : Option (Grid 12) := box27029_6_gram21_run0Rows.map Grid.ofRows
private theorem box27029_6_gram21_run0_eq : (box27029_6_gram20_left.bind (run row27029Orientation.signs 32 0xb492b482b96242818271b25192514231213042a9b296329593a491a4a4b3b9a395a39253a3b8ba75a3b495a493a4a4b3b753a3417341321074baa4b8a3b871b574a5ba7593b484b374b354b173b1b781b751a451b43121b0b4107410541073b8a1b871b581b3b25353b150b1b781b751b031)) = box27029_6_gram21_run0 := by decide +kernel

private def box27029_6_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram21_run0.bind (run row27029Orientation.signs 25 0xb492b482b96242818271b25192514231213042a9b296329593a491a4a4b3b9a395a39253a3b8ba75a3b495a493a4a4b3b753))).map Grid.toRows)
private def box27029_6_gram21_run32 : Option (Grid 12) := box27029_6_gram21_run32Rows.map Grid.ofRows
private theorem box27029_6_gram21_run32_eq : (box27029_6_gram21_run0.bind (run row27029Orientation.signs 25 0xb492b482b96242818271b25192514231213042a9b296329593a491a4a4b3b9a395a39253a3b8ba75a3b495a493a4a4b3b753)) = box27029_6_gram21_run32 := by decide +kernel

private theorem box27029_6_gram21_run : box27029_6_gram20_left.bind (run row27029Orientation.signs 57 0xb492b482b96242818271b25192514231213042a9b296329593a491a4a4b3b9a395a39253a3b8ba75a3b495a493a4a4b3b753a3417341321074baa4b8a3b871b574a5ba7593b484b374b354b173b1b781b751a451b43121b0b4107410541073b8a1b871b581b3b25353b150b1b781b751b031) = box27029_6_gram21_run32 :=
  run_from_eq row27029Orientation.signs 32 25 0xb492b482b96242818271b25192514231213042a9b296329593a491a4a4b3b9a395a39253a3b8ba75a3b495a493a4a4b3b753a3417341321074baa4b8a3b871b574a5ba7593b484b374b354b173b1b781b751a451b43121b0b4107410541073b8a1b871b581b3b25353b150b1b781b751b031 box27029_6_gram21_run0_eq (box27029_6_gram21_run32_eq)

def box27029_6_gram21 : Tree 12 := .close 57 0xb492b482b96242818271b25192514231213042a9b296329593a491a4a4b3b9a395a39253a3b8ba75a3b495a493a4a4b3b753a3417341321074baa4b8a3b871b574a5ba7593b484b374b354b173b1b781b751a451b43121b0b4107410541073b8a1b871b581b3b25353b150b1b781b751b031
private theorem box27029_6_gram21_checked : box27029_6_gram21.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram20_left = true :=
  Tree.checkToFrom_close_eq box27029_6_gram21_run (by decide +kernel)

private def box27029_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram20_right.bind (run row27029Orientation.signs 13 0xb1a5ba43a143a3b4a341a4b884b3b431b410b05353b150b1b031))).map Grid.toRows)
private def box27029_6_gram22_run0 : Option (Grid 12) := box27029_6_gram22_run0Rows.map Grid.ofRows
private theorem box27029_6_gram22_run0_eq : (box27029_6_gram20_right.bind (run row27029Orientation.signs 13 0xb1a5ba43a143a3b4a341a4b884b3b431b410b05353b150b1b031)) = box27029_6_gram22_run0 := by decide +kernel

private theorem box27029_6_gram22_run : box27029_6_gram20_right.bind (run row27029Orientation.signs 13 0xb1a5ba43a143a3b4a341a4b884b3b431b410b05353b150b1b031) = box27029_6_gram22_run0 :=
  box27029_6_gram22_run0_eq

def box27029_6_gram22 : Tree 12 := .close 13 0xb1a5ba43a143a3b4a341a4b884b3b431b410b05353b150b1b031
private theorem box27029_6_gram22_checked : box27029_6_gram22.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram20_right = true :=
  Tree.checkToFrom_close_eq box27029_6_gram22_run (by decide +kernel)

def box27029_6_gram20 : Tree 12 := .split 1 0xa3b8 1 11 (106425283975552) box27029_6_gram21 box27029_6_gram22
private theorem box27029_6_gram20_checked : box27029_6_gram20.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram16_right = true :=
  Tree.checkToFrom_split_eq box27029_6_gram20_run box27029_6_gram20_left_eq box27029_6_gram20_right_eq box27029_6_gram21_checked box27029_6_gram22_checked

def box27029_6_gram16 : Tree 12 := .split 1 0xb051 3 11 (-79986410702577) box27029_6_gram17 box27029_6_gram20
private theorem box27029_6_gram16_checked : box27029_6_gram16.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram12_right = true :=
  Tree.checkToFrom_split_eq box27029_6_gram16_run box27029_6_gram16_left_eq box27029_6_gram16_right_eq box27029_6_gram17_checked box27029_6_gram20_checked

def box27029_6_gram12 : Tree 12 := .split 2 0xa3b5b483 1 11 (95319878363164) box27029_6_gram13 box27029_6_gram16
private theorem box27029_6_gram12_checked : box27029_6_gram12.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram11_left = true :=
  Tree.checkToFrom_split_eq box27029_6_gram12_run box27029_6_gram12_left_eq box27029_6_gram12_right_eq box27029_6_gram13_checked box27029_6_gram16_checked

private theorem box27029_6_gram23_run : box27029_6_gram11_right.bind (run row27029Orientation.signs 0 0x0) = box27029_6_gram11_right :=
  run_from_zero row27029Orientation.signs 0 box27029_6_gram11_right

private def box27029_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram11_right 0 0 1 11 (95319878363164) false).map Grid.toRows)
private def box27029_6_gram23_left : Option (Grid 12) := box27029_6_gram23_leftRows.map Grid.ofRows
private theorem box27029_6_gram23_left_eq : splitChild? row27029Orientation.signs box27029_6_gram11_right 0 0 1 11 (95319878363164) false = box27029_6_gram23_left := by decide +kernel

private def box27029_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram11_right 0 0 1 11 (95319878363164) true).map Grid.toRows)
private def box27029_6_gram23_right : Option (Grid 12) := box27029_6_gram23_rightRows.map Grid.ofRows
private theorem box27029_6_gram23_right_eq : splitChild? row27029Orientation.signs box27029_6_gram11_right 0 0 1 11 (95319878363164) true = box27029_6_gram23_right := by decide +kernel

private def box27029_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram23_left.bind (run row27029Orientation.signs 27 0x32b1a451b251425121b05410ba75a17593b463b4b751b251b051b431502121b0b210a3b8b2a771b5605250b1b781b751b451b051b031))).map Grid.toRows)
private def box27029_6_gram24_run0 : Option (Grid 12) := box27029_6_gram24_run0Rows.map Grid.ofRows
private theorem box27029_6_gram24_run0_eq : (box27029_6_gram23_left.bind (run row27029Orientation.signs 27 0x32b1a451b251425121b05410ba75a17593b463b4b751b251b051b431502121b0b210a3b8b2a771b5605250b1b781b751b451b051b031)) = box27029_6_gram24_run0 := by decide +kernel

private theorem box27029_6_gram24_run : box27029_6_gram23_left.bind (run row27029Orientation.signs 27 0x32b1a451b251425121b05410ba75a17593b463b4b751b251b051b431502121b0b210a3b8b2a771b5605250b1b781b751b451b051b031) = box27029_6_gram24_run0 :=
  box27029_6_gram24_run0_eq

private def box27029_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram24_run0 0 0 3 11 (-40038208958178) false).map Grid.toRows)
private def box27029_6_gram24_left : Option (Grid 12) := box27029_6_gram24_leftRows.map Grid.ofRows
private theorem box27029_6_gram24_left_eq : splitChild? row27029Orientation.signs box27029_6_gram24_run0 0 0 3 11 (-40038208958178) false = box27029_6_gram24_left := by decide +kernel

private def box27029_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram24_run0 0 0 3 11 (-40038208958178) true).map Grid.toRows)
private def box27029_6_gram24_right : Option (Grid 12) := box27029_6_gram24_rightRows.map Grid.ofRows
private theorem box27029_6_gram24_right_eq : splitChild? row27029Orientation.signs box27029_6_gram24_run0 0 0 3 11 (-40038208958178) true = box27029_6_gram24_right := by decide +kernel

private def box27029_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram24_left.bind (run row27029Orientation.signs 15 0x42a992b69254b9a395a395baa3b842b693b44253b943a3b153b1b4313210))).map Grid.toRows)
private def box27029_6_gram25_run0 : Option (Grid 12) := box27029_6_gram25_run0Rows.map Grid.ofRows
private theorem box27029_6_gram25_run0_eq : (box27029_6_gram24_left.bind (run row27029Orientation.signs 15 0x42a992b69254b9a395a395baa3b842b693b44253b943a3b153b1b4313210)) = box27029_6_gram25_run0 := by decide +kernel

private theorem box27029_6_gram25_run : box27029_6_gram24_left.bind (run row27029Orientation.signs 15 0x42a992b69254b9a395a395baa3b842b693b44253b943a3b153b1b4313210) = box27029_6_gram25_run0 :=
  box27029_6_gram25_run0_eq

def box27029_6_gram25 : Tree 12 := .close 15 0x42a992b69254b9a395a395baa3b842b693b44253b943a3b153b1b4313210
private theorem box27029_6_gram25_checked : box27029_6_gram25.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram24_left = true :=
  Tree.checkToFrom_close_eq box27029_6_gram25_run (by decide +kernel)

private def box27029_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram24_right.bind (run row27029Orientation.signs 30 0xb943b462b952645293529542b2514231213054105310b210521095ba64a992b642b693b4a6b365b3b94365b2a3b132b150b1b431b231b03163203210))).map Grid.toRows)
private def box27029_6_gram26_run0 : Option (Grid 12) := box27029_6_gram26_run0Rows.map Grid.ofRows
private theorem box27029_6_gram26_run0_eq : (box27029_6_gram24_right.bind (run row27029Orientation.signs 30 0xb943b462b952645293529542b2514231213054105310b210521095ba64a992b642b693b4a6b365b3b94365b2a3b132b150b1b431b231b03163203210)) = box27029_6_gram26_run0 := by decide +kernel

private theorem box27029_6_gram26_run : box27029_6_gram24_right.bind (run row27029Orientation.signs 30 0xb943b462b952645293529542b2514231213054105310b210521095ba64a992b642b693b4a6b365b3b94365b2a3b132b150b1b431b231b03163203210) = box27029_6_gram26_run0 :=
  box27029_6_gram26_run0_eq

def box27029_6_gram26 : Tree 12 := .close 30 0xb943b462b952645293529542b2514231213054105310b210521095ba64a992b642b693b4a6b365b3b94365b2a3b132b150b1b431b231b03163203210
private theorem box27029_6_gram26_checked : box27029_6_gram26.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram24_right = true :=
  Tree.checkToFrom_close_eq box27029_6_gram26_run (by decide +kernel)

def box27029_6_gram24 : Tree 12 := .split 27 0x32b1a451b251425121b05410ba75a17593b463b4b751b251b051b431502121b0b210a3b8b2a771b5605250b1b781b751b451b051b031 3 11 (-40038208958178) box27029_6_gram25 box27029_6_gram26
private theorem box27029_6_gram24_checked : box27029_6_gram24.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram23_left = true :=
  Tree.checkToFrom_split_eq box27029_6_gram24_run box27029_6_gram24_left_eq box27029_6_gram24_right_eq box27029_6_gram25_checked box27029_6_gram26_checked

private def box27029_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram23_right.bind (run row27029Orientation.signs 3 0x61b5b451b051))).map Grid.toRows)
private def box27029_6_gram27_run0 : Option (Grid 12) := box27029_6_gram27_run0Rows.map Grid.ofRows
private theorem box27029_6_gram27_run0_eq : (box27029_6_gram23_right.bind (run row27029Orientation.signs 3 0x61b5b451b051)) = box27029_6_gram27_run0 := by decide +kernel

private theorem box27029_6_gram27_run : box27029_6_gram23_right.bind (run row27029Orientation.signs 3 0x61b5b451b051) = box27029_6_gram27_run0 :=
  box27029_6_gram27_run0_eq

private def box27029_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram27_run0 0 0 3 11 (-40038208958178) false).map Grid.toRows)
private def box27029_6_gram27_left : Option (Grid 12) := box27029_6_gram27_leftRows.map Grid.ofRows
private theorem box27029_6_gram27_left_eq : splitChild? row27029Orientation.signs box27029_6_gram27_run0 0 0 3 11 (-40038208958178) false = box27029_6_gram27_left := by decide +kernel

private def box27029_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram27_run0 0 0 3 11 (-40038208958178) true).map Grid.toRows)
private def box27029_6_gram27_right : Option (Grid 12) := box27029_6_gram27_rightRows.map Grid.ofRows
private theorem box27029_6_gram27_right_eq : splitChild? row27029Orientation.signs box27029_6_gram27_run0 0 0 3 11 (-40038208958178) true = box27029_6_gram27_right := by decide +kernel

private def box27029_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram27_left.bind (run row27029Orientation.signs 23 0x827121808271218082712180827121808271218082712180827181b381438043421084b3b43121b0b430b253b031))).map Grid.toRows)
private def box27029_6_gram28_run0 : Option (Grid 12) := box27029_6_gram28_run0Rows.map Grid.ofRows
private theorem box27029_6_gram28_run0_eq : (box27029_6_gram27_left.bind (run row27029Orientation.signs 23 0x827121808271218082712180827121808271218082712180827181b381438043421084b3b43121b0b430b253b031)) = box27029_6_gram28_run0 := by decide +kernel

private theorem box27029_6_gram28_run : box27029_6_gram27_left.bind (run row27029Orientation.signs 23 0x827121808271218082712180827121808271218082712180827181b381438043421084b3b43121b0b430b253b031) = box27029_6_gram28_run0 :=
  box27029_6_gram28_run0_eq

private def box27029_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram28_run0 0 0 1 11 (106425283975552) false).map Grid.toRows)
private def box27029_6_gram28_left : Option (Grid 12) := box27029_6_gram28_leftRows.map Grid.ofRows
private theorem box27029_6_gram28_left_eq : splitChild? row27029Orientation.signs box27029_6_gram28_run0 0 0 1 11 (106425283975552) false = box27029_6_gram28_left := by decide +kernel

private def box27029_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram28_run0 0 0 1 11 (106425283975552) true).map Grid.toRows)
private def box27029_6_gram28_right : Option (Grid 12) := box27029_6_gram28_rightRows.map Grid.ofRows
private theorem box27029_6_gram28_right_eq : splitChild? row27029Orientation.signs box27029_6_gram28_run0 0 0 1 11 (106425283975552) true = box27029_6_gram28_right := by decide +kernel

private def box27029_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram28_left.bind (run row27029Orientation.signs 30 0x43213240214042a992b6b9a3ba53a2539253a3b1a341b210321095baa4b8a3b8a1b8a3b773b5ba7593b484b381b373b153b1b781b751b4314231b031))).map Grid.toRows)
private def box27029_6_gram29_run0 : Option (Grid 12) := box27029_6_gram29_run0Rows.map Grid.ofRows
private theorem box27029_6_gram29_run0_eq : (box27029_6_gram28_left.bind (run row27029Orientation.signs 30 0x43213240214042a992b6b9a3ba53a2539253a3b1a341b210321095baa4b8a3b8a1b8a3b773b5ba7593b484b381b373b153b1b781b751b4314231b031)) = box27029_6_gram29_run0 := by decide +kernel

private theorem box27029_6_gram29_run : box27029_6_gram28_left.bind (run row27029Orientation.signs 30 0x43213240214042a992b6b9a3ba53a2539253a3b1a341b210321095baa4b8a3b8a1b8a3b773b5ba7593b484b381b373b153b1b781b751b4314231b031) = box27029_6_gram29_run0 :=
  box27029_6_gram29_run0_eq

def box27029_6_gram29 : Tree 12 := .close 30 0x43213240214042a992b6b9a3ba53a2539253a3b1a341b210321095baa4b8a3b8a1b8a3b773b5ba7593b484b381b373b153b1b781b751b4314231b031
private theorem box27029_6_gram29_checked : box27029_6_gram29.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram28_left = true :=
  Tree.checkToFrom_close_eq box27029_6_gram29_run (by decide +kernel)

private def box27029_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram28_right.bind (run row27029Orientation.signs 32 0xb492b962b942b251423121404230321042a992b6b296329593549254b9a395a3ba53b253a253925342312180321095baa3b892b642b6ba75a3b4b9a3ba53b253b781827121803210a3b8a3b773b571b5ba75a3b4a394804373b1b78182712180541064a9a4b8ba7593b484b381b354b153b150b1b7818271b431b0312180))).map Grid.toRows)
private def box27029_6_gram30_run0 : Option (Grid 12) := box27029_6_gram30_run0Rows.map Grid.ofRows
private theorem box27029_6_gram30_run0_eq : (box27029_6_gram28_right.bind (run row27029Orientation.signs 32 0xb492b962b942b251423121404230321042a992b6b296329593549254b9a395a3ba53b253a253925342312180321095baa3b892b642b6ba75a3b4b9a3ba53b253b781827121803210a3b8a3b773b571b5ba75a3b4a394804373b1b78182712180541064a9a4b8ba7593b484b381b354b153b150b1b7818271b431b0312180)) = box27029_6_gram30_run0 := by decide +kernel

private def box27029_6_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram30_run0.bind (run row27029Orientation.signs 31 0xb492b962b942b251423121404230321042a992b6b296329593549254b9a395a3ba53b253a253925342312180321095baa3b892b642b6ba75a3b4b9a3ba53))).map Grid.toRows)
private def box27029_6_gram30_run32 : Option (Grid 12) := box27029_6_gram30_run32Rows.map Grid.ofRows
private theorem box27029_6_gram30_run32_eq : (box27029_6_gram30_run0.bind (run row27029Orientation.signs 31 0xb492b962b942b251423121404230321042a992b6b296329593549254b9a395a3ba53b253a253925342312180321095baa3b892b642b6ba75a3b4b9a3ba53)) = box27029_6_gram30_run32 := by decide +kernel

private theorem box27029_6_gram30_run : box27029_6_gram28_right.bind (run row27029Orientation.signs 63 0xb492b962b942b251423121404230321042a992b6b296329593549254b9a395a3ba53b253a253925342312180321095baa3b892b642b6ba75a3b4b9a3ba53b253b781827121803210a3b8a3b773b571b5ba75a3b4a394804373b1b78182712180541064a9a4b8ba7593b484b381b354b153b150b1b7818271b431b0312180) = box27029_6_gram30_run32 :=
  run_from_eq row27029Orientation.signs 32 31 0xb492b962b942b251423121404230321042a992b6b296329593549254b9a395a3ba53b253a253925342312180321095baa3b892b642b6ba75a3b4b9a3ba53b253b781827121803210a3b8a3b773b571b5ba75a3b4a394804373b1b78182712180541064a9a4b8ba7593b484b381b354b153b150b1b7818271b431b0312180 box27029_6_gram30_run0_eq (box27029_6_gram30_run32_eq)

def box27029_6_gram30 : Tree 12 := .close 63 0xb492b962b942b251423121404230321042a992b6b296329593549254b9a395a3ba53b253a253925342312180321095baa3b892b642b6ba75a3b4b9a3ba53b253b781827121803210a3b8a3b773b571b5ba75a3b4a394804373b1b78182712180541064a9a4b8ba7593b484b381b354b153b150b1b7818271b431b0312180
private theorem box27029_6_gram30_checked : box27029_6_gram30.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram28_right = true :=
  Tree.checkToFrom_close_eq box27029_6_gram30_run (by decide +kernel)

def box27029_6_gram28 : Tree 12 := .split 23 0x827121808271218082712180827121808271218082712180827181b381438043421084b3b43121b0b430b253b031 1 11 (106425283975552) box27029_6_gram29 box27029_6_gram30
private theorem box27029_6_gram28_checked : box27029_6_gram28.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram27_left = true :=
  Tree.checkToFrom_split_eq box27029_6_gram28_run box27029_6_gram28_left_eq box27029_6_gram28_right_eq box27029_6_gram29_checked box27029_6_gram30_checked

private def box27029_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram27_right.bind (run row27029Orientation.signs 23 0x218082b33210218082b332103280804365b1425161b021b05410b21093b463b484b380b3b253605250b1b431b031))).map Grid.toRows)
private def box27029_6_gram31_run0 : Option (Grid 12) := box27029_6_gram31_run0Rows.map Grid.ofRows
private theorem box27029_6_gram31_run0_eq : (box27029_6_gram27_right.bind (run row27029Orientation.signs 23 0x218082b33210218082b332103280804365b1425161b021b05410b21093b463b484b380b3b253605250b1b431b031)) = box27029_6_gram31_run0 := by decide +kernel

private theorem box27029_6_gram31_run : box27029_6_gram27_right.bind (run row27029Orientation.signs 23 0x218082b33210218082b332103280804365b1425161b021b05410b21093b463b484b380b3b253605250b1b431b031) = box27029_6_gram31_run0 :=
  box27029_6_gram31_run0_eq

private def box27029_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram31_run0 0 0 1 11 (106425283975552) false).map Grid.toRows)
private def box27029_6_gram31_left : Option (Grid 12) := box27029_6_gram31_leftRows.map Grid.ofRows
private theorem box27029_6_gram31_left_eq : splitChild? row27029Orientation.signs box27029_6_gram31_run0 0 0 1 11 (106425283975552) false = box27029_6_gram31_left := by decide +kernel

private def box27029_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_6_gram31_run0 0 0 1 11 (106425283975552) true).map Grid.toRows)
private def box27029_6_gram31_right : Option (Grid 12) := box27029_6_gram31_rightRows.map Grid.ofRows
private theorem box27029_6_gram31_right_eq : splitChild? row27029Orientation.signs box27029_6_gram31_run0 0 0 1 11 (106425283975552) true = box27029_6_gram31_right := by decide +kernel

private def box27029_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram31_left.bind (run row27029Orientation.signs 20 0xb953b943935295429532541095ba92b642b693b49253b94353b150b1b431b2314231b03150213210))).map Grid.toRows)
private def box27029_6_gram32_run0 : Option (Grid 12) := box27029_6_gram32_run0Rows.map Grid.ofRows
private theorem box27029_6_gram32_run0_eq : (box27029_6_gram31_left.bind (run row27029Orientation.signs 20 0xb953b943935295429532541095ba92b642b693b49253b94353b150b1b431b2314231b03150213210)) = box27029_6_gram32_run0 := by decide +kernel

private theorem box27029_6_gram32_run : box27029_6_gram31_left.bind (run row27029Orientation.signs 20 0xb953b943935295429532541095ba92b642b693b49253b94353b150b1b431b2314231b03150213210) = box27029_6_gram32_run0 :=
  box27029_6_gram32_run0_eq

def box27029_6_gram32 : Tree 12 := .close 20 0xb953b943935295429532541095ba92b642b693b49253b94353b150b1b431b2314231b03150213210
private theorem box27029_6_gram32_checked : box27029_6_gram32.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram31_left = true :=
  Tree.checkToFrom_close_eq box27029_6_gram32_run (by decide +kernel)

private def box27029_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram31_right.bind (run row27029Orientation.signs 32 0xb26464b3b293b9639253b943b4626352953242312140321064a992b64296a675b26593b465b364b392b3b963b94363524231762161b02180b210a4b892b661b5b26593b463b465b382b3b253b94376b153b1b781b431b03163203210))).map Grid.toRows)
private def box27029_6_gram33_run0 : Option (Grid 12) := box27029_6_gram33_run0Rows.map Grid.ofRows
private theorem box27029_6_gram33_run0_eq : (box27029_6_gram31_right.bind (run row27029Orientation.signs 32 0xb26464b3b293b9639253b943b4626352953242312140321064a992b64296a675b26593b465b364b392b3b963b94363524231762161b02180b210a4b892b661b5b26593b463b465b382b3b253b94376b153b1b781b431b03163203210)) = box27029_6_gram33_run0 := by decide +kernel

private def box27029_6_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_6_gram33_run0.bind (run row27029Orientation.signs 14 0xb26464b3b293b9639253b943b4626352953242312140321064a992b6))).map Grid.toRows)
private def box27029_6_gram33_run32 : Option (Grid 12) := box27029_6_gram33_run32Rows.map Grid.ofRows
private theorem box27029_6_gram33_run32_eq : (box27029_6_gram33_run0.bind (run row27029Orientation.signs 14 0xb26464b3b293b9639253b943b4626352953242312140321064a992b6)) = box27029_6_gram33_run32 := by decide +kernel

private theorem box27029_6_gram33_run : box27029_6_gram31_right.bind (run row27029Orientation.signs 46 0xb26464b3b293b9639253b943b4626352953242312140321064a992b64296a675b26593b465b364b392b3b963b94363524231762161b02180b210a4b892b661b5b26593b463b465b382b3b253b94376b153b1b781b431b03163203210) = box27029_6_gram33_run32 :=
  run_from_eq row27029Orientation.signs 32 14 0xb26464b3b293b9639253b943b4626352953242312140321064a992b64296a675b26593b465b364b392b3b963b94363524231762161b02180b210a4b892b661b5b26593b463b465b382b3b253b94376b153b1b781b431b03163203210 box27029_6_gram33_run0_eq (box27029_6_gram33_run32_eq)

def box27029_6_gram33 : Tree 12 := .close 46 0xb26464b3b293b9639253b943b4626352953242312140321064a992b64296a675b26593b465b364b392b3b963b94363524231762161b02180b210a4b892b661b5b26593b463b465b382b3b253b94376b153b1b781b431b03163203210
private theorem box27029_6_gram33_checked : box27029_6_gram33.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram31_right = true :=
  Tree.checkToFrom_close_eq box27029_6_gram33_run (by decide +kernel)

def box27029_6_gram31 : Tree 12 := .split 23 0x218082b33210218082b332103280804365b1425161b021b05410b21093b463b484b380b3b253605250b1b431b031 1 11 (106425283975552) box27029_6_gram32 box27029_6_gram33
private theorem box27029_6_gram31_checked : box27029_6_gram31.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram27_right = true :=
  Tree.checkToFrom_split_eq box27029_6_gram31_run box27029_6_gram31_left_eq box27029_6_gram31_right_eq box27029_6_gram32_checked box27029_6_gram33_checked

def box27029_6_gram27 : Tree 12 := .split 3 0x61b5b451b051 3 11 (-40038208958178) box27029_6_gram28 box27029_6_gram31
private theorem box27029_6_gram27_checked : box27029_6_gram27.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram23_right = true :=
  Tree.checkToFrom_split_eq box27029_6_gram27_run box27029_6_gram27_left_eq box27029_6_gram27_right_eq box27029_6_gram28_checked box27029_6_gram31_checked

def box27029_6_gram23 : Tree 12 := .split 0 0x0 1 11 (95319878363164) box27029_6_gram24 box27029_6_gram27
private theorem box27029_6_gram23_checked : box27029_6_gram23.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram11_right = true :=
  Tree.checkToFrom_split_eq box27029_6_gram23_run box27029_6_gram23_left_eq box27029_6_gram23_right_eq box27029_6_gram24_checked box27029_6_gram27_checked

def box27029_6_gram11 : Tree 12 := .split 1 0xb051 3 11 (-60012309830377) box27029_6_gram12 box27029_6_gram23
private theorem box27029_6_gram11_checked : box27029_6_gram11.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram9_right = true :=
  Tree.checkToFrom_split_eq box27029_6_gram11_run box27029_6_gram11_left_eq box27029_6_gram11_right_eq box27029_6_gram12_checked box27029_6_gram23_checked

def box27029_6_gram9 : Tree 12 := .split 0 0x0 1 11 (73109067138389) box27029_6_gram10 box27029_6_gram11
private theorem box27029_6_gram9_checked : box27029_6_gram9.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box27029_6_gram9_run box27029_6_gram9_left_eq box27029_6_gram9_right_eq box27029_6_gram10_checked box27029_6_gram11_checked

def box27029_6_gram1 : Tree 12 := .split 1 0xa1b5 3 11 (-99960511574776) box27029_6_gram2 box27029_6_gram9
theorem box27029_6_gram1_checked : box27029_6_gram1.checkToFrom row27029Orientation.signs (fun _ => false) box27029_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27029_6_gram1_run box27029_6_gram1_left_eq box27029_6_gram1_right_eq box27029_6_gram2_checked box27029_6_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
