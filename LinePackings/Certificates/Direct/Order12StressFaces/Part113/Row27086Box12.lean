module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27086Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27086Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27086 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27086_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27086Pattern row27086Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box27086_12_start : Option (Grid 12) := box27086_12_startRows.map Grid.ofRows
private theorem box27086_12_start_eq : (some (angleStart row27086Pattern row27086Cuts (208221114021707, 208590549928640))) = box27086_12_start := by decide +kernel

private def box27086_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_12_start.bind (run row27086Orientation.signs 14 0xa253932132102150502121506497a986a0b4a573a043b05260529041))).map Grid.toRows)
private def box27086_12_gram0_run0 : Option (Grid 12) := box27086_12_gram0_run0Rows.map Grid.ofRows
private theorem box27086_12_gram0_run0_eq : (box27086_12_start.bind (run row27086Orientation.signs 14 0xa253932132102150502121506497a986a0b4a573a043b05260529041)) = box27086_12_gram0_run0 := by decide +kernel

private theorem box27086_12_gram0_run : box27086_12_start.bind (run row27086Orientation.signs 14 0xa253932132102150502121506497a986a0b4a573a043b05260529041) = box27086_12_gram0_run0 :=
  box27086_12_gram0_run0_eq

private def box27086_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_12_gram0_run0 0 0 0 6 (122409341791361) false).map Grid.toRows)
private def box27086_12_gram0_left : Option (Grid 12) := box27086_12_gram0_leftRows.map Grid.ofRows
private theorem box27086_12_gram0_left_eq : splitChild? row27086Orientation.signs box27086_12_gram0_run0 0 0 0 6 (122409341791361) false = box27086_12_gram0_left := by decide +kernel

private def box27086_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_12_gram0_run0 0 0 0 6 (122409341791361) true).map Grid.toRows)
private def box27086_12_gram0_right : Option (Grid 12) := box27086_12_gram0_rightRows.map Grid.ofRows
private theorem box27086_12_gram0_right_eq : splitChild? row27086Orientation.signs box27086_12_gram0_run0 0 0 0 6 (122409341791361) true = box27086_12_gram0_right := by decide +kernel

private def box27086_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_12_gram0_left.bind (run row27086Orientation.signs 2 0xa0629062))).map Grid.toRows)
private def box27086_12_gram1_run0 : Option (Grid 12) := box27086_12_gram1_run0Rows.map Grid.ofRows
private theorem box27086_12_gram1_run0_eq : (box27086_12_gram0_left.bind (run row27086Orientation.signs 2 0xa0629062)) = box27086_12_gram1_run0 := by decide +kernel

private theorem box27086_12_gram1_run : box27086_12_gram0_left.bind (run row27086Orientation.signs 2 0xa0629062) = box27086_12_gram1_run0 :=
  box27086_12_gram1_run0_eq

private def box27086_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_12_gram1_run0 0 0 4 6 (-131919912123289) false).map Grid.toRows)
private def box27086_12_gram1_left : Option (Grid 12) := box27086_12_gram1_leftRows.map Grid.ofRows
private theorem box27086_12_gram1_left_eq : splitChild? row27086Orientation.signs box27086_12_gram1_run0 0 0 4 6 (-131919912123289) false = box27086_12_gram1_left := by decide +kernel

private def box27086_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_12_gram1_run0 0 0 4 6 (-131919912123289) true).map Grid.toRows)
private def box27086_12_gram1_right : Option (Grid 12) := box27086_12_gram1_rightRows.map Grid.ofRows
private theorem box27086_12_gram1_right_eq : splitChild? row27086Orientation.signs box27086_12_gram1_run0 0 0 4 6 (-131919912123289) true = box27086_12_gram1_right := by decide +kernel

private def box27086_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_12_gram1_left.bind (run row27086Orientation.signs 28 0x3042426032404230321042a660a43294a062423164a021909310321090b642a6b0a460a4a06264a0a2902190a94090b6b0a460a4a06260a4))).map Grid.toRows)
private def box27086_12_gram2_run0 : Option (Grid 12) := box27086_12_gram2_run0Rows.map Grid.ofRows
private theorem box27086_12_gram2_run0_eq : (box27086_12_gram1_left.bind (run row27086Orientation.signs 28 0x3042426032404230321042a660a43294a062423164a021909310321090b642a6b0a460a4a06264a0a2902190a94090b6b0a460a4a06260a4)) = box27086_12_gram2_run0 := by decide +kernel

private theorem box27086_12_gram2_run : box27086_12_gram1_left.bind (run row27086Orientation.signs 28 0x3042426032404230321042a660a43294a062423164a021909310321090b642a6b0a460a4a06264a0a2902190a94090b6b0a460a4a06260a4) = box27086_12_gram2_run0 :=
  box27086_12_gram2_run0_eq

def box27086_12_gram2 : Tree 12 := .close 28 0x3042426032404230321042a660a43294a062423164a021909310321090b642a6b0a460a4a06264a0a2902190a94090b6b0a460a4a06260a4
private theorem box27086_12_gram2_checked : box27086_12_gram2.checkToFrom row27086Orientation.signs (fun _ => false) box27086_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box27086_12_gram2_run (by decide +kernel)

private def box27086_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_12_gram1_right.bind (run row27086Orientation.signs 13 0x806480a38463a09264906390a9409340931084a690a66394a964))).map Grid.toRows)
private def box27086_12_gram3_run0 : Option (Grid 12) := box27086_12_gram3_run0Rows.map Grid.ofRows
private theorem box27086_12_gram3_run0_eq : (box27086_12_gram1_right.bind (run row27086Orientation.signs 13 0x806480a38463a09264906390a9409340931084a690a66394a964)) = box27086_12_gram3_run0 := by decide +kernel

private theorem box27086_12_gram3_run : box27086_12_gram1_right.bind (run row27086Orientation.signs 13 0x806480a38463a09264906390a9409340931084a690a66394a964) = box27086_12_gram3_run0 :=
  box27086_12_gram3_run0_eq

def box27086_12_gram3 : Tree 12 := .close 13 0x806480a38463a09264906390a9409340931084a690a66394a964
private theorem box27086_12_gram3_checked : box27086_12_gram3.checkToFrom row27086Orientation.signs (fun _ => false) box27086_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box27086_12_gram3_run (by decide +kernel)

def box27086_12_gram1 : Tree 12 := .split 2 0xa0629062 4 6 (-131919912123289) box27086_12_gram2 box27086_12_gram3
private theorem box27086_12_gram1_checked : box27086_12_gram1.checkToFrom row27086Orientation.signs (fun _ => false) box27086_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27086_12_gram1_run box27086_12_gram1_left_eq box27086_12_gram1_right_eq box27086_12_gram2_checked box27086_12_gram3_checked

private theorem box27086_12_gram4_run : box27086_12_gram0_right.bind (run row27086Orientation.signs 0 0x0) = box27086_12_gram0_right :=
  run_from_zero row27086Orientation.signs 0 box27086_12_gram0_right

private def box27086_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_12_gram0_right 0 0 4 6 (-131919912123289) false).map Grid.toRows)
private def box27086_12_gram4_left : Option (Grid 12) := box27086_12_gram4_leftRows.map Grid.ofRows
private theorem box27086_12_gram4_left_eq : splitChild? row27086Orientation.signs box27086_12_gram0_right 0 0 4 6 (-131919912123289) false = box27086_12_gram4_left := by decide +kernel

private def box27086_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_12_gram0_right 0 0 4 6 (-131919912123289) true).map Grid.toRows)
private def box27086_12_gram4_right : Option (Grid 12) := box27086_12_gram4_rightRows.map Grid.ofRows
private theorem box27086_12_gram4_right_eq : splitChild? row27086Orientation.signs box27086_12_gram0_right 0 0 4 6 (-131919912123289) true = box27086_12_gram4_right := by decide +kernel

private def box27086_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_12_gram4_left.bind (run row27086Orientation.signs 1 0x42a6))).map Grid.toRows)
private def box27086_12_gram5_run0 : Option (Grid 12) := box27086_12_gram5_run0Rows.map Grid.ofRows
private theorem box27086_12_gram5_run0_eq : (box27086_12_gram4_left.bind (run row27086Orientation.signs 1 0x42a6)) = box27086_12_gram5_run0 := by decide +kernel

private theorem box27086_12_gram5_run : box27086_12_gram4_left.bind (run row27086Orientation.signs 1 0x42a6) = box27086_12_gram5_run0 :=
  box27086_12_gram5_run0_eq

private def box27086_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_12_gram5_run0 0 0 0 6 (165499945860000) false).map Grid.toRows)
private def box27086_12_gram5_left : Option (Grid 12) := box27086_12_gram5_leftRows.map Grid.ofRows
private theorem box27086_12_gram5_left_eq : splitChild? row27086Orientation.signs box27086_12_gram5_run0 0 0 0 6 (165499945860000) false = box27086_12_gram5_left := by decide +kernel

private def box27086_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_12_gram5_run0 0 0 0 6 (165499945860000) true).map Grid.toRows)
private def box27086_12_gram5_right : Option (Grid 12) := box27086_12_gram5_rightRows.map Grid.ofRows
private theorem box27086_12_gram5_right_eq : splitChild? row27086Orientation.signs box27086_12_gram5_run0 0 0 0 6 (165499945860000) true = box27086_12_gram5_right := by decide +kernel

private def box27086_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_12_gram5_left.bind (run row27086Orientation.signs 32 0x4230321042a664a2a240423021303210324021404230321042a6a2b432944231932164a02140423032103294423193212140321042a6a0624231a2902190b260a94090b6b0a4a062))).map Grid.toRows)
private def box27086_12_gram6_run0 : Option (Grid 12) := box27086_12_gram6_run0Rows.map Grid.ofRows
private theorem box27086_12_gram6_run0_eq : (box27086_12_gram5_left.bind (run row27086Orientation.signs 32 0x4230321042a664a2a240423021303210324021404230321042a6a2b432944231932164a02140423032103294423193212140321042a6a0624231a2902190b260a94090b6b0a4a062)) = box27086_12_gram6_run0 := by decide +kernel

private def box27086_12_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_12_gram6_run0.bind (run row27086Orientation.signs 4 0x4230321042a664a2))).map Grid.toRows)
private def box27086_12_gram6_run32 : Option (Grid 12) := box27086_12_gram6_run32Rows.map Grid.ofRows
private theorem box27086_12_gram6_run32_eq : (box27086_12_gram6_run0.bind (run row27086Orientation.signs 4 0x4230321042a664a2)) = box27086_12_gram6_run32 := by decide +kernel

private theorem box27086_12_gram6_run : box27086_12_gram5_left.bind (run row27086Orientation.signs 36 0x4230321042a664a2a240423021303210324021404230321042a6a2b432944231932164a02140423032103294423193212140321042a6a0624231a2902190b260a94090b6b0a4a062) = box27086_12_gram6_run32 :=
  run_from_eq row27086Orientation.signs 32 4 0x4230321042a664a2a240423021303210324021404230321042a6a2b432944231932164a02140423032103294423193212140321042a6a0624231a2902190b260a94090b6b0a4a062 box27086_12_gram6_run0_eq (box27086_12_gram6_run32_eq)

def box27086_12_gram6 : Tree 12 := .close 36 0x4230321042a664a2a240423021303210324021404230321042a6a2b432944231932164a02140423032103294423193212140321042a6a0624231a2902190b260a94090b6b0a4a062
private theorem box27086_12_gram6_checked : box27086_12_gram6.checkToFrom row27086Orientation.signs (fun _ => false) box27086_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box27086_12_gram6_run (by decide +kernel)

private def box27086_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_12_gram5_right.bind (run row27086Orientation.signs 5 0x32104231216061406120))).map Grid.toRows)
private def box27086_12_gram7_run0 : Option (Grid 12) := box27086_12_gram7_run0Rows.map Grid.ofRows
private theorem box27086_12_gram7_run0_eq : (box27086_12_gram5_right.bind (run row27086Orientation.signs 5 0x32104231216061406120)) = box27086_12_gram7_run0 := by decide +kernel

private theorem box27086_12_gram7_run : box27086_12_gram5_right.bind (run row27086Orientation.signs 5 0x32104231216061406120) = box27086_12_gram7_run0 :=
  box27086_12_gram7_run0_eq

private def box27086_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_12_gram7_run0 0 0 4 6 (-169264385502165) false).map Grid.toRows)
private def box27086_12_gram7_left : Option (Grid 12) := box27086_12_gram7_leftRows.map Grid.ofRows
private theorem box27086_12_gram7_left_eq : splitChild? row27086Orientation.signs box27086_12_gram7_run0 0 0 4 6 (-169264385502165) false = box27086_12_gram7_left := by decide +kernel

private def box27086_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_12_gram7_run0 0 0 4 6 (-169264385502165) true).map Grid.toRows)
private def box27086_12_gram7_right : Option (Grid 12) := box27086_12_gram7_rightRows.map Grid.ofRows
private theorem box27086_12_gram7_right_eq : splitChild? row27086Orientation.signs box27086_12_gram7_run0 0 0 4 6 (-169264385502165) true = box27086_12_gram7_right := by decide +kernel

private def box27086_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_12_gram7_left.bind (run row27086Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27086_12_gram8_run0 : Option (Grid 12) := box27086_12_gram8_run0Rows.map Grid.ofRows
private theorem box27086_12_gram8_run0_eq : (box27086_12_gram7_left.bind (run row27086Orientation.signs 1 0x6041)) = box27086_12_gram8_run0 := by decide +kernel

private theorem box27086_12_gram8_run : box27086_12_gram7_left.bind (run row27086Orientation.signs 1 0x6041) = box27086_12_gram8_run0 :=
  box27086_12_gram8_run0_eq

def box27086_12_gram8 : Tree 12 := .close 1 0x6041
private theorem box27086_12_gram8_checked : box27086_12_gram8.checkToFrom row27086Orientation.signs (fun _ => false) box27086_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box27086_12_gram8_run (by decide +kernel)

private def box27086_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_12_gram7_right.bind (run row27086Orientation.signs 7 0x32404230321032414231214042a6))).map Grid.toRows)
private def box27086_12_gram9_run0 : Option (Grid 12) := box27086_12_gram9_run0Rows.map Grid.ofRows
private theorem box27086_12_gram9_run0_eq : (box27086_12_gram7_right.bind (run row27086Orientation.signs 7 0x32404230321032414231214042a6)) = box27086_12_gram9_run0 := by decide +kernel

private theorem box27086_12_gram9_run : box27086_12_gram7_right.bind (run row27086Orientation.signs 7 0x32404230321032414231214042a6) = box27086_12_gram9_run0 :=
  box27086_12_gram9_run0_eq

def box27086_12_gram9 : Tree 12 := .close 7 0x32404230321032414231214042a6
private theorem box27086_12_gram9_checked : box27086_12_gram9.checkToFrom row27086Orientation.signs (fun _ => false) box27086_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box27086_12_gram9_run (by decide +kernel)

def box27086_12_gram7 : Tree 12 := .split 5 0x32104231216061406120 4 6 (-169264385502165) box27086_12_gram8 box27086_12_gram9
private theorem box27086_12_gram7_checked : box27086_12_gram7.checkToFrom row27086Orientation.signs (fun _ => false) box27086_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box27086_12_gram7_run box27086_12_gram7_left_eq box27086_12_gram7_right_eq box27086_12_gram8_checked box27086_12_gram9_checked

def box27086_12_gram5 : Tree 12 := .split 1 0x42a6 0 6 (165499945860000) box27086_12_gram6 box27086_12_gram7
private theorem box27086_12_gram5_checked : box27086_12_gram5.checkToFrom row27086Orientation.signs (fun _ => false) box27086_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box27086_12_gram5_run box27086_12_gram5_left_eq box27086_12_gram5_right_eq box27086_12_gram6_checked box27086_12_gram7_checked

private def box27086_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_12_gram4_right.bind (run row27086Orientation.signs 6 0x4297a96464ba97a8ba96a964))).map Grid.toRows)
private def box27086_12_gram10_run0 : Option (Grid 12) := box27086_12_gram10_run0Rows.map Grid.ofRows
private theorem box27086_12_gram10_run0_eq : (box27086_12_gram4_right.bind (run row27086Orientation.signs 6 0x4297a96464ba97a8ba96a964)) = box27086_12_gram10_run0 := by decide +kernel

private theorem box27086_12_gram10_run : box27086_12_gram4_right.bind (run row27086Orientation.signs 6 0x4297a96464ba97a8ba96a964) = box27086_12_gram10_run0 :=
  box27086_12_gram10_run0_eq

private def box27086_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_12_gram10_run0 0 0 0 6 (165499945860000) false).map Grid.toRows)
private def box27086_12_gram10_left : Option (Grid 12) := box27086_12_gram10_leftRows.map Grid.ofRows
private theorem box27086_12_gram10_left_eq : splitChild? row27086Orientation.signs box27086_12_gram10_run0 0 0 0 6 (165499945860000) false = box27086_12_gram10_left := by decide +kernel

private def box27086_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_12_gram10_run0 0 0 0 6 (165499945860000) true).map Grid.toRows)
private def box27086_12_gram10_right : Option (Grid 12) := box27086_12_gram10_rightRows.map Grid.ofRows
private theorem box27086_12_gram10_right_eq : splitChild? row27086Orientation.signs box27086_12_gram10_run0 0 0 0 6 (165499945860000) true = box27086_12_gram10_right := by decide +kernel

private def box27086_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_12_gram10_left.bind (run row27086Orientation.signs 9 0x64b06490b46090b6b09660b4b0a490a4a062))).map Grid.toRows)
private def box27086_12_gram11_run0 : Option (Grid 12) := box27086_12_gram11_run0Rows.map Grid.ofRows
private theorem box27086_12_gram11_run0_eq : (box27086_12_gram10_left.bind (run row27086Orientation.signs 9 0x64b06490b46090b6b09660b4b0a490a4a062)) = box27086_12_gram11_run0 := by decide +kernel

private theorem box27086_12_gram11_run : box27086_12_gram10_left.bind (run row27086Orientation.signs 9 0x64b06490b46090b6b09660b4b0a490a4a062) = box27086_12_gram11_run0 :=
  box27086_12_gram11_run0_eq

def box27086_12_gram11 : Tree 12 := .close 9 0x64b06490b46090b6b09660b4b0a490a4a062
private theorem box27086_12_gram11_checked : box27086_12_gram11.checkToFrom row27086Orientation.signs (fun _ => false) box27086_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box27086_12_gram11_run (by decide +kernel)

private theorem box27086_12_gram12_run : box27086_12_gram10_right.bind (run row27086Orientation.signs 0 0x0) = box27086_12_gram10_right :=
  run_from_zero row27086Orientation.signs 0 box27086_12_gram10_right

private def box27086_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_12_gram10_right 0 0 4 6 (-95669952123399) false).map Grid.toRows)
private def box27086_12_gram12_left : Option (Grid 12) := box27086_12_gram12_leftRows.map Grid.ofRows
private theorem box27086_12_gram12_left_eq : splitChild? row27086Orientation.signs box27086_12_gram10_right 0 0 4 6 (-95669952123399) false = box27086_12_gram12_left := by decide +kernel

private def box27086_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_12_gram10_right 0 0 4 6 (-95669952123399) true).map Grid.toRows)
private def box27086_12_gram12_right : Option (Grid 12) := box27086_12_gram12_rightRows.map Grid.ofRows
private theorem box27086_12_gram12_right_eq : splitChild? row27086Orientation.signs box27086_12_gram10_right 0 0 4 6 (-95669952123399) true = box27086_12_gram12_right := by decide +kernel

private def box27086_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_12_gram12_left.bind (run row27086Orientation.signs 12 0x32404230321032414231213032944231214093a842a6a964))).map Grid.toRows)
private def box27086_12_gram13_run0 : Option (Grid 12) := box27086_12_gram13_run0Rows.map Grid.ofRows
private theorem box27086_12_gram13_run0_eq : (box27086_12_gram12_left.bind (run row27086Orientation.signs 12 0x32404230321032414231213032944231214093a842a6a964)) = box27086_12_gram13_run0 := by decide +kernel

private theorem box27086_12_gram13_run : box27086_12_gram12_left.bind (run row27086Orientation.signs 12 0x32404230321032414231213032944231214093a842a6a964) = box27086_12_gram13_run0 :=
  box27086_12_gram13_run0_eq

def box27086_12_gram13 : Tree 12 := .close 12 0x32404230321032414231213032944231214093a842a6a964
private theorem box27086_12_gram13_checked : box27086_12_gram13.checkToFrom row27086Orientation.signs (fun _ => false) box27086_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box27086_12_gram13_run (by decide +kernel)

private def box27086_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_12_gram12_right.bind (run row27086Orientation.signs 6 0xa0949043a06293a8a297a964))).map Grid.toRows)
private def box27086_12_gram14_run0 : Option (Grid 12) := box27086_12_gram14_run0Rows.map Grid.ofRows
private theorem box27086_12_gram14_run0_eq : (box27086_12_gram12_right.bind (run row27086Orientation.signs 6 0xa0949043a06293a8a297a964)) = box27086_12_gram14_run0 := by decide +kernel

private theorem box27086_12_gram14_run : box27086_12_gram12_right.bind (run row27086Orientation.signs 6 0xa0949043a06293a8a297a964) = box27086_12_gram14_run0 :=
  box27086_12_gram14_run0_eq

def box27086_12_gram14 : Tree 12 := .close 6 0xa0949043a06293a8a297a964
private theorem box27086_12_gram14_checked : box27086_12_gram14.checkToFrom row27086Orientation.signs (fun _ => false) box27086_12_gram12_right = true :=
  Tree.checkToFrom_close_eq box27086_12_gram14_run (by decide +kernel)

def box27086_12_gram12 : Tree 12 := .split 0 0x0 4 6 (-95669952123399) box27086_12_gram13 box27086_12_gram14
private theorem box27086_12_gram12_checked : box27086_12_gram12.checkToFrom row27086Orientation.signs (fun _ => false) box27086_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box27086_12_gram12_run box27086_12_gram12_left_eq box27086_12_gram12_right_eq box27086_12_gram13_checked box27086_12_gram14_checked

def box27086_12_gram10 : Tree 12 := .split 6 0x4297a96464ba97a8ba96a964 0 6 (165499945860000) box27086_12_gram11 box27086_12_gram12
private theorem box27086_12_gram10_checked : box27086_12_gram10.checkToFrom row27086Orientation.signs (fun _ => false) box27086_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box27086_12_gram10_run box27086_12_gram10_left_eq box27086_12_gram10_right_eq box27086_12_gram11_checked box27086_12_gram12_checked

def box27086_12_gram4 : Tree 12 := .split 0 0x0 4 6 (-131919912123289) box27086_12_gram5 box27086_12_gram10
private theorem box27086_12_gram4_checked : box27086_12_gram4.checkToFrom row27086Orientation.signs (fun _ => false) box27086_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27086_12_gram4_run box27086_12_gram4_left_eq box27086_12_gram4_right_eq box27086_12_gram5_checked box27086_12_gram10_checked

def box27086_12_gram0 : Tree 12 := .split 14 0xa253932132102150502121506497a986a0b4a573a043b05260529041 0 6 (122409341791361) box27086_12_gram1 box27086_12_gram4
private theorem box27086_12_gram0_checked : box27086_12_gram0.checkToFrom row27086Orientation.signs (fun _ => false) box27086_12_start = true :=
  Tree.checkToFrom_split_eq box27086_12_gram0_run box27086_12_gram0_left_eq box27086_12_gram0_right_eq box27086_12_gram1_checked box27086_12_gram4_checked

def box27086_12 : CoherenceTree 12 := .box box27086_12_gram0

theorem box27086_12_checked : box27086_12.withAngles row27086Pattern row27086Orientation.signs row27086Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27086Pattern) (s := row27086Orientation.signs) (cuts := row27086Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27086_12_gram0)
    box27086_12_start_eq box27086_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
