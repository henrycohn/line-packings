module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27086Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27086Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27086 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27086_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27086Pattern row27086Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box27086_13_start : Option (Grid 12) := box27086_13_startRows.map Grid.ofRows
private theorem box27086_13_start_eq : (some (angleStart row27086Pattern row27086Cuts (208590549928640, 208959985835573))) = box27086_13_start := by decide +kernel

private def box27086_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_13_start.bind (run row27086Orientation.signs 12 0xa2533210215050212150a986a0b4a573a043b05260529041))).map Grid.toRows)
private def box27086_13_gram0_run0 : Option (Grid 12) := box27086_13_gram0_run0Rows.map Grid.ofRows
private theorem box27086_13_gram0_run0_eq : (box27086_13_start.bind (run row27086Orientation.signs 12 0xa2533210215050212150a986a0b4a573a043b05260529041)) = box27086_13_gram0_run0 := by decide +kernel

private theorem box27086_13_gram0_run : box27086_13_start.bind (run row27086Orientation.signs 12 0xa2533210215050212150a986a0b4a573a043b05260529041) = box27086_13_gram0_run0 :=
  box27086_13_gram0_run0_eq

private def box27086_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_13_gram0_run0 0 0 0 6 (123811161351083) false).map Grid.toRows)
private def box27086_13_gram0_left : Option (Grid 12) := box27086_13_gram0_leftRows.map Grid.ofRows
private theorem box27086_13_gram0_left_eq : splitChild? row27086Orientation.signs box27086_13_gram0_run0 0 0 0 6 (123811161351083) false = box27086_13_gram0_left := by decide +kernel

private def box27086_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_13_gram0_run0 0 0 0 6 (123811161351083) true).map Grid.toRows)
private def box27086_13_gram0_right : Option (Grid 12) := box27086_13_gram0_rightRows.map Grid.ofRows
private theorem box27086_13_gram0_right_eq : splitChild? row27086Orientation.signs box27086_13_gram0_run0 0 0 0 6 (123811161351083) true = box27086_13_gram0_right := by decide +kernel

private def box27086_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_13_gram0_left.bind (run row27086Orientation.signs 2 0xa0629062))).map Grid.toRows)
private def box27086_13_gram1_run0 : Option (Grid 12) := box27086_13_gram1_run0Rows.map Grid.ofRows
private theorem box27086_13_gram1_run0_eq : (box27086_13_gram0_left.bind (run row27086Orientation.signs 2 0xa0629062)) = box27086_13_gram1_run0 := by decide +kernel

private theorem box27086_13_gram1_run : box27086_13_gram0_left.bind (run row27086Orientation.signs 2 0xa0629062) = box27086_13_gram1_run0 :=
  box27086_13_gram1_run0_eq

private def box27086_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_13_gram1_run0 0 0 4 6 (-132560542895747) false).map Grid.toRows)
private def box27086_13_gram1_left : Option (Grid 12) := box27086_13_gram1_leftRows.map Grid.ofRows
private theorem box27086_13_gram1_left_eq : splitChild? row27086Orientation.signs box27086_13_gram1_run0 0 0 4 6 (-132560542895747) false = box27086_13_gram1_left := by decide +kernel

private def box27086_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_13_gram1_run0 0 0 4 6 (-132560542895747) true).map Grid.toRows)
private def box27086_13_gram1_right : Option (Grid 12) := box27086_13_gram1_rightRows.map Grid.ofRows
private theorem box27086_13_gram1_right_eq : splitChild? row27086Orientation.signs box27086_13_gram1_run0 0 0 4 6 (-132560542895747) true = box27086_13_gram1_right := by decide +kernel

private def box27086_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_13_gram1_left.bind (run row27086Orientation.signs 26 0x312032404230321042a632944231932164a0a2902190321090b642a660a4a06264a0a2902190a960a94090b6b0a460a4a06260a4))).map Grid.toRows)
private def box27086_13_gram2_run0 : Option (Grid 12) := box27086_13_gram2_run0Rows.map Grid.ofRows
private theorem box27086_13_gram2_run0_eq : (box27086_13_gram1_left.bind (run row27086Orientation.signs 26 0x312032404230321042a632944231932164a0a2902190321090b642a660a4a06264a0a2902190a960a94090b6b0a460a4a06260a4)) = box27086_13_gram2_run0 := by decide +kernel

private theorem box27086_13_gram2_run : box27086_13_gram1_left.bind (run row27086Orientation.signs 26 0x312032404230321042a632944231932164a0a2902190321090b642a660a4a06264a0a2902190a960a94090b6b0a460a4a06260a4) = box27086_13_gram2_run0 :=
  box27086_13_gram2_run0_eq

def box27086_13_gram2 : Tree 12 := .close 26 0x312032404230321042a632944231932164a0a2902190321090b642a660a4a06264a0a2902190a960a94090b6b0a460a4a06260a4
private theorem box27086_13_gram2_checked : box27086_13_gram2.checkToFrom row27086Orientation.signs (fun _ => false) box27086_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box27086_13_gram2_run (by decide +kernel)

private def box27086_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_13_gram1_right.bind (run row27086Orientation.signs 12 0x806480a38493a09284916490a9409340931064ba90a6a964))).map Grid.toRows)
private def box27086_13_gram3_run0 : Option (Grid 12) := box27086_13_gram3_run0Rows.map Grid.ofRows
private theorem box27086_13_gram3_run0_eq : (box27086_13_gram1_right.bind (run row27086Orientation.signs 12 0x806480a38493a09284916490a9409340931064ba90a6a964)) = box27086_13_gram3_run0 := by decide +kernel

private theorem box27086_13_gram3_run : box27086_13_gram1_right.bind (run row27086Orientation.signs 12 0x806480a38493a09284916490a9409340931064ba90a6a964) = box27086_13_gram3_run0 :=
  box27086_13_gram3_run0_eq

def box27086_13_gram3 : Tree 12 := .close 12 0x806480a38493a09284916490a9409340931064ba90a6a964
private theorem box27086_13_gram3_checked : box27086_13_gram3.checkToFrom row27086Orientation.signs (fun _ => false) box27086_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box27086_13_gram3_run (by decide +kernel)

def box27086_13_gram1 : Tree 12 := .split 2 0xa0629062 4 6 (-132560542895747) box27086_13_gram2 box27086_13_gram3
private theorem box27086_13_gram1_checked : box27086_13_gram1.checkToFrom row27086Orientation.signs (fun _ => false) box27086_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box27086_13_gram1_run box27086_13_gram1_left_eq box27086_13_gram1_right_eq box27086_13_gram2_checked box27086_13_gram3_checked

private theorem box27086_13_gram4_run : box27086_13_gram0_right.bind (run row27086Orientation.signs 0 0x0) = box27086_13_gram0_right :=
  run_from_zero row27086Orientation.signs 0 box27086_13_gram0_right

private def box27086_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_13_gram0_right 0 0 4 6 (-132560542895747) false).map Grid.toRows)
private def box27086_13_gram4_left : Option (Grid 12) := box27086_13_gram4_leftRows.map Grid.ofRows
private theorem box27086_13_gram4_left_eq : splitChild? row27086Orientation.signs box27086_13_gram0_right 0 0 4 6 (-132560542895747) false = box27086_13_gram4_left := by decide +kernel

private def box27086_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_13_gram0_right 0 0 4 6 (-132560542895747) true).map Grid.toRows)
private def box27086_13_gram4_right : Option (Grid 12) := box27086_13_gram4_rightRows.map Grid.ofRows
private theorem box27086_13_gram4_right_eq : splitChild? row27086Orientation.signs box27086_13_gram0_right 0 0 4 6 (-132560542895747) true = box27086_13_gram4_right := by decide +kernel

private def box27086_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_13_gram4_left.bind (run row27086Orientation.signs 1 0x42a6))).map Grid.toRows)
private def box27086_13_gram5_run0 : Option (Grid 12) := box27086_13_gram5_run0Rows.map Grid.ofRows
private theorem box27086_13_gram5_run0_eq : (box27086_13_gram4_left.bind (run row27086Orientation.signs 1 0x42a6)) = box27086_13_gram5_run0 := by decide +kernel

private theorem box27086_13_gram5_run : box27086_13_gram4_left.bind (run row27086Orientation.signs 1 0x42a6) = box27086_13_gram5_run0 :=
  box27086_13_gram5_run0_eq

private def box27086_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_13_gram5_run0 0 0 0 6 (166385573593328) false).map Grid.toRows)
private def box27086_13_gram5_left : Option (Grid 12) := box27086_13_gram5_leftRows.map Grid.ofRows
private theorem box27086_13_gram5_left_eq : splitChild? row27086Orientation.signs box27086_13_gram5_run0 0 0 0 6 (166385573593328) false = box27086_13_gram5_left := by decide +kernel

private def box27086_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_13_gram5_run0 0 0 0 6 (166385573593328) true).map Grid.toRows)
private def box27086_13_gram5_right : Option (Grid 12) := box27086_13_gram5_rightRows.map Grid.ofRows
private theorem box27086_13_gram5_right_eq : splitChild? row27086Orientation.signs box27086_13_gram5_run0 0 0 0 6 (166385573593328) true = box27086_13_gram5_right := by decide +kernel

private def box27086_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_13_gram5_left.bind (run row27086Orientation.signs 32 0x70a47054a04374a27492a37274527352705250415421a240324042302130321092b652b642a6b2a464a2a062a2404230213032103240214042303210a2b4b2a43294a06242319321214042303210b26532944231652193212140321042a661a44231a2902190a940a140a130321090b6b0a4a062a2902190a94090b6b0a4a062))).map Grid.toRows)
private def box27086_13_gram6_run0 : Option (Grid 12) := box27086_13_gram6_run0Rows.map Grid.ofRows
private theorem box27086_13_gram6_run0_eq : (box27086_13_gram5_left.bind (run row27086Orientation.signs 32 0x70a47054a04374a27492a37274527352705250415421a240324042302130321092b652b642a6b2a464a2a062a2404230213032103240214042303210a2b4b2a43294a06242319321214042303210b26532944231652193212140321042a661a44231a2902190a940a140a130321090b6b0a4a062a2902190a94090b6b0a4a062)) = box27086_13_gram6_run0 := by decide +kernel

private def box27086_13_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_13_gram6_run0.bind (run row27086Orientation.signs 32 0x70a47054a04374a27492a37274527352705250415421a240324042302130321092b652b642a6b2a464a2a062a2404230213032103240214042303210a2b4b2a4))).map Grid.toRows)
private def box27086_13_gram6_run32 : Option (Grid 12) := box27086_13_gram6_run32Rows.map Grid.ofRows
private theorem box27086_13_gram6_run32_eq : (box27086_13_gram6_run0.bind (run row27086Orientation.signs 32 0x70a47054a04374a27492a37274527352705250415421a240324042302130321092b652b642a6b2a464a2a062a2404230213032103240214042303210a2b4b2a4)) = box27086_13_gram6_run32 := by decide +kernel

private theorem box27086_13_gram6_run : box27086_13_gram5_left.bind (run row27086Orientation.signs 64 0x70a47054a04374a27492a37274527352705250415421a240324042302130321092b652b642a6b2a464a2a062a2404230213032103240214042303210a2b4b2a43294a06242319321214042303210b26532944231652193212140321042a661a44231a2902190a940a140a130321090b6b0a4a062a2902190a94090b6b0a4a062) = box27086_13_gram6_run32 :=
  run_from_eq row27086Orientation.signs 32 32 0x70a47054a04374a27492a37274527352705250415421a240324042302130321092b652b642a6b2a464a2a062a2404230213032103240214042303210a2b4b2a43294a06242319321214042303210b26532944231652193212140321042a661a44231a2902190a940a140a130321090b6b0a4a062a2902190a94090b6b0a4a062 box27086_13_gram6_run0_eq (box27086_13_gram6_run32_eq)

def box27086_13_gram6 : Tree 12 := .close 64 0x70a47054a04374a27492a37274527352705250415421a240324042302130321092b652b642a6b2a464a2a062a2404230213032103240214042303210a2b4b2a43294a06242319321214042303210b26532944231652193212140321042a661a44231a2902190a940a140a130321090b6b0a4a062a2902190a94090b6b0a4a062
private theorem box27086_13_gram6_checked : box27086_13_gram6.checkToFrom row27086Orientation.signs (fun _ => false) box27086_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box27086_13_gram6_run (by decide +kernel)

private def box27086_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_13_gram5_right.bind (run row27086Orientation.signs 5 0x32104231216061406120))).map Grid.toRows)
private def box27086_13_gram7_run0 : Option (Grid 12) := box27086_13_gram7_run0Rows.map Grid.ofRows
private theorem box27086_13_gram7_run0_eq : (box27086_13_gram5_right.bind (run row27086Orientation.signs 5 0x32104231216061406120)) = box27086_13_gram7_run0 := by decide +kernel

private theorem box27086_13_gram7_run : box27086_13_gram5_right.bind (run row27086Orientation.signs 5 0x32104231216061406120) = box27086_13_gram7_run0 :=
  box27086_13_gram7_run0_eq

private def box27086_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_13_gram7_run0 0 0 4 6 (-168142138143715) false).map Grid.toRows)
private def box27086_13_gram7_left : Option (Grid 12) := box27086_13_gram7_leftRows.map Grid.ofRows
private theorem box27086_13_gram7_left_eq : splitChild? row27086Orientation.signs box27086_13_gram7_run0 0 0 4 6 (-168142138143715) false = box27086_13_gram7_left := by decide +kernel

private def box27086_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_13_gram7_run0 0 0 4 6 (-168142138143715) true).map Grid.toRows)
private def box27086_13_gram7_right : Option (Grid 12) := box27086_13_gram7_rightRows.map Grid.ofRows
private theorem box27086_13_gram7_right_eq : splitChild? row27086Orientation.signs box27086_13_gram7_run0 0 0 4 6 (-168142138143715) true = box27086_13_gram7_right := by decide +kernel

private def box27086_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_13_gram7_left.bind (run row27086Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27086_13_gram8_run0 : Option (Grid 12) := box27086_13_gram8_run0Rows.map Grid.ofRows
private theorem box27086_13_gram8_run0_eq : (box27086_13_gram7_left.bind (run row27086Orientation.signs 1 0x6041)) = box27086_13_gram8_run0 := by decide +kernel

private theorem box27086_13_gram8_run : box27086_13_gram7_left.bind (run row27086Orientation.signs 1 0x6041) = box27086_13_gram8_run0 :=
  box27086_13_gram8_run0_eq

def box27086_13_gram8 : Tree 12 := .close 1 0x6041
private theorem box27086_13_gram8_checked : box27086_13_gram8.checkToFrom row27086Orientation.signs (fun _ => false) box27086_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box27086_13_gram8_run (by decide +kernel)

private def box27086_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_13_gram7_right.bind (run row27086Orientation.signs 10 0x32404230321042a63294a25342319321214042a6))).map Grid.toRows)
private def box27086_13_gram9_run0 : Option (Grid 12) := box27086_13_gram9_run0Rows.map Grid.ofRows
private theorem box27086_13_gram9_run0_eq : (box27086_13_gram7_right.bind (run row27086Orientation.signs 10 0x32404230321042a63294a25342319321214042a6)) = box27086_13_gram9_run0 := by decide +kernel

private theorem box27086_13_gram9_run : box27086_13_gram7_right.bind (run row27086Orientation.signs 10 0x32404230321042a63294a25342319321214042a6) = box27086_13_gram9_run0 :=
  box27086_13_gram9_run0_eq

def box27086_13_gram9 : Tree 12 := .close 10 0x32404230321042a63294a25342319321214042a6
private theorem box27086_13_gram9_checked : box27086_13_gram9.checkToFrom row27086Orientation.signs (fun _ => false) box27086_13_gram7_right = true :=
  Tree.checkToFrom_close_eq box27086_13_gram9_run (by decide +kernel)

def box27086_13_gram7 : Tree 12 := .split 5 0x32104231216061406120 4 6 (-168142138143715) box27086_13_gram8 box27086_13_gram9
private theorem box27086_13_gram7_checked : box27086_13_gram7.checkToFrom row27086Orientation.signs (fun _ => false) box27086_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box27086_13_gram7_run box27086_13_gram7_left_eq box27086_13_gram7_right_eq box27086_13_gram8_checked box27086_13_gram9_checked

def box27086_13_gram5 : Tree 12 := .split 1 0x42a6 0 6 (166385573593328) box27086_13_gram6 box27086_13_gram7
private theorem box27086_13_gram5_checked : box27086_13_gram5.checkToFrom row27086Orientation.signs (fun _ => false) box27086_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box27086_13_gram5_run box27086_13_gram5_left_eq box27086_13_gram5_right_eq box27086_13_gram6_checked box27086_13_gram7_checked

private def box27086_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_13_gram4_right.bind (run row27086Orientation.signs 8 0x4231429742a6a96464ba97a8ba96a964))).map Grid.toRows)
private def box27086_13_gram10_run0 : Option (Grid 12) := box27086_13_gram10_run0Rows.map Grid.ofRows
private theorem box27086_13_gram10_run0_eq : (box27086_13_gram4_right.bind (run row27086Orientation.signs 8 0x4231429742a6a96464ba97a8ba96a964)) = box27086_13_gram10_run0 := by decide +kernel

private theorem box27086_13_gram10_run : box27086_13_gram4_right.bind (run row27086Orientation.signs 8 0x4231429742a6a96464ba97a8ba96a964) = box27086_13_gram10_run0 :=
  box27086_13_gram10_run0_eq

private def box27086_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_13_gram10_run0 0 0 0 6 (166385573593328) false).map Grid.toRows)
private def box27086_13_gram10_left : Option (Grid 12) := box27086_13_gram10_leftRows.map Grid.ofRows
private theorem box27086_13_gram10_left_eq : splitChild? row27086Orientation.signs box27086_13_gram10_run0 0 0 0 6 (166385573593328) false = box27086_13_gram10_left := by decide +kernel

private def box27086_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_13_gram10_run0 0 0 0 6 (166385573593328) true).map Grid.toRows)
private def box27086_13_gram10_right : Option (Grid 12) := box27086_13_gram10_rightRows.map Grid.ofRows
private theorem box27086_13_gram10_right_eq : splitChild? row27086Orientation.signs box27086_13_gram10_run0 0 0 0 6 (166385573593328) true = box27086_13_gram10_right := by decide +kernel

private def box27086_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_13_gram10_left.bind (run row27086Orientation.signs 10 0x6042423164902190914090b6b096b0a490a4a062))).map Grid.toRows)
private def box27086_13_gram11_run0 : Option (Grid 12) := box27086_13_gram11_run0Rows.map Grid.ofRows
private theorem box27086_13_gram11_run0_eq : (box27086_13_gram10_left.bind (run row27086Orientation.signs 10 0x6042423164902190914090b6b096b0a490a4a062)) = box27086_13_gram11_run0 := by decide +kernel

private theorem box27086_13_gram11_run : box27086_13_gram10_left.bind (run row27086Orientation.signs 10 0x6042423164902190914090b6b096b0a490a4a062) = box27086_13_gram11_run0 :=
  box27086_13_gram11_run0_eq

def box27086_13_gram11 : Tree 12 := .close 10 0x6042423164902190914090b6b096b0a490a4a062
private theorem box27086_13_gram11_checked : box27086_13_gram11.checkToFrom row27086Orientation.signs (fun _ => false) box27086_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box27086_13_gram11_run (by decide +kernel)

private theorem box27086_13_gram12_run : box27086_13_gram10_right.bind (run row27086Orientation.signs 0 0x0) = box27086_13_gram10_right :=
  run_from_zero row27086Orientation.signs 0 box27086_13_gram10_right

private def box27086_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_13_gram10_right 0 0 4 6 (-97238698368362) false).map Grid.toRows)
private def box27086_13_gram12_left : Option (Grid 12) := box27086_13_gram12_leftRows.map Grid.ofRows
private theorem box27086_13_gram12_left_eq : splitChild? row27086Orientation.signs box27086_13_gram10_right 0 0 4 6 (-97238698368362) false = box27086_13_gram12_left := by decide +kernel

private def box27086_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_13_gram10_right 0 0 4 6 (-97238698368362) true).map Grid.toRows)
private def box27086_13_gram12_right : Option (Grid 12) := box27086_13_gram12_rightRows.map Grid.ofRows
private theorem box27086_13_gram12_right_eq : splitChild? row27086Orientation.signs box27086_13_gram10_right 0 0 4 6 (-97238698368362) true = box27086_13_gram12_right := by decide +kernel

private def box27086_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_13_gram12_left.bind (run row27086Orientation.signs 11 0x3240423032103294423121402130329493a842a6a964))).map Grid.toRows)
private def box27086_13_gram13_run0 : Option (Grid 12) := box27086_13_gram13_run0Rows.map Grid.ofRows
private theorem box27086_13_gram13_run0_eq : (box27086_13_gram12_left.bind (run row27086Orientation.signs 11 0x3240423032103294423121402130329493a842a6a964)) = box27086_13_gram13_run0 := by decide +kernel

private theorem box27086_13_gram13_run : box27086_13_gram12_left.bind (run row27086Orientation.signs 11 0x3240423032103294423121402130329493a842a6a964) = box27086_13_gram13_run0 :=
  box27086_13_gram13_run0_eq

def box27086_13_gram13 : Tree 12 := .close 11 0x3240423032103294423121402130329493a842a6a964
private theorem box27086_13_gram13_checked : box27086_13_gram13.checkToFrom row27086Orientation.signs (fun _ => false) box27086_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box27086_13_gram13_run (by decide +kernel)

private def box27086_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_13_gram12_right.bind (run row27086Orientation.signs 6 0xa0949043a06293a8a297a964))).map Grid.toRows)
private def box27086_13_gram14_run0 : Option (Grid 12) := box27086_13_gram14_run0Rows.map Grid.ofRows
private theorem box27086_13_gram14_run0_eq : (box27086_13_gram12_right.bind (run row27086Orientation.signs 6 0xa0949043a06293a8a297a964)) = box27086_13_gram14_run0 := by decide +kernel

private theorem box27086_13_gram14_run : box27086_13_gram12_right.bind (run row27086Orientation.signs 6 0xa0949043a06293a8a297a964) = box27086_13_gram14_run0 :=
  box27086_13_gram14_run0_eq

def box27086_13_gram14 : Tree 12 := .close 6 0xa0949043a06293a8a297a964
private theorem box27086_13_gram14_checked : box27086_13_gram14.checkToFrom row27086Orientation.signs (fun _ => false) box27086_13_gram12_right = true :=
  Tree.checkToFrom_close_eq box27086_13_gram14_run (by decide +kernel)

def box27086_13_gram12 : Tree 12 := .split 0 0x0 4 6 (-97238698368362) box27086_13_gram13 box27086_13_gram14
private theorem box27086_13_gram12_checked : box27086_13_gram12.checkToFrom row27086Orientation.signs (fun _ => false) box27086_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box27086_13_gram12_run box27086_13_gram12_left_eq box27086_13_gram12_right_eq box27086_13_gram13_checked box27086_13_gram14_checked

def box27086_13_gram10 : Tree 12 := .split 8 0x4231429742a6a96464ba97a8ba96a964 0 6 (166385573593328) box27086_13_gram11 box27086_13_gram12
private theorem box27086_13_gram10_checked : box27086_13_gram10.checkToFrom row27086Orientation.signs (fun _ => false) box27086_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box27086_13_gram10_run box27086_13_gram10_left_eq box27086_13_gram10_right_eq box27086_13_gram11_checked box27086_13_gram12_checked

def box27086_13_gram4 : Tree 12 := .split 0 0x0 4 6 (-132560542895747) box27086_13_gram5 box27086_13_gram10
private theorem box27086_13_gram4_checked : box27086_13_gram4.checkToFrom row27086Orientation.signs (fun _ => false) box27086_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27086_13_gram4_run box27086_13_gram4_left_eq box27086_13_gram4_right_eq box27086_13_gram5_checked box27086_13_gram10_checked

def box27086_13_gram0 : Tree 12 := .split 12 0xa2533210215050212150a986a0b4a573a043b05260529041 0 6 (123811161351083) box27086_13_gram1 box27086_13_gram4
private theorem box27086_13_gram0_checked : box27086_13_gram0.checkToFrom row27086Orientation.signs (fun _ => false) box27086_13_start = true :=
  Tree.checkToFrom_split_eq box27086_13_gram0_run box27086_13_gram0_left_eq box27086_13_gram0_right_eq box27086_13_gram1_checked box27086_13_gram4_checked

def box27086_13 : CoherenceTree 12 := .box box27086_13_gram0

theorem box27086_13_checked : box27086_13.withAngles row27086Pattern row27086Orientation.signs row27086Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27086Pattern) (s := row27086Orientation.signs) (cuts := row27086Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27086_13_gram0)
    box27086_13_start_eq box27086_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
