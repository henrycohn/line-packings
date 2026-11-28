module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10542Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10542Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10542 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10542_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10542Pattern row10542Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box10542_7_start : Option (Grid 12) := box10542_7_startRows.map Grid.ofRows
private theorem box10542_7_start_eq : (some (angleStart row10542Pattern row10542Cuts (206373934487043, 206743370393976))) = box10542_7_start := by decide +kernel

private def box10542_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_7_start.bind (run row10542Orientation.signs 15 0x2130321021303210b0919031403121303210a9b4b194a083908343912130))).map Grid.toRows)
private def box10542_7_gram0_run0 : Option (Grid 12) := box10542_7_gram0_run0Rows.map Grid.ofRows
private theorem box10542_7_gram0_run0_eq : (box10542_7_start.bind (run row10542Orientation.signs 15 0x2130321021303210b0919031403121303210a9b4b194a083908343912130)) = box10542_7_gram0_run0 := by decide +kernel

private theorem box10542_7_gram0_run : box10542_7_start.bind (run row10542Orientation.signs 15 0x2130321021303210b0919031403121303210a9b4b194a083908343912130) = box10542_7_gram0_run0 :=
  box10542_7_gram0_run0_eq

private def box10542_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_7_gram0_run0 0 0 1 10 (121840136128969) false).map Grid.toRows)
private def box10542_7_gram0_left : Option (Grid 12) := box10542_7_gram0_leftRows.map Grid.ofRows
private theorem box10542_7_gram0_left_eq : splitChild? row10542Orientation.signs box10542_7_gram0_run0 0 0 1 10 (121840136128969) false = box10542_7_gram0_left := by decide +kernel

private def box10542_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_7_gram0_run0 0 0 1 10 (121840136128969) true).map Grid.toRows)
private def box10542_7_gram0_right : Option (Grid 12) := box10542_7_gram0_rightRows.map Grid.ofRows
private theorem box10542_7_gram0_right_eq : splitChild? row10542Orientation.signs box10542_7_gram0_run0 0 0 1 10 (121840136128969) true = box10542_7_gram0_right := by decide +kernel

private def box10542_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_7_gram0_left.bind (run row10542Orientation.signs 11 0x8143403143104031431040314310a1b4b1a440314310))).map Grid.toRows)
private def box10542_7_gram1_run0 : Option (Grid 12) := box10542_7_gram1_run0Rows.map Grid.ofRows
private theorem box10542_7_gram1_run0_eq : (box10542_7_gram0_left.bind (run row10542Orientation.signs 11 0x8143403143104031431040314310a1b4b1a440314310)) = box10542_7_gram1_run0 := by decide +kernel

private theorem box10542_7_gram1_run : box10542_7_gram0_left.bind (run row10542Orientation.signs 11 0x8143403143104031431040314310a1b4b1a440314310) = box10542_7_gram1_run0 :=
  box10542_7_gram1_run0_eq

private def box10542_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_7_gram1_run0 0 0 1 8 (150661472893375) false).map Grid.toRows)
private def box10542_7_gram1_left : Option (Grid 12) := box10542_7_gram1_leftRows.map Grid.ofRows
private theorem box10542_7_gram1_left_eq : splitChild? row10542Orientation.signs box10542_7_gram1_run0 0 0 1 8 (150661472893375) false = box10542_7_gram1_left := by decide +kernel

private def box10542_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_7_gram1_run0 0 0 1 8 (150661472893375) true).map Grid.toRows)
private def box10542_7_gram1_right : Option (Grid 12) := box10542_7_gram1_rightRows.map Grid.ofRows
private theorem box10542_7_gram1_right_eq : splitChild? row10542Orientation.signs box10542_7_gram1_run0 0 0 1 8 (150661472893375) true = box10542_7_gram1_right := by decide +kernel

private def box10542_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_7_gram1_left.bind (run row10542Orientation.signs 22 0x312021baa286a894b2a1ba41a941a6808230a21060a8a1b4a0b4a894b1849184b0848143a9814381a0818041))).map Grid.toRows)
private def box10542_7_gram2_run0 : Option (Grid 12) := box10542_7_gram2_run0Rows.map Grid.ofRows
private theorem box10542_7_gram2_run0_eq : (box10542_7_gram1_left.bind (run row10542Orientation.signs 22 0x312021baa286a894b2a1ba41a941a6808230a21060a8a1b4a0b4a894b1849184b0848143a9814381a0818041)) = box10542_7_gram2_run0 := by decide +kernel

private theorem box10542_7_gram2_run : box10542_7_gram1_left.bind (run row10542Orientation.signs 22 0x312021baa286a894b2a1ba41a941a6808230a21060a8a1b4a0b4a894b1849184b0848143a9814381a0818041) = box10542_7_gram2_run0 :=
  box10542_7_gram2_run0_eq

def box10542_7_gram2 : Tree 12 := .close 22 0x312021baa286a894b2a1ba41a941a6808230a21060a8a1b4a0b4a894b1849184b0848143a9814381a0818041
private theorem box10542_7_gram2_checked : box10542_7_gram2.checkToFrom row10542Orientation.signs (fun _ => false) box10542_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box10542_7_gram2_run (by decide +kernel)

private def box10542_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_7_gram1_right.bind (run row10542Orientation.signs 1 0x9184))).map Grid.toRows)
private def box10542_7_gram3_run0 : Option (Grid 12) := box10542_7_gram3_run0Rows.map Grid.ofRows
private theorem box10542_7_gram3_run0_eq : (box10542_7_gram1_right.bind (run row10542Orientation.signs 1 0x9184)) = box10542_7_gram3_run0 := by decide +kernel

private theorem box10542_7_gram3_run : box10542_7_gram1_right.bind (run row10542Orientation.signs 1 0x9184) = box10542_7_gram3_run0 :=
  box10542_7_gram3_run0_eq

private def box10542_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_7_gram3_run0 0 0 1 10 (79503150995915) false).map Grid.toRows)
private def box10542_7_gram3_left : Option (Grid 12) := box10542_7_gram3_leftRows.map Grid.ofRows
private theorem box10542_7_gram3_left_eq : splitChild? row10542Orientation.signs box10542_7_gram3_run0 0 0 1 10 (79503150995915) false = box10542_7_gram3_left := by decide +kernel

private def box10542_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_7_gram3_run0 0 0 1 10 (79503150995915) true).map Grid.toRows)
private def box10542_7_gram3_right : Option (Grid 12) := box10542_7_gram3_rightRows.map Grid.ofRows
private theorem box10542_7_gram3_right_eq : splitChild? row10542Orientation.signs box10542_7_gram3_run0 0 0 1 10 (79503150995915) true = box10542_7_gram3_right := by decide +kernel

private def box10542_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_7_gram3_left.bind (run row10542Orientation.signs 6 0xa87387a1a87387a1a391a941))).map Grid.toRows)
private def box10542_7_gram4_run0 : Option (Grid 12) := box10542_7_gram4_run0Rows.map Grid.ofRows
private theorem box10542_7_gram4_run0_eq : (box10542_7_gram3_left.bind (run row10542Orientation.signs 6 0xa87387a1a87387a1a391a941)) = box10542_7_gram4_run0 := by decide +kernel

private theorem box10542_7_gram4_run : box10542_7_gram3_left.bind (run row10542Orientation.signs 6 0xa87387a1a87387a1a391a941) = box10542_7_gram4_run0 :=
  box10542_7_gram4_run0_eq

def box10542_7_gram4 : Tree 12 := .close 6 0xa87387a1a87387a1a391a941
private theorem box10542_7_gram4_checked : box10542_7_gram4.checkToFrom row10542Orientation.signs (fun _ => false) box10542_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box10542_7_gram4_run (by decide +kernel)

private def box10542_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_7_gram3_right.bind (run row10542Orientation.signs 1 0xa041))).map Grid.toRows)
private def box10542_7_gram5_run0 : Option (Grid 12) := box10542_7_gram5_run0Rows.map Grid.ofRows
private theorem box10542_7_gram5_run0_eq : (box10542_7_gram3_right.bind (run row10542Orientation.signs 1 0xa041)) = box10542_7_gram5_run0 := by decide +kernel

private theorem box10542_7_gram5_run : box10542_7_gram3_right.bind (run row10542Orientation.signs 1 0xa041) = box10542_7_gram5_run0 :=
  box10542_7_gram5_run0_eq

private def box10542_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_7_gram5_run0 0 0 1 8 (178702421643675) false).map Grid.toRows)
private def box10542_7_gram5_left : Option (Grid 12) := box10542_7_gram5_leftRows.map Grid.ofRows
private theorem box10542_7_gram5_left_eq : splitChild? row10542Orientation.signs box10542_7_gram5_run0 0 0 1 8 (178702421643675) false = box10542_7_gram5_left := by decide +kernel

private def box10542_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_7_gram5_run0 0 0 1 8 (178702421643675) true).map Grid.toRows)
private def box10542_7_gram5_right : Option (Grid 12) := box10542_7_gram5_rightRows.map Grid.ofRows
private theorem box10542_7_gram5_right_eq : splitChild? row10542Orientation.signs box10542_7_gram5_run0 0 0 1 8 (178702421643675) true = box10542_7_gram5_right := by decide +kernel

private def box10542_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_7_gram5_left.bind (run row10542Orientation.signs 14 0xb2a1b29192312130321021baa286ba41a6808230b1849184a0818031))).map Grid.toRows)
private def box10542_7_gram6_run0 : Option (Grid 12) := box10542_7_gram6_run0Rows.map Grid.ofRows
private theorem box10542_7_gram6_run0_eq : (box10542_7_gram5_left.bind (run row10542Orientation.signs 14 0xb2a1b29192312130321021baa286ba41a6808230b1849184a0818031)) = box10542_7_gram6_run0 := by decide +kernel

private theorem box10542_7_gram6_run : box10542_7_gram5_left.bind (run row10542Orientation.signs 14 0xb2a1b29192312130321021baa286ba41a6808230b1849184a0818031) = box10542_7_gram6_run0 :=
  box10542_7_gram6_run0_eq

def box10542_7_gram6 : Tree 12 := .close 14 0xb2a1b29192312130321021baa286ba41a6808230b1849184a0818031
private theorem box10542_7_gram6_checked : box10542_7_gram6.checkToFrom row10542Orientation.signs (fun _ => false) box10542_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box10542_7_gram6_run (by decide +kernel)

private def box10542_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_7_gram5_right.bind (run row10542Orientation.signs 12 0x9031a286a680a081a041403143918230b184918443818031))).map Grid.toRows)
private def box10542_7_gram7_run0 : Option (Grid 12) := box10542_7_gram7_run0Rows.map Grid.ofRows
private theorem box10542_7_gram7_run0_eq : (box10542_7_gram5_right.bind (run row10542Orientation.signs 12 0x9031a286a680a081a041403143918230b184918443818031)) = box10542_7_gram7_run0 := by decide +kernel

private theorem box10542_7_gram7_run : box10542_7_gram5_right.bind (run row10542Orientation.signs 12 0x9031a286a680a081a041403143918230b184918443818031) = box10542_7_gram7_run0 :=
  box10542_7_gram7_run0_eq

private def box10542_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_7_gram7_run0 0 0 1 10 (100671643562442) false).map Grid.toRows)
private def box10542_7_gram7_left : Option (Grid 12) := box10542_7_gram7_leftRows.map Grid.ofRows
private theorem box10542_7_gram7_left_eq : splitChild? row10542Orientation.signs box10542_7_gram7_run0 0 0 1 10 (100671643562442) false = box10542_7_gram7_left := by decide +kernel

private def box10542_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_7_gram7_run0 0 0 1 10 (100671643562442) true).map Grid.toRows)
private def box10542_7_gram7_right : Option (Grid 12) := box10542_7_gram7_rightRows.map Grid.ofRows
private theorem box10542_7_gram7_right_eq : splitChild? row10542Orientation.signs box10542_7_gram7_run0 0 0 1 10 (100671643562442) true = box10542_7_gram7_right := by decide +kernel

private def box10542_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_7_gram7_left.bind (run row10542Orientation.signs 11 0x906292312130321021ba60a8a2b5b2a1a2b5b2a1ba41))).map Grid.toRows)
private def box10542_7_gram8_run0 : Option (Grid 12) := box10542_7_gram8_run0Rows.map Grid.ofRows
private theorem box10542_7_gram8_run0_eq : (box10542_7_gram7_left.bind (run row10542Orientation.signs 11 0x906292312130321021ba60a8a2b5b2a1a2b5b2a1ba41)) = box10542_7_gram8_run0 := by decide +kernel

private theorem box10542_7_gram8_run : box10542_7_gram7_left.bind (run row10542Orientation.signs 11 0x906292312130321021ba60a8a2b5b2a1a2b5b2a1ba41) = box10542_7_gram8_run0 :=
  box10542_7_gram8_run0_eq

def box10542_7_gram8 : Tree 12 := .close 11 0x906292312130321021ba60a8a2b5b2a1a2b5b2a1ba41
private theorem box10542_7_gram8_checked : box10542_7_gram8.checkToFrom row10542Orientation.signs (fun _ => false) box10542_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box10542_7_gram8_run (by decide +kernel)

private def box10542_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_7_gram7_right.bind (run row10542Orientation.signs 15 0x906292312130321021baa2b5b2a160a8a2b5b2a1a286a680ba41a841a041))).map Grid.toRows)
private def box10542_7_gram9_run0 : Option (Grid 12) := box10542_7_gram9_run0Rows.map Grid.ofRows
private theorem box10542_7_gram9_run0_eq : (box10542_7_gram7_right.bind (run row10542Orientation.signs 15 0x906292312130321021baa2b5b2a160a8a2b5b2a1a286a680ba41a841a041)) = box10542_7_gram9_run0 := by decide +kernel

private theorem box10542_7_gram9_run : box10542_7_gram7_right.bind (run row10542Orientation.signs 15 0x906292312130321021baa2b5b2a160a8a2b5b2a1a286a680ba41a841a041) = box10542_7_gram9_run0 :=
  box10542_7_gram9_run0_eq

def box10542_7_gram9 : Tree 12 := .close 15 0x906292312130321021baa2b5b2a160a8a2b5b2a1a286a680ba41a841a041
private theorem box10542_7_gram9_checked : box10542_7_gram9.checkToFrom row10542Orientation.signs (fun _ => false) box10542_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box10542_7_gram9_run (by decide +kernel)

def box10542_7_gram7 : Tree 12 := .split 12 0x9031a286a680a081a041403143918230b184918443818031 1 10 (100671643562442) box10542_7_gram8 box10542_7_gram9
private theorem box10542_7_gram7_checked : box10542_7_gram7.checkToFrom row10542Orientation.signs (fun _ => false) box10542_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box10542_7_gram7_run box10542_7_gram7_left_eq box10542_7_gram7_right_eq box10542_7_gram8_checked box10542_7_gram9_checked

def box10542_7_gram5 : Tree 12 := .split 1 0xa041 1 8 (178702421643675) box10542_7_gram6 box10542_7_gram7
private theorem box10542_7_gram5_checked : box10542_7_gram5.checkToFrom row10542Orientation.signs (fun _ => false) box10542_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box10542_7_gram5_run box10542_7_gram5_left_eq box10542_7_gram5_right_eq box10542_7_gram6_checked box10542_7_gram7_checked

def box10542_7_gram3 : Tree 12 := .split 1 0x9184 1 10 (79503150995915) box10542_7_gram4 box10542_7_gram5
private theorem box10542_7_gram3_checked : box10542_7_gram3.checkToFrom row10542Orientation.signs (fun _ => false) box10542_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box10542_7_gram3_run box10542_7_gram3_left_eq box10542_7_gram3_right_eq box10542_7_gram4_checked box10542_7_gram5_checked

def box10542_7_gram1 : Tree 12 := .split 11 0x8143403143104031431040314310a1b4b1a440314310 1 8 (150661472893375) box10542_7_gram2 box10542_7_gram3
private theorem box10542_7_gram1_checked : box10542_7_gram1.checkToFrom row10542Orientation.signs (fun _ => false) box10542_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box10542_7_gram1_run box10542_7_gram1_left_eq box10542_7_gram1_right_eq box10542_7_gram2_checked box10542_7_gram3_checked

private def box10542_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_7_gram0_right.bind (run row10542Orientation.signs 6 0x814343104031431040314310))).map Grid.toRows)
private def box10542_7_gram10_run0 : Option (Grid 12) := box10542_7_gram10_run0Rows.map Grid.ofRows
private theorem box10542_7_gram10_run0_eq : (box10542_7_gram0_right.bind (run row10542Orientation.signs 6 0x814343104031431040314310)) = box10542_7_gram10_run0 := by decide +kernel

private theorem box10542_7_gram10_run : box10542_7_gram0_right.bind (run row10542Orientation.signs 6 0x814343104031431040314310) = box10542_7_gram10_run0 :=
  box10542_7_gram10_run0_eq

private def box10542_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_7_gram10_run0 0 0 1 8 (150661472893375) false).map Grid.toRows)
private def box10542_7_gram10_left : Option (Grid 12) := box10542_7_gram10_leftRows.map Grid.ofRows
private theorem box10542_7_gram10_left_eq : splitChild? row10542Orientation.signs box10542_7_gram10_run0 0 0 1 8 (150661472893375) false = box10542_7_gram10_left := by decide +kernel

private def box10542_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_7_gram10_run0 0 0 1 8 (150661472893375) true).map Grid.toRows)
private def box10542_7_gram10_right : Option (Grid 12) := box10542_7_gram10_rightRows.map Grid.ofRows
private theorem box10542_7_gram10_right_eq : splitChild? row10542Orientation.signs box10542_7_gram10_run0 0 0 1 8 (150661472893375) true = box10542_7_gram10_right := by decide +kernel

private def box10542_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_7_gram10_left.bind (run row10542Orientation.signs 5 0x30414380804140314381))).map Grid.toRows)
private def box10542_7_gram11_run0 : Option (Grid 12) := box10542_7_gram11_run0Rows.map Grid.ofRows
private theorem box10542_7_gram11_run0_eq : (box10542_7_gram10_left.bind (run row10542Orientation.signs 5 0x30414380804140314381)) = box10542_7_gram11_run0 := by decide +kernel

private theorem box10542_7_gram11_run : box10542_7_gram10_left.bind (run row10542Orientation.signs 5 0x30414380804140314381) = box10542_7_gram11_run0 :=
  box10542_7_gram11_run0_eq

def box10542_7_gram11 : Tree 12 := .close 5 0x30414380804140314381
private theorem box10542_7_gram11_checked : box10542_7_gram11.checkToFrom row10542Orientation.signs (fun _ => false) box10542_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box10542_7_gram11_run (by decide +kernel)

private def box10542_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_7_gram10_right.bind (run row10542Orientation.signs 6 0x4031431040314391b1849184))).map Grid.toRows)
private def box10542_7_gram12_run0 : Option (Grid 12) := box10542_7_gram12_run0Rows.map Grid.ofRows
private theorem box10542_7_gram12_run0_eq : (box10542_7_gram10_right.bind (run row10542Orientation.signs 6 0x4031431040314391b1849184)) = box10542_7_gram12_run0 := by decide +kernel

private theorem box10542_7_gram12_run : box10542_7_gram10_right.bind (run row10542Orientation.signs 6 0x4031431040314391b1849184) = box10542_7_gram12_run0 :=
  box10542_7_gram12_run0_eq

private def box10542_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_7_gram12_run0 0 0 1 10 (164291753261472) false).map Grid.toRows)
private def box10542_7_gram12_left : Option (Grid 12) := box10542_7_gram12_leftRows.map Grid.ofRows
private theorem box10542_7_gram12_left_eq : splitChild? row10542Orientation.signs box10542_7_gram12_run0 0 0 1 10 (164291753261472) false = box10542_7_gram12_left := by decide +kernel

private def box10542_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_7_gram12_run0 0 0 1 10 (164291753261472) true).map Grid.toRows)
private def box10542_7_gram12_right : Option (Grid 12) := box10542_7_gram12_rightRows.map Grid.ofRows
private theorem box10542_7_gram12_right_eq : splitChild? row10542Orientation.signs box10542_7_gram12_run0 0 0 1 10 (164291753261472) true = box10542_7_gram12_right := by decide +kernel

private def box10542_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_7_gram12_left.bind (run row10542Orientation.signs 5 0x43104031431040314310))).map Grid.toRows)
private def box10542_7_gram13_run0 : Option (Grid 12) := box10542_7_gram13_run0Rows.map Grid.ofRows
private theorem box10542_7_gram13_run0_eq : (box10542_7_gram12_left.bind (run row10542Orientation.signs 5 0x43104031431040314310)) = box10542_7_gram13_run0 := by decide +kernel

private theorem box10542_7_gram13_run : box10542_7_gram12_left.bind (run row10542Orientation.signs 5 0x43104031431040314310) = box10542_7_gram13_run0 :=
  box10542_7_gram13_run0_eq

private def box10542_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_7_gram13_run0 0 0 1 8 (178702421643675) false).map Grid.toRows)
private def box10542_7_gram13_left : Option (Grid 12) := box10542_7_gram13_leftRows.map Grid.ofRows
private theorem box10542_7_gram13_left_eq : splitChild? row10542Orientation.signs box10542_7_gram13_run0 0 0 1 8 (178702421643675) false = box10542_7_gram13_left := by decide +kernel

private def box10542_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_7_gram13_run0 0 0 1 8 (178702421643675) true).map Grid.toRows)
private def box10542_7_gram13_right : Option (Grid 12) := box10542_7_gram13_rightRows.map Grid.ofRows
private theorem box10542_7_gram13_right_eq : splitChild? row10542Orientation.signs box10542_7_gram13_run0 0 0 1 8 (178702421643675) true = box10542_7_gram13_right := by decide +kernel

private def box10542_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_7_gram13_left.bind (run row10542Orientation.signs 22 0x9062923190313240431042104296923140316480431060a893844031a68043104391403191844381a0818031))).map Grid.toRows)
private def box10542_7_gram14_run0 : Option (Grid 12) := box10542_7_gram14_run0Rows.map Grid.ofRows
private theorem box10542_7_gram14_run0_eq : (box10542_7_gram13_left.bind (run row10542Orientation.signs 22 0x9062923190313240431042104296923140316480431060a893844031a68043104391403191844381a0818031)) = box10542_7_gram14_run0 := by decide +kernel

private theorem box10542_7_gram14_run : box10542_7_gram13_left.bind (run row10542Orientation.signs 22 0x9062923190313240431042104296923140316480431060a893844031a68043104391403191844381a0818031) = box10542_7_gram14_run0 :=
  box10542_7_gram14_run0_eq

def box10542_7_gram14 : Tree 12 := .close 22 0x9062923190313240431042104296923140316480431060a893844031a68043104391403191844381a0818031
private theorem box10542_7_gram14_checked : box10542_7_gram14.checkToFrom row10542Orientation.signs (fun _ => false) box10542_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box10542_7_gram14_run (by decide +kernel)

private def box10542_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_7_gram13_right.bind (run row10542Orientation.signs 1 0xb184))).map Grid.toRows)
private def box10542_7_gram15_run0 : Option (Grid 12) := box10542_7_gram15_run0Rows.map Grid.ofRows
private theorem box10542_7_gram15_run0_eq : (box10542_7_gram13_right.bind (run row10542Orientation.signs 1 0xb184)) = box10542_7_gram15_run0 := by decide +kernel

private theorem box10542_7_gram15_run : box10542_7_gram13_right.bind (run row10542Orientation.signs 1 0xb184) = box10542_7_gram15_run0 :=
  box10542_7_gram15_run0_eq

private def box10542_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_7_gram15_run0 0 0 1 10 (143065944695220) false).map Grid.toRows)
private def box10542_7_gram15_left : Option (Grid 12) := box10542_7_gram15_leftRows.map Grid.ofRows
private theorem box10542_7_gram15_left_eq : splitChild? row10542Orientation.signs box10542_7_gram15_run0 0 0 1 10 (143065944695220) false = box10542_7_gram15_left := by decide +kernel

private def box10542_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_7_gram15_run0 0 0 1 10 (143065944695220) true).map Grid.toRows)
private def box10542_7_gram15_right : Option (Grid 12) := box10542_7_gram15_rightRows.map Grid.ofRows
private theorem box10542_7_gram15_right_eq : splitChild? row10542Orientation.signs box10542_7_gram15_run0 0 0 1 10 (143065944695220) true = box10542_7_gram15_right := by decide +kernel

private def box10542_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_7_gram15_left.bind (run row10542Orientation.signs 1 0xba41))).map Grid.toRows)
private def box10542_7_gram16_run0 : Option (Grid 12) := box10542_7_gram16_run0Rows.map Grid.ofRows
private theorem box10542_7_gram16_run0_eq : (box10542_7_gram15_left.bind (run row10542Orientation.signs 1 0xba41)) = box10542_7_gram16_run0 := by decide +kernel

private theorem box10542_7_gram16_run : box10542_7_gram15_left.bind (run row10542Orientation.signs 1 0xba41) = box10542_7_gram16_run0 :=
  box10542_7_gram16_run0_eq

private def box10542_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_7_gram16_run0 0 0 1 8 (192722896018825) false).map Grid.toRows)
private def box10542_7_gram16_left : Option (Grid 12) := box10542_7_gram16_leftRows.map Grid.ofRows
private theorem box10542_7_gram16_left_eq : splitChild? row10542Orientation.signs box10542_7_gram16_run0 0 0 1 8 (192722896018825) false = box10542_7_gram16_left := by decide +kernel

private def box10542_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_7_gram16_run0 0 0 1 8 (192722896018825) true).map Grid.toRows)
private def box10542_7_gram16_right : Option (Grid 12) := box10542_7_gram16_rightRows.map Grid.ofRows
private theorem box10542_7_gram16_right_eq : splitChild? row10542Orientation.signs box10542_7_gram16_run0 0 0 1 8 (192722896018825) true = box10542_7_gram16_right := by decide +kernel

private def box10542_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_7_gram16_left.bind (run row10542Orientation.signs 18 0x431040b9b098b094906292319031403193b860a8b384b3914391938191844381a0818031))).map Grid.toRows)
private def box10542_7_gram17_run0 : Option (Grid 12) := box10542_7_gram17_run0Rows.map Grid.ofRows
private theorem box10542_7_gram17_run0_eq : (box10542_7_gram16_left.bind (run row10542Orientation.signs 18 0x431040b9b098b094906292319031403193b860a8b384b3914391938191844381a0818031)) = box10542_7_gram17_run0 := by decide +kernel

private theorem box10542_7_gram17_run : box10542_7_gram16_left.bind (run row10542Orientation.signs 18 0x431040b9b098b094906292319031403193b860a8b384b3914391938191844381a0818031) = box10542_7_gram17_run0 :=
  box10542_7_gram17_run0_eq

def box10542_7_gram17 : Tree 12 := .close 18 0x431040b9b098b094906292319031403193b860a8b384b3914391938191844381a0818031
private theorem box10542_7_gram17_checked : box10542_7_gram17.checkToFrom row10542Orientation.signs (fun _ => false) box10542_7_gram16_left = true :=
  Tree.checkToFrom_close_eq box10542_7_gram17_run (by decide +kernel)

private def box10542_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_7_gram16_right.bind (run row10542Orientation.signs 22 0x90629231321021ba60a8a2b5ba85b2a1903185baa286b2a5ba85ba41a680823085bab1849184a081a8418031))).map Grid.toRows)
private def box10542_7_gram18_run0 : Option (Grid 12) := box10542_7_gram18_run0Rows.map Grid.ofRows
private theorem box10542_7_gram18_run0_eq : (box10542_7_gram16_right.bind (run row10542Orientation.signs 22 0x90629231321021ba60a8a2b5ba85b2a1903185baa286b2a5ba85ba41a680823085bab1849184a081a8418031)) = box10542_7_gram18_run0 := by decide +kernel

private theorem box10542_7_gram18_run : box10542_7_gram16_right.bind (run row10542Orientation.signs 22 0x90629231321021ba60a8a2b5ba85b2a1903185baa286b2a5ba85ba41a680823085bab1849184a081a8418031) = box10542_7_gram18_run0 :=
  box10542_7_gram18_run0_eq

def box10542_7_gram18 : Tree 12 := .close 22 0x90629231321021ba60a8a2b5ba85b2a1903185baa286b2a5ba85ba41a680823085bab1849184a081a8418031
private theorem box10542_7_gram18_checked : box10542_7_gram18.checkToFrom row10542Orientation.signs (fun _ => false) box10542_7_gram16_right = true :=
  Tree.checkToFrom_close_eq box10542_7_gram18_run (by decide +kernel)

def box10542_7_gram16 : Tree 12 := .split 1 0xba41 1 8 (192722896018825) box10542_7_gram17 box10542_7_gram18
private theorem box10542_7_gram16_checked : box10542_7_gram16.checkToFrom row10542Orientation.signs (fun _ => false) box10542_7_gram15_left = true :=
  Tree.checkToFrom_split_eq box10542_7_gram16_run box10542_7_gram16_left_eq box10542_7_gram16_right_eq box10542_7_gram17_checked box10542_7_gram18_checked

private def box10542_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_7_gram15_right.bind (run row10542Orientation.signs 3 0x85baba41a041))).map Grid.toRows)
private def box10542_7_gram19_run0 : Option (Grid 12) := box10542_7_gram19_run0Rows.map Grid.ofRows
private theorem box10542_7_gram19_run0_eq : (box10542_7_gram15_right.bind (run row10542Orientation.signs 3 0x85baba41a041)) = box10542_7_gram19_run0 := by decide +kernel

private theorem box10542_7_gram19_run : box10542_7_gram15_right.bind (run row10542Orientation.signs 3 0x85baba41a041) = box10542_7_gram19_run0 :=
  box10542_7_gram19_run0_eq

private def box10542_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_7_gram19_run0 0 0 1 8 (192722896018825) false).map Grid.toRows)
private def box10542_7_gram19_left : Option (Grid 12) := box10542_7_gram19_leftRows.map Grid.ofRows
private theorem box10542_7_gram19_left_eq : splitChild? row10542Orientation.signs box10542_7_gram19_run0 0 0 1 8 (192722896018825) false = box10542_7_gram19_left := by decide +kernel

private def box10542_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_7_gram19_run0 0 0 1 8 (192722896018825) true).map Grid.toRows)
private def box10542_7_gram19_right : Option (Grid 12) := box10542_7_gram19_rightRows.map Grid.ofRows
private theorem box10542_7_gram19_right_eq : splitChild? row10542Orientation.signs box10542_7_gram19_run0 0 0 1 8 (192722896018825) true = box10542_7_gram19_right := by decide +kernel

private def box10542_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_7_gram19_left.bind (run row10542Orientation.signs 20 0x9062923190313240429692314031648093b860a8b39143919381b18491844381a0814081a8418031))).map Grid.toRows)
private def box10542_7_gram20_run0 : Option (Grid 12) := box10542_7_gram20_run0Rows.map Grid.ofRows
private theorem box10542_7_gram20_run0_eq : (box10542_7_gram19_left.bind (run row10542Orientation.signs 20 0x9062923190313240429692314031648093b860a8b39143919381b18491844381a0814081a8418031)) = box10542_7_gram20_run0 := by decide +kernel

private theorem box10542_7_gram20_run : box10542_7_gram19_left.bind (run row10542Orientation.signs 20 0x9062923190313240429692314031648093b860a8b39143919381b18491844381a0814081a8418031) = box10542_7_gram20_run0 :=
  box10542_7_gram20_run0_eq

def box10542_7_gram20 : Tree 12 := .close 20 0x9062923190313240429692314031648093b860a8b39143919381b18491844381a0814081a8418031
private theorem box10542_7_gram20_checked : box10542_7_gram20.checkToFrom row10542Orientation.signs (fun _ => false) box10542_7_gram19_left = true :=
  Tree.checkToFrom_close_eq box10542_7_gram20_run (by decide +kernel)

private def box10542_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_7_gram19_right.bind (run row10542Orientation.signs 27 0x10b9b098b09480949052903195b893b895a850a8403185baa8b5ba85b3844391ba41a941923185ba93b8ba85b384b18491844381a841))).map Grid.toRows)
private def box10542_7_gram21_run0 : Option (Grid 12) := box10542_7_gram21_run0Rows.map Grid.ofRows
private theorem box10542_7_gram21_run0_eq : (box10542_7_gram19_right.bind (run row10542Orientation.signs 27 0x10b9b098b09480949052903195b893b895a850a8403185baa8b5ba85b3844391ba41a941923185ba93b8ba85b384b18491844381a841)) = box10542_7_gram21_run0 := by decide +kernel

private theorem box10542_7_gram21_run : box10542_7_gram19_right.bind (run row10542Orientation.signs 27 0x10b9b098b09480949052903195b893b895a850a8403185baa8b5ba85b3844391ba41a941923185ba93b8ba85b384b18491844381a841) = box10542_7_gram21_run0 :=
  box10542_7_gram21_run0_eq

def box10542_7_gram21 : Tree 12 := .close 27 0x10b9b098b09480949052903195b893b895a850a8403185baa8b5ba85b3844391ba41a941923185ba93b8ba85b384b18491844381a841
private theorem box10542_7_gram21_checked : box10542_7_gram21.checkToFrom row10542Orientation.signs (fun _ => false) box10542_7_gram19_right = true :=
  Tree.checkToFrom_close_eq box10542_7_gram21_run (by decide +kernel)

def box10542_7_gram19 : Tree 12 := .split 3 0x85baba41a041 1 8 (192722896018825) box10542_7_gram20 box10542_7_gram21
private theorem box10542_7_gram19_checked : box10542_7_gram19.checkToFrom row10542Orientation.signs (fun _ => false) box10542_7_gram15_right = true :=
  Tree.checkToFrom_split_eq box10542_7_gram19_run box10542_7_gram19_left_eq box10542_7_gram19_right_eq box10542_7_gram20_checked box10542_7_gram21_checked

def box10542_7_gram15 : Tree 12 := .split 1 0xb184 1 10 (143065944695220) box10542_7_gram16 box10542_7_gram19
private theorem box10542_7_gram15_checked : box10542_7_gram15.checkToFrom row10542Orientation.signs (fun _ => false) box10542_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box10542_7_gram15_run box10542_7_gram15_left_eq box10542_7_gram15_right_eq box10542_7_gram16_checked box10542_7_gram19_checked

def box10542_7_gram13 : Tree 12 := .split 5 0x43104031431040314310 1 8 (178702421643675) box10542_7_gram14 box10542_7_gram15
private theorem box10542_7_gram13_checked : box10542_7_gram13.checkToFrom row10542Orientation.signs (fun _ => false) box10542_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box10542_7_gram13_run box10542_7_gram13_left_eq box10542_7_gram13_right_eq box10542_7_gram14_checked box10542_7_gram15_checked

private def box10542_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_7_gram12_right.bind (run row10542Orientation.signs 9 0xa3914310a9b480a3a391ba41a04140314310))).map Grid.toRows)
private def box10542_7_gram22_run0 : Option (Grid 12) := box10542_7_gram22_run0Rows.map Grid.ofRows
private theorem box10542_7_gram22_run0_eq : (box10542_7_gram12_right.bind (run row10542Orientation.signs 9 0xa3914310a9b480a3a391ba41a04140314310)) = box10542_7_gram22_run0 := by decide +kernel

private theorem box10542_7_gram22_run : box10542_7_gram12_right.bind (run row10542Orientation.signs 9 0xa3914310a9b480a3a391ba41a04140314310) = box10542_7_gram22_run0 :=
  box10542_7_gram22_run0_eq

private def box10542_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_7_gram22_run0 0 0 1 8 (178702421643675) false).map Grid.toRows)
private def box10542_7_gram22_left : Option (Grid 12) := box10542_7_gram22_leftRows.map Grid.ofRows
private theorem box10542_7_gram22_left_eq : splitChild? row10542Orientation.signs box10542_7_gram22_run0 0 0 1 8 (178702421643675) false = box10542_7_gram22_left := by decide +kernel

private def box10542_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_7_gram22_run0 0 0 1 8 (178702421643675) true).map Grid.toRows)
private def box10542_7_gram22_right : Option (Grid 12) := box10542_7_gram22_rightRows.map Grid.ofRows
private theorem box10542_7_gram22_right_eq : splitChild? row10542Orientation.signs box10542_7_gram22_run0 0 0 1 8 (178702421643675) true = box10542_7_gram22_right := by decide +kernel

private def box10542_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_7_gram22_left.bind (run row10542Orientation.signs 26 0x40b990b8b098b094809490849062927197314031431060a872a371a380a3a3914391a9314031a680a8409184a183a08343818031))).map Grid.toRows)
private def box10542_7_gram23_run0 : Option (Grid 12) := box10542_7_gram23_run0Rows.map Grid.ofRows
private theorem box10542_7_gram23_run0_eq : (box10542_7_gram22_left.bind (run row10542Orientation.signs 26 0x40b990b8b098b094809490849062927197314031431060a872a371a380a3a3914391a9314031a680a8409184a183a08343818031)) = box10542_7_gram23_run0 := by decide +kernel

private theorem box10542_7_gram23_run : box10542_7_gram22_left.bind (run row10542Orientation.signs 26 0x40b990b8b098b094809490849062927197314031431060a872a371a380a3a3914391a9314031a680a8409184a183a08343818031) = box10542_7_gram23_run0 :=
  box10542_7_gram23_run0_eq

def box10542_7_gram23 : Tree 12 := .close 26 0x40b990b8b098b094809490849062927197314031431060a872a371a380a3a3914391a9314031a680a8409184a183a08343818031
private theorem box10542_7_gram23_checked : box10542_7_gram23.checkToFrom row10542Orientation.signs (fun _ => false) box10542_7_gram22_left = true :=
  Tree.checkToFrom_close_eq box10542_7_gram23_run (by decide +kernel)

private def box10542_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_7_gram22_right.bind (run row10542Orientation.signs 4 0xa680b18491848031))).map Grid.toRows)
private def box10542_7_gram24_run0 : Option (Grid 12) := box10542_7_gram24_run0Rows.map Grid.ofRows
private theorem box10542_7_gram24_run0_eq : (box10542_7_gram22_right.bind (run row10542Orientation.signs 4 0xa680b18491848031)) = box10542_7_gram24_run0 := by decide +kernel

private theorem box10542_7_gram24_run : box10542_7_gram22_right.bind (run row10542Orientation.signs 4 0xa680b18491848031) = box10542_7_gram24_run0 :=
  box10542_7_gram24_run0_eq

private def box10542_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_7_gram24_run0 0 0 1 10 (183639600891021) false).map Grid.toRows)
private def box10542_7_gram24_left : Option (Grid 12) := box10542_7_gram24_leftRows.map Grid.ofRows
private theorem box10542_7_gram24_left_eq : splitChild? row10542Orientation.signs box10542_7_gram24_run0 0 0 1 10 (183639600891021) false = box10542_7_gram24_left := by decide +kernel

private def box10542_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_7_gram24_run0 0 0 1 10 (183639600891021) true).map Grid.toRows)
private def box10542_7_gram24_right : Option (Grid 12) := box10542_7_gram24_rightRows.map Grid.ofRows
private theorem box10542_7_gram24_right_eq : splitChild? row10542Orientation.signs box10542_7_gram24_run0 0 0 1 10 (183639600891021) true = box10542_7_gram24_right := by decide +kernel

private def box10542_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_7_gram24_left.bind (run row10542Orientation.signs 15 0x53a7ba8551a485ba75baba85b791b7a397a372a371a3a391a271ba41a941))).map Grid.toRows)
private def box10542_7_gram25_run0 : Option (Grid 12) := box10542_7_gram25_run0Rows.map Grid.ofRows
private theorem box10542_7_gram25_run0_eq : (box10542_7_gram24_left.bind (run row10542Orientation.signs 15 0x53a7ba8551a485ba75baba85b791b7a397a372a371a3a391a271ba41a941)) = box10542_7_gram25_run0 := by decide +kernel

private theorem box10542_7_gram25_run : box10542_7_gram24_left.bind (run row10542Orientation.signs 15 0x53a7ba8551a485ba75baba85b791b7a397a372a371a3a391a271ba41a941) = box10542_7_gram25_run0 :=
  box10542_7_gram25_run0_eq

private def box10542_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_7_gram25_run0 0 0 1 8 (192722896018825) false).map Grid.toRows)
private def box10542_7_gram25_left : Option (Grid 12) := box10542_7_gram25_leftRows.map Grid.ofRows
private theorem box10542_7_gram25_left_eq : splitChild? row10542Orientation.signs box10542_7_gram25_run0 0 0 1 8 (192722896018825) false = box10542_7_gram25_left := by decide +kernel

private def box10542_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10542Orientation.signs box10542_7_gram25_run0 0 0 1 8 (192722896018825) true).map Grid.toRows)
private def box10542_7_gram25_right : Option (Grid 12) := box10542_7_gram25_rightRows.map Grid.ofRows
private theorem box10542_7_gram25_right_eq : splitChild? row10542Orientation.signs box10542_7_gram25_run0 0 0 1 8 (192722896018825) true = box10542_7_gram25_right := by decide +kernel

private def box10542_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_7_gram25_left.bind (run row10542Orientation.signs 32 0x905295a192319031324051ba50ba51b995b893b850a84296b384b08495a3b391439193819271ba41a941403142a0648085ba53a860a8b1849184a08343814081a8418031))).map Grid.toRows)
private def box10542_7_gram26_run0 : Option (Grid 12) := box10542_7_gram26_run0Rows.map Grid.ofRows
private theorem box10542_7_gram26_run0_eq : (box10542_7_gram25_left.bind (run row10542Orientation.signs 32 0x905295a192319031324051ba50ba51b995b893b850a84296b384b08495a3b391439193819271ba41a941403142a0648085ba53a860a8b1849184a08343814081a8418031)) = box10542_7_gram26_run0 := by decide +kernel

private def box10542_7_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_7_gram26_run0.bind (run row10542Orientation.signs 2 0x905295a1))).map Grid.toRows)
private def box10542_7_gram26_run32 : Option (Grid 12) := box10542_7_gram26_run32Rows.map Grid.ofRows
private theorem box10542_7_gram26_run32_eq : (box10542_7_gram26_run0.bind (run row10542Orientation.signs 2 0x905295a1)) = box10542_7_gram26_run32 := by decide +kernel

private theorem box10542_7_gram26_run : box10542_7_gram25_left.bind (run row10542Orientation.signs 34 0x905295a192319031324051ba50ba51b995b893b850a84296b384b08495a3b391439193819271ba41a941403142a0648085ba53a860a8b1849184a08343814081a8418031) = box10542_7_gram26_run32 :=
  run_from_eq row10542Orientation.signs 32 2 0x905295a192319031324051ba50ba51b995b893b850a84296b384b08495a3b391439193819271ba41a941403142a0648085ba53a860a8b1849184a08343814081a8418031 box10542_7_gram26_run0_eq (box10542_7_gram26_run32_eq)

def box10542_7_gram26 : Tree 12 := .close 34 0x905295a192319031324051ba50ba51b995b893b850a84296b384b08495a3b391439193819271ba41a941403142a0648085ba53a860a8b1849184a08343814081a8418031
private theorem box10542_7_gram26_checked : box10542_7_gram26.checkToFrom row10542Orientation.signs (fun _ => false) box10542_7_gram25_left = true :=
  Tree.checkToFrom_close_eq box10542_7_gram26_run (by decide +kernel)

private def box10542_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_7_gram25_right.bind (run row10542Orientation.signs 21 0x906260529271903150ba93a860a850a8a8b5ba85b08497a3ba41a941403185bab18491844381a8418031))).map Grid.toRows)
private def box10542_7_gram27_run0 : Option (Grid 12) := box10542_7_gram27_run0Rows.map Grid.ofRows
private theorem box10542_7_gram27_run0_eq : (box10542_7_gram25_right.bind (run row10542Orientation.signs 21 0x906260529271903150ba93a860a850a8a8b5ba85b08497a3ba41a941403185bab18491844381a8418031)) = box10542_7_gram27_run0 := by decide +kernel

private theorem box10542_7_gram27_run : box10542_7_gram25_right.bind (run row10542Orientation.signs 21 0x906260529271903150ba93a860a850a8a8b5ba85b08497a3ba41a941403185bab18491844381a8418031) = box10542_7_gram27_run0 :=
  box10542_7_gram27_run0_eq

def box10542_7_gram27 : Tree 12 := .close 21 0x906260529271903150ba93a860a850a8a8b5ba85b08497a3ba41a941403185bab18491844381a8418031
private theorem box10542_7_gram27_checked : box10542_7_gram27.checkToFrom row10542Orientation.signs (fun _ => false) box10542_7_gram25_right = true :=
  Tree.checkToFrom_close_eq box10542_7_gram27_run (by decide +kernel)

def box10542_7_gram25 : Tree 12 := .split 15 0x53a7ba8551a485ba75baba85b791b7a397a372a371a3a391a271ba41a941 1 8 (192722896018825) box10542_7_gram26 box10542_7_gram27
private theorem box10542_7_gram25_checked : box10542_7_gram25.checkToFrom row10542Orientation.signs (fun _ => false) box10542_7_gram24_left = true :=
  Tree.checkToFrom_split_eq box10542_7_gram25_run box10542_7_gram25_left_eq box10542_7_gram25_right_eq box10542_7_gram26_checked box10542_7_gram27_checked

private def box10542_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10542_7_gram24_right.bind (run row10542Orientation.signs 1 0xa031))).map Grid.toRows)
private def box10542_7_gram28_run0 : Option (Grid 12) := box10542_7_gram28_run0Rows.map Grid.ofRows
private theorem box10542_7_gram28_run0_eq : (box10542_7_gram24_right.bind (run row10542Orientation.signs 1 0xa031)) = box10542_7_gram28_run0 := by decide +kernel

private theorem box10542_7_gram28_run : box10542_7_gram24_right.bind (run row10542Orientation.signs 1 0xa031) = box10542_7_gram28_run0 :=
  box10542_7_gram28_run0_eq

def box10542_7_gram28 : Tree 12 := .close 1 0xa031
private theorem box10542_7_gram28_checked : box10542_7_gram28.checkToFrom row10542Orientation.signs (fun _ => false) box10542_7_gram24_right = true :=
  Tree.checkToFrom_close_eq box10542_7_gram28_run (by decide +kernel)

def box10542_7_gram24 : Tree 12 := .split 4 0xa680b18491848031 1 10 (183639600891021) box10542_7_gram25 box10542_7_gram28
private theorem box10542_7_gram24_checked : box10542_7_gram24.checkToFrom row10542Orientation.signs (fun _ => false) box10542_7_gram22_right = true :=
  Tree.checkToFrom_split_eq box10542_7_gram24_run box10542_7_gram24_left_eq box10542_7_gram24_right_eq box10542_7_gram25_checked box10542_7_gram28_checked

def box10542_7_gram22 : Tree 12 := .split 9 0xa3914310a9b480a3a391ba41a04140314310 1 8 (178702421643675) box10542_7_gram23 box10542_7_gram24
private theorem box10542_7_gram22_checked : box10542_7_gram22.checkToFrom row10542Orientation.signs (fun _ => false) box10542_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box10542_7_gram22_run box10542_7_gram22_left_eq box10542_7_gram22_right_eq box10542_7_gram23_checked box10542_7_gram24_checked

def box10542_7_gram12 : Tree 12 := .split 6 0x4031431040314391b1849184 1 10 (164291753261472) box10542_7_gram13 box10542_7_gram22
private theorem box10542_7_gram12_checked : box10542_7_gram12.checkToFrom row10542Orientation.signs (fun _ => false) box10542_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box10542_7_gram12_run box10542_7_gram12_left_eq box10542_7_gram12_right_eq box10542_7_gram13_checked box10542_7_gram22_checked

def box10542_7_gram10 : Tree 12 := .split 6 0x814343104031431040314310 1 8 (150661472893375) box10542_7_gram11 box10542_7_gram12
private theorem box10542_7_gram10_checked : box10542_7_gram10.checkToFrom row10542Orientation.signs (fun _ => false) box10542_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box10542_7_gram10_run box10542_7_gram10_left_eq box10542_7_gram10_right_eq box10542_7_gram11_checked box10542_7_gram12_checked

def box10542_7_gram0 : Tree 12 := .split 15 0x2130321021303210b0919031403121303210a9b4b194a083908343912130 1 10 (121840136128969) box10542_7_gram1 box10542_7_gram10
private theorem box10542_7_gram0_checked : box10542_7_gram0.checkToFrom row10542Orientation.signs (fun _ => false) box10542_7_start = true :=
  Tree.checkToFrom_split_eq box10542_7_gram0_run box10542_7_gram0_left_eq box10542_7_gram0_right_eq box10542_7_gram1_checked box10542_7_gram10_checked

def box10542_7 : CoherenceTree 12 := .box box10542_7_gram0

theorem box10542_7_checked : box10542_7.withAngles row10542Pattern row10542Orientation.signs row10542Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10542Pattern) (s := row10542Orientation.signs) (cuts := row10542Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box10542_7_gram0)
    box10542_7_start_eq box10542_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
