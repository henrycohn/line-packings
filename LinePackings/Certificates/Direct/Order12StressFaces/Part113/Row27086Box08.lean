module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27086Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27086Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27086 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27086_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27086Pattern row27086Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box27086_8_start : Option (Grid 12) := box27086_8_startRows.map Grid.ofRows
private theorem box27086_8_start_eq : (some (angleStart row27086Pattern row27086Cuts (206743370393976, 207112806300908))) = box27086_8_start := by decide +kernel

private def box27086_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_8_start.bind (run row27086Orientation.signs 13 0xa2533210215064baa0b4a573a043b05260528491809190415021))).map Grid.toRows)
private def box27086_8_gram0_run0 : Option (Grid 12) := box27086_8_gram0_run0Rows.map Grid.ofRows
private theorem box27086_8_gram0_run0_eq : (box27086_8_start.bind (run row27086Orientation.signs 13 0xa2533210215064baa0b4a573a043b05260528491809190415021)) = box27086_8_gram0_run0 := by decide +kernel

private theorem box27086_8_gram0_run : box27086_8_start.bind (run row27086Orientation.signs 13 0xa2533210215064baa0b4a573a043b05260528491809190415021) = box27086_8_gram0_run0 :=
  box27086_8_gram0_run0_eq

private def box27086_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_8_gram0_run0 0 0 0 6 (117145109902677) false).map Grid.toRows)
private def box27086_8_gram0_left : Option (Grid 12) := box27086_8_gram0_leftRows.map Grid.ofRows
private theorem box27086_8_gram0_left_eq : splitChild? row27086Orientation.signs box27086_8_gram0_run0 0 0 0 6 (117145109902677) false = box27086_8_gram0_left := by decide +kernel

private def box27086_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_8_gram0_run0 0 0 0 6 (117145109902677) true).map Grid.toRows)
private def box27086_8_gram0_right : Option (Grid 12) := box27086_8_gram0_rightRows.map Grid.ofRows
private theorem box27086_8_gram0_right_eq : splitChild? row27086Orientation.signs box27086_8_gram0_run0 0 0 0 6 (117145109902677) true = box27086_8_gram0_right := by decide +kernel

private def box27086_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_8_gram0_left.bind (run row27086Orientation.signs 6 0x80a3a062a253321021909062))).map Grid.toRows)
private def box27086_8_gram1_run0 : Option (Grid 12) := box27086_8_gram1_run0Rows.map Grid.ofRows
private theorem box27086_8_gram1_run0_eq : (box27086_8_gram0_left.bind (run row27086Orientation.signs 6 0x80a3a062a253321021909062)) = box27086_8_gram1_run0 := by decide +kernel

private theorem box27086_8_gram1_run : box27086_8_gram0_left.bind (run row27086Orientation.signs 6 0x80a3a062a253321021909062) = box27086_8_gram1_run0 :=
  box27086_8_gram1_run0_eq

private def box27086_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_8_gram1_run0 0 0 4 6 (-129366020148848) false).map Grid.toRows)
private def box27086_8_gram1_left : Option (Grid 12) := box27086_8_gram1_leftRows.map Grid.ofRows
private theorem box27086_8_gram1_left_eq : splitChild? row27086Orientation.signs box27086_8_gram1_run0 0 0 4 6 (-129366020148848) false = box27086_8_gram1_left := by decide +kernel

private def box27086_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_8_gram1_run0 0 0 4 6 (-129366020148848) true).map Grid.toRows)
private def box27086_8_gram1_right : Option (Grid 12) := box27086_8_gram1_rightRows.map Grid.ofRows
private theorem box27086_8_gram1_right_eq : splitChild? row27086Orientation.signs box27086_8_gram1_run0 0 0 4 6 (-129366020148848) true = box27086_8_gram1_right := by decide +kernel

private def box27086_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_8_gram1_left.bind (run row27086Orientation.signs 22 0x806480a3a062869186a084a064a084906180a260a3408130612090b6a086b0a460a480a3a062614080a660a4))).map Grid.toRows)
private def box27086_8_gram2_run0 : Option (Grid 12) := box27086_8_gram2_run0Rows.map Grid.ofRows
private theorem box27086_8_gram2_run0_eq : (box27086_8_gram1_left.bind (run row27086Orientation.signs 22 0x806480a3a062869186a084a064a084906180a260a3408130612090b6a086b0a460a480a3a062614080a660a4)) = box27086_8_gram2_run0 := by decide +kernel

private theorem box27086_8_gram2_run : box27086_8_gram1_left.bind (run row27086Orientation.signs 22 0x806480a3a062869186a084a064a084906180a260a3408130612090b6a086b0a460a480a3a062614080a660a4) = box27086_8_gram2_run0 :=
  box27086_8_gram2_run0_eq

def box27086_8_gram2 : Tree 12 := .close 22 0x806480a3a062869186a084a064a084906180a260a3408130612090b6a086b0a460a480a3a062614080a660a4
private theorem box27086_8_gram2_checked : box27086_8_gram2.checkToFrom row27086Orientation.signs (fun _ => false) box27086_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box27086_8_gram2_run (by decide +kernel)

private def box27086_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_8_gram1_right.bind (run row27086Orientation.signs 3 0x806480438460))).map Grid.toRows)
private def box27086_8_gram3_run0 : Option (Grid 12) := box27086_8_gram3_run0Rows.map Grid.ofRows
private theorem box27086_8_gram3_run0_eq : (box27086_8_gram1_right.bind (run row27086Orientation.signs 3 0x806480438460)) = box27086_8_gram3_run0 := by decide +kernel

private theorem box27086_8_gram3_run : box27086_8_gram1_right.bind (run row27086Orientation.signs 3 0x806480438460) = box27086_8_gram3_run0 :=
  box27086_8_gram3_run0_eq

def box27086_8_gram3 : Tree 12 := .close 3 0x806480438460
private theorem box27086_8_gram3_checked : box27086_8_gram3.checkToFrom row27086Orientation.signs (fun _ => false) box27086_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box27086_8_gram3_run (by decide +kernel)

def box27086_8_gram1 : Tree 12 := .split 6 0x80a3a062a253321021909062 4 6 (-129366020148848) box27086_8_gram2 box27086_8_gram3
private theorem box27086_8_gram1_checked : box27086_8_gram1.checkToFrom row27086Orientation.signs (fun _ => false) box27086_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box27086_8_gram1_run box27086_8_gram1_left_eq box27086_8_gram1_right_eq box27086_8_gram2_checked box27086_8_gram3_checked

private def box27086_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_8_gram0_right.bind (run row27086Orientation.signs 3 0xb0a4b062a062))).map Grid.toRows)
private def box27086_8_gram4_run0 : Option (Grid 12) := box27086_8_gram4_run0Rows.map Grid.ofRows
private theorem box27086_8_gram4_run0_eq : (box27086_8_gram0_right.bind (run row27086Orientation.signs 3 0xb0a4b062a062)) = box27086_8_gram4_run0 := by decide +kernel

private theorem box27086_8_gram4_run : box27086_8_gram0_right.bind (run row27086Orientation.signs 3 0xb0a4b062a062) = box27086_8_gram4_run0 :=
  box27086_8_gram4_run0_eq

private def box27086_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_8_gram4_run0 0 0 4 6 (-129366020148848) false).map Grid.toRows)
private def box27086_8_gram4_left : Option (Grid 12) := box27086_8_gram4_leftRows.map Grid.ofRows
private theorem box27086_8_gram4_left_eq : splitChild? row27086Orientation.signs box27086_8_gram4_run0 0 0 4 6 (-129366020148848) false = box27086_8_gram4_left := by decide +kernel

private def box27086_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_8_gram4_run0 0 0 4 6 (-129366020148848) true).map Grid.toRows)
private def box27086_8_gram4_right : Option (Grid 12) := box27086_8_gram4_rightRows.map Grid.ofRows
private theorem box27086_8_gram4_right_eq : splitChild? row27086Orientation.signs box27086_8_gram4_run0 0 0 4 6 (-129366020148848) true = box27086_8_gram4_right := by decide +kernel

private def box27086_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_8_gram4_left.bind (run row27086Orientation.signs 1 0x42a6))).map Grid.toRows)
private def box27086_8_gram5_run0 : Option (Grid 12) := box27086_8_gram5_run0Rows.map Grid.ofRows
private theorem box27086_8_gram5_run0_eq : (box27086_8_gram4_left.bind (run row27086Orientation.signs 1 0x42a6)) = box27086_8_gram5_run0 := by decide +kernel

private theorem box27086_8_gram5_run : box27086_8_gram4_left.bind (run row27086Orientation.signs 1 0x42a6) = box27086_8_gram5_run0 :=
  box27086_8_gram5_run0_eq

private def box27086_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_8_gram5_run0 0 0 0 6 (162128958101792) false).map Grid.toRows)
private def box27086_8_gram5_left : Option (Grid 12) := box27086_8_gram5_leftRows.map Grid.ofRows
private theorem box27086_8_gram5_left_eq : splitChild? row27086Orientation.signs box27086_8_gram5_run0 0 0 0 6 (162128958101792) false = box27086_8_gram5_left := by decide +kernel

private def box27086_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_8_gram5_run0 0 0 0 6 (162128958101792) true).map Grid.toRows)
private def box27086_8_gram5_right : Option (Grid 12) := box27086_8_gram5_rightRows.map Grid.ofRows
private theorem box27086_8_gram5_right_eq : splitChild? row27086Orientation.signs box27086_8_gram5_run0 0 0 0 6 (162128958101792) true = box27086_8_gram5_right := by decide +kernel

private def box27086_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_8_gram5_left.bind (run row27086Orientation.signs 16 0x3210324021404230321042a63294423164a093a02190a940a34090b6b0a4a062))).map Grid.toRows)
private def box27086_8_gram6_run0 : Option (Grid 12) := box27086_8_gram6_run0Rows.map Grid.ofRows
private theorem box27086_8_gram6_run0_eq : (box27086_8_gram5_left.bind (run row27086Orientation.signs 16 0x3210324021404230321042a63294423164a093a02190a940a34090b6b0a4a062)) = box27086_8_gram6_run0 := by decide +kernel

private theorem box27086_8_gram6_run : box27086_8_gram5_left.bind (run row27086Orientation.signs 16 0x3210324021404230321042a63294423164a093a02190a940a34090b6b0a4a062) = box27086_8_gram6_run0 :=
  box27086_8_gram6_run0_eq

def box27086_8_gram6 : Tree 12 := .close 16 0x3210324021404230321042a63294423164a093a02190a940a34090b6b0a4a062
private theorem box27086_8_gram6_checked : box27086_8_gram6.checkToFrom row27086Orientation.signs (fun _ => false) box27086_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box27086_8_gram6_run (by decide +kernel)

private def box27086_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_8_gram5_right.bind (run row27086Orientation.signs 5 0x32104231216061406120))).map Grid.toRows)
private def box27086_8_gram7_run0 : Option (Grid 12) := box27086_8_gram7_run0Rows.map Grid.ofRows
private theorem box27086_8_gram7_run0_eq : (box27086_8_gram5_right.bind (run row27086Orientation.signs 5 0x32104231216061406120)) = box27086_8_gram7_run0 := by decide +kernel

private theorem box27086_8_gram7_run : box27086_8_gram5_right.bind (run row27086Orientation.signs 5 0x32104231216061406120) = box27086_8_gram7_run0 :=
  box27086_8_gram7_run0_eq

private def box27086_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_8_gram7_run0 0 0 4 6 (-168239413224878) false).map Grid.toRows)
private def box27086_8_gram7_left : Option (Grid 12) := box27086_8_gram7_leftRows.map Grid.ofRows
private theorem box27086_8_gram7_left_eq : splitChild? row27086Orientation.signs box27086_8_gram7_run0 0 0 4 6 (-168239413224878) false = box27086_8_gram7_left := by decide +kernel

private def box27086_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_8_gram7_run0 0 0 4 6 (-168239413224878) true).map Grid.toRows)
private def box27086_8_gram7_right : Option (Grid 12) := box27086_8_gram7_rightRows.map Grid.ofRows
private theorem box27086_8_gram7_right_eq : splitChild? row27086Orientation.signs box27086_8_gram7_run0 0 0 4 6 (-168239413224878) true = box27086_8_gram7_right := by decide +kernel

private def box27086_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_8_gram7_left.bind (run row27086Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27086_8_gram8_run0 : Option (Grid 12) := box27086_8_gram8_run0Rows.map Grid.ofRows
private theorem box27086_8_gram8_run0_eq : (box27086_8_gram7_left.bind (run row27086Orientation.signs 1 0x6041)) = box27086_8_gram8_run0 := by decide +kernel

private theorem box27086_8_gram8_run : box27086_8_gram7_left.bind (run row27086Orientation.signs 1 0x6041) = box27086_8_gram8_run0 :=
  box27086_8_gram8_run0_eq

def box27086_8_gram8 : Tree 12 := .close 1 0x6041
private theorem box27086_8_gram8_checked : box27086_8_gram8.checkToFrom row27086Orientation.signs (fun _ => false) box27086_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box27086_8_gram8_run (by decide +kernel)

private def box27086_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_8_gram7_right.bind (run row27086Orientation.signs 10 0x4230321042a6a2b4329442319321214042a6b496))).map Grid.toRows)
private def box27086_8_gram9_run0 : Option (Grid 12) := box27086_8_gram9_run0Rows.map Grid.ofRows
private theorem box27086_8_gram9_run0_eq : (box27086_8_gram7_right.bind (run row27086Orientation.signs 10 0x4230321042a6a2b4329442319321214042a6b496)) = box27086_8_gram9_run0 := by decide +kernel

private theorem box27086_8_gram9_run : box27086_8_gram7_right.bind (run row27086Orientation.signs 10 0x4230321042a6a2b4329442319321214042a6b496) = box27086_8_gram9_run0 :=
  box27086_8_gram9_run0_eq

def box27086_8_gram9 : Tree 12 := .close 10 0x4230321042a6a2b4329442319321214042a6b496
private theorem box27086_8_gram9_checked : box27086_8_gram9.checkToFrom row27086Orientation.signs (fun _ => false) box27086_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box27086_8_gram9_run (by decide +kernel)

def box27086_8_gram7 : Tree 12 := .split 5 0x32104231216061406120 4 6 (-168239413224878) box27086_8_gram8 box27086_8_gram9
private theorem box27086_8_gram7_checked : box27086_8_gram7.checkToFrom row27086Orientation.signs (fun _ => false) box27086_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box27086_8_gram7_run box27086_8_gram7_left_eq box27086_8_gram7_right_eq box27086_8_gram8_checked box27086_8_gram9_checked

def box27086_8_gram5 : Tree 12 := .split 1 0x42a6 0 6 (162128958101792) box27086_8_gram6 box27086_8_gram7
private theorem box27086_8_gram5_checked : box27086_8_gram5.checkToFrom row27086Orientation.signs (fun _ => false) box27086_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box27086_8_gram5_run box27086_8_gram5_left_eq box27086_8_gram5_right_eq box27086_8_gram6_checked box27086_8_gram7_checked

private def box27086_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_8_gram4_right.bind (run row27086Orientation.signs 1 0xa964))).map Grid.toRows)
private def box27086_8_gram10_run0 : Option (Grid 12) := box27086_8_gram10_run0Rows.map Grid.ofRows
private theorem box27086_8_gram10_run0_eq : (box27086_8_gram4_right.bind (run row27086Orientation.signs 1 0xa964)) = box27086_8_gram10_run0 := by decide +kernel

private theorem box27086_8_gram10_run : box27086_8_gram4_right.bind (run row27086Orientation.signs 1 0xa964) = box27086_8_gram10_run0 :=
  box27086_8_gram10_run0_eq

private def box27086_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_8_gram10_run0 0 0 0 6 (162128958101792) false).map Grid.toRows)
private def box27086_8_gram10_left : Option (Grid 12) := box27086_8_gram10_leftRows.map Grid.ofRows
private theorem box27086_8_gram10_left_eq : splitChild? row27086Orientation.signs box27086_8_gram10_run0 0 0 0 6 (162128958101792) false = box27086_8_gram10_left := by decide +kernel

private def box27086_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_8_gram10_run0 0 0 0 6 (162128958101792) true).map Grid.toRows)
private def box27086_8_gram10_right : Option (Grid 12) := box27086_8_gram10_rightRows.map Grid.ofRows
private theorem box27086_8_gram10_right_eq : splitChild? row27086Orientation.signs box27086_8_gram10_run0 0 0 0 6 (162128958101792) true = box27086_8_gram10_right := by decide +kernel

private def box27086_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_8_gram10_left.bind (run row27086Orientation.signs 6 0x40a6a09660b4b0a490a4a062))).map Grid.toRows)
private def box27086_8_gram11_run0 : Option (Grid 12) := box27086_8_gram11_run0Rows.map Grid.ofRows
private theorem box27086_8_gram11_run0_eq : (box27086_8_gram10_left.bind (run row27086Orientation.signs 6 0x40a6a09660b4b0a490a4a062)) = box27086_8_gram11_run0 := by decide +kernel

private theorem box27086_8_gram11_run : box27086_8_gram10_left.bind (run row27086Orientation.signs 6 0x40a6a09660b4b0a490a4a062) = box27086_8_gram11_run0 :=
  box27086_8_gram11_run0_eq

def box27086_8_gram11 : Tree 12 := .close 6 0x40a6a09660b4b0a490a4a062
private theorem box27086_8_gram11_checked : box27086_8_gram11.checkToFrom row27086Orientation.signs (fun _ => false) box27086_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box27086_8_gram11_run (by decide +kernel)

private def box27086_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_8_gram10_right.bind (run row27086Orientation.signs 6 0xa2533210219090a490b66120))).map Grid.toRows)
private def box27086_8_gram12_run0 : Option (Grid 12) := box27086_8_gram12_run0Rows.map Grid.ofRows
private theorem box27086_8_gram12_run0_eq : (box27086_8_gram10_right.bind (run row27086Orientation.signs 6 0xa2533210219090a490b66120)) = box27086_8_gram12_run0 := by decide +kernel

private theorem box27086_8_gram12_run : box27086_8_gram10_right.bind (run row27086Orientation.signs 6 0xa2533210219090a490b66120) = box27086_8_gram12_run0 :=
  box27086_8_gram12_run0_eq

private def box27086_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_8_gram12_run0 0 0 4 6 (-90492627072818) false).map Grid.toRows)
private def box27086_8_gram12_left : Option (Grid 12) := box27086_8_gram12_leftRows.map Grid.ofRows
private theorem box27086_8_gram12_left_eq : splitChild? row27086Orientation.signs box27086_8_gram12_run0 0 0 4 6 (-90492627072818) false = box27086_8_gram12_left := by decide +kernel

private def box27086_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_8_gram12_run0 0 0 4 6 (-90492627072818) true).map Grid.toRows)
private def box27086_8_gram12_right : Option (Grid 12) := box27086_8_gram12_rightRows.map Grid.ofRows
private theorem box27086_8_gram12_right_eq : splitChild? row27086Orientation.signs box27086_8_gram12_run0 0 0 4 6 (-90492627072818) true = box27086_8_gram12_right := by decide +kernel

private def box27086_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_8_gram12_left.bind (run row27086Orientation.signs 8 0x3240429742a6a253324097a842a6a964))).map Grid.toRows)
private def box27086_8_gram13_run0 : Option (Grid 12) := box27086_8_gram13_run0Rows.map Grid.ofRows
private theorem box27086_8_gram13_run0_eq : (box27086_8_gram12_left.bind (run row27086Orientation.signs 8 0x3240429742a6a253324097a842a6a964)) = box27086_8_gram13_run0 := by decide +kernel

private theorem box27086_8_gram13_run : box27086_8_gram12_left.bind (run row27086Orientation.signs 8 0x3240429742a6a253324097a842a6a964) = box27086_8_gram13_run0 :=
  box27086_8_gram13_run0_eq

private def box27086_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_8_gram13_run0 0 0 0 6 (184620882201350) false).map Grid.toRows)
private def box27086_8_gram13_left : Option (Grid 12) := box27086_8_gram13_leftRows.map Grid.ofRows
private theorem box27086_8_gram13_left_eq : splitChild? row27086Orientation.signs box27086_8_gram13_run0 0 0 0 6 (184620882201350) false = box27086_8_gram13_left := by decide +kernel

private def box27086_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27086Orientation.signs box27086_8_gram13_run0 0 0 0 6 (184620882201350) true).map Grid.toRows)
private def box27086_8_gram13_right : Option (Grid 12) := box27086_8_gram13_rightRows.map Grid.ofRows
private theorem box27086_8_gram13_right_eq : splitChild? row27086Orientation.signs box27086_8_gram13_run0 0 0 0 6 (184620882201350) true = box27086_8_gram13_right := by decide +kernel

private def box27086_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_8_gram13_left.bind (run row27086Orientation.signs 4 0x4321426021606140))).map Grid.toRows)
private def box27086_8_gram14_run0 : Option (Grid 12) := box27086_8_gram14_run0Rows.map Grid.ofRows
private theorem box27086_8_gram14_run0_eq : (box27086_8_gram13_left.bind (run row27086Orientation.signs 4 0x4321426021606140)) = box27086_8_gram14_run0 := by decide +kernel

private theorem box27086_8_gram14_run : box27086_8_gram13_left.bind (run row27086Orientation.signs 4 0x4321426021606140) = box27086_8_gram14_run0 :=
  box27086_8_gram14_run0_eq

def box27086_8_gram14 : Tree 12 := .close 4 0x4321426021606140
private theorem box27086_8_gram14_checked : box27086_8_gram14.checkToFrom row27086Orientation.signs (fun _ => false) box27086_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box27086_8_gram14_run (by decide +kernel)

private def box27086_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_8_gram13_right.bind (run row27086Orientation.signs 6 0x314232414231216061406120))).map Grid.toRows)
private def box27086_8_gram15_run0 : Option (Grid 12) := box27086_8_gram15_run0Rows.map Grid.ofRows
private theorem box27086_8_gram15_run0_eq : (box27086_8_gram13_right.bind (run row27086Orientation.signs 6 0x314232414231216061406120)) = box27086_8_gram15_run0 := by decide +kernel

private theorem box27086_8_gram15_run : box27086_8_gram13_right.bind (run row27086Orientation.signs 6 0x314232414231216061406120) = box27086_8_gram15_run0 :=
  box27086_8_gram15_run0_eq

def box27086_8_gram15 : Tree 12 := .close 6 0x314232414231216061406120
private theorem box27086_8_gram15_checked : box27086_8_gram15.checkToFrom row27086Orientation.signs (fun _ => false) box27086_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box27086_8_gram15_run (by decide +kernel)

def box27086_8_gram13 : Tree 12 := .split 8 0x3240429742a6a253324097a842a6a964 0 6 (184620882201350) box27086_8_gram14 box27086_8_gram15
private theorem box27086_8_gram13_checked : box27086_8_gram13.checkToFrom row27086Orientation.signs (fun _ => false) box27086_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box27086_8_gram13_run box27086_8_gram13_left_eq box27086_8_gram13_right_eq box27086_8_gram14_checked box27086_8_gram15_checked

private def box27086_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27086_8_gram12_right.bind (run row27086Orientation.signs 20 0xb064604242312190b460914064a8429797a6b4a690a684964296b096b0a490a4a094ba64a964a062))).map Grid.toRows)
private def box27086_8_gram16_run0 : Option (Grid 12) := box27086_8_gram16_run0Rows.map Grid.ofRows
private theorem box27086_8_gram16_run0_eq : (box27086_8_gram12_right.bind (run row27086Orientation.signs 20 0xb064604242312190b460914064a8429797a6b4a690a684964296b096b0a490a4a094ba64a964a062)) = box27086_8_gram16_run0 := by decide +kernel

private theorem box27086_8_gram16_run : box27086_8_gram12_right.bind (run row27086Orientation.signs 20 0xb064604242312190b460914064a8429797a6b4a690a684964296b096b0a490a4a094ba64a964a062) = box27086_8_gram16_run0 :=
  box27086_8_gram16_run0_eq

def box27086_8_gram16 : Tree 12 := .close 20 0xb064604242312190b460914064a8429797a6b4a690a684964296b096b0a490a4a094ba64a964a062
private theorem box27086_8_gram16_checked : box27086_8_gram16.checkToFrom row27086Orientation.signs (fun _ => false) box27086_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box27086_8_gram16_run (by decide +kernel)

def box27086_8_gram12 : Tree 12 := .split 6 0xa2533210219090a490b66120 4 6 (-90492627072818) box27086_8_gram13 box27086_8_gram16
private theorem box27086_8_gram12_checked : box27086_8_gram12.checkToFrom row27086Orientation.signs (fun _ => false) box27086_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box27086_8_gram12_run box27086_8_gram12_left_eq box27086_8_gram12_right_eq box27086_8_gram13_checked box27086_8_gram16_checked

def box27086_8_gram10 : Tree 12 := .split 1 0xa964 0 6 (162128958101792) box27086_8_gram11 box27086_8_gram12
private theorem box27086_8_gram10_checked : box27086_8_gram10.checkToFrom row27086Orientation.signs (fun _ => false) box27086_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box27086_8_gram10_run box27086_8_gram10_left_eq box27086_8_gram10_right_eq box27086_8_gram11_checked box27086_8_gram12_checked

def box27086_8_gram4 : Tree 12 := .split 3 0xb0a4b062a062 4 6 (-129366020148848) box27086_8_gram5 box27086_8_gram10
private theorem box27086_8_gram4_checked : box27086_8_gram4.checkToFrom row27086Orientation.signs (fun _ => false) box27086_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27086_8_gram4_run box27086_8_gram4_left_eq box27086_8_gram4_right_eq box27086_8_gram5_checked box27086_8_gram10_checked

def box27086_8_gram0 : Tree 12 := .split 13 0xa2533210215064baa0b4a573a043b05260528491809190415021 0 6 (117145109902677) box27086_8_gram1 box27086_8_gram4
private theorem box27086_8_gram0_checked : box27086_8_gram0.checkToFrom row27086Orientation.signs (fun _ => false) box27086_8_start = true :=
  Tree.checkToFrom_split_eq box27086_8_gram0_run box27086_8_gram0_left_eq box27086_8_gram0_right_eq box27086_8_gram1_checked box27086_8_gram4_checked

def box27086_8 : CoherenceTree 12 := .box box27086_8_gram0

theorem box27086_8_checked : box27086_8.withAngles row27086Pattern row27086Orientation.signs row27086Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27086Pattern) (s := row27086Orientation.signs) (cuts := row27086Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27086_8_gram0)
    box27086_8_start_eq box27086_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
