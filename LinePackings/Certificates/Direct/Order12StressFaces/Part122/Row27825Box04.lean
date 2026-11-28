module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27825Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27825Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27825 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27825_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27825Pattern row27825Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box27825_4_start : Option (Grid 12) := box27825_4_startRows.map Grid.ofRows
private theorem box27825_4_start_eq : (some (angleStart row27825Pattern row27825Cuts (205265626766245, 205635062673177))) = box27825_4_start := by decide +kernel

private def box27825_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_4_start.bind (run row27825Orientation.signs 8 0xa28121503210a04150212150a1849184))).map Grid.toRows)
private def box27825_4_gram0_run0 : Option (Grid 12) := box27825_4_gram0_run0Rows.map Grid.ofRows
private theorem box27825_4_gram0_run0_eq : (box27825_4_start.bind (run row27825Orientation.signs 8 0xa28121503210a04150212150a1849184)) = box27825_4_gram0_run0 := by decide +kernel

private theorem box27825_4_gram0_run : box27825_4_start.bind (run row27825Orientation.signs 8 0xa28121503210a04150212150a1849184) = box27825_4_gram0_run0 :=
  box27825_4_gram0_run0_eq

private def box27825_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_4_gram0_run0 0 0 0 7 (111770001300543) false).map Grid.toRows)
private def box27825_4_gram0_left : Option (Grid 12) := box27825_4_gram0_leftRows.map Grid.ofRows
private theorem box27825_4_gram0_left_eq : splitChild? row27825Orientation.signs box27825_4_gram0_run0 0 0 0 7 (111770001300543) false = box27825_4_gram0_left := by decide +kernel

private def box27825_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_4_gram0_run0 0 0 0 7 (111770001300543) true).map Grid.toRows)
private def box27825_4_gram0_right : Option (Grid 12) := box27825_4_gram0_rightRows.map Grid.ofRows
private theorem box27825_4_gram0_right_eq : splitChild? row27825Orientation.signs box27825_4_gram0_run0 0 0 0 7 (111770001300543) true = box27825_4_gram0_right := by decide +kernel

private theorem box27825_4_gram1_run : box27825_4_gram0_left.bind (run row27825Orientation.signs 0 0x0) = box27825_4_gram0_left :=
  run_from_zero row27825Orientation.signs 0 box27825_4_gram0_left

private def box27825_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_4_gram0_left 0 0 0 8 (114066519206825) false).map Grid.toRows)
private def box27825_4_gram1_left : Option (Grid 12) := box27825_4_gram1_leftRows.map Grid.ofRows
private theorem box27825_4_gram1_left_eq : splitChild? row27825Orientation.signs box27825_4_gram0_left 0 0 0 8 (114066519206825) false = box27825_4_gram1_left := by decide +kernel

private def box27825_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_4_gram0_left 0 0 0 8 (114066519206825) true).map Grid.toRows)
private def box27825_4_gram1_right : Option (Grid 12) := box27825_4_gram1_rightRows.map Grid.ofRows
private theorem box27825_4_gram1_right_eq : splitChild? row27825Orientation.signs box27825_4_gram0_left 0 0 0 8 (114066519206825) true = box27825_4_gram1_right := by decide +kernel

private def box27825_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_4_gram1_left.bind (run row27825Orientation.signs 1 0xa081))).map Grid.toRows)
private def box27825_4_gram2_run0 : Option (Grid 12) := box27825_4_gram2_run0Rows.map Grid.ofRows
private theorem box27825_4_gram2_run0_eq : (box27825_4_gram1_left.bind (run row27825Orientation.signs 1 0xa081)) = box27825_4_gram2_run0 := by decide +kernel

private theorem box27825_4_gram2_run : box27825_4_gram1_left.bind (run row27825Orientation.signs 1 0xa081) = box27825_4_gram2_run0 :=
  box27825_4_gram2_run0_eq

private def box27825_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_4_gram2_run0 0 0 0 7 (64837470614226) false).map Grid.toRows)
private def box27825_4_gram2_left : Option (Grid 12) := box27825_4_gram2_leftRows.map Grid.ofRows
private theorem box27825_4_gram2_left_eq : splitChild? row27825Orientation.signs box27825_4_gram2_run0 0 0 0 7 (64837470614226) false = box27825_4_gram2_left := by decide +kernel

private def box27825_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_4_gram2_run0 0 0 0 7 (64837470614226) true).map Grid.toRows)
private def box27825_4_gram2_right : Option (Grid 12) := box27825_4_gram2_rightRows.map Grid.ofRows
private theorem box27825_4_gram2_right_eq : splitChild? row27825Orientation.signs box27825_4_gram2_run0 0 0 0 7 (64837470614226) true = box27825_4_gram2_right := by decide +kernel

private def box27825_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_4_gram2_left.bind (run row27825Orientation.signs 4 0x841040a880a4a072))).map Grid.toRows)
private def box27825_4_gram3_run0 : Option (Grid 12) := box27825_4_gram3_run0Rows.map Grid.ofRows
private theorem box27825_4_gram3_run0_eq : (box27825_4_gram2_left.bind (run row27825Orientation.signs 4 0x841040a880a4a072)) = box27825_4_gram3_run0 := by decide +kernel

private theorem box27825_4_gram3_run : box27825_4_gram2_left.bind (run row27825Orientation.signs 4 0x841040a880a4a072) = box27825_4_gram3_run0 :=
  box27825_4_gram3_run0_eq

def box27825_4_gram3 : Tree 12 := .close 4 0x841040a880a4a072
private theorem box27825_4_gram3_checked : box27825_4_gram3.checkToFrom row27825Orientation.signs (fun _ => false) box27825_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box27825_4_gram3_run (by decide +kernel)

private def box27825_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_4_gram2_right.bind (run row27825Orientation.signs 1 0xa072))).map Grid.toRows)
private def box27825_4_gram4_run0 : Option (Grid 12) := box27825_4_gram4_run0Rows.map Grid.ofRows
private theorem box27825_4_gram4_run0_eq : (box27825_4_gram2_right.bind (run row27825Orientation.signs 1 0xa072)) = box27825_4_gram4_run0 := by decide +kernel

private theorem box27825_4_gram4_run : box27825_4_gram2_right.bind (run row27825Orientation.signs 1 0xa072) = box27825_4_gram4_run0 :=
  box27825_4_gram4_run0_eq

def box27825_4_gram4 : Tree 12 := .close 1 0xa072
private theorem box27825_4_gram4_checked : box27825_4_gram4.checkToFrom row27825Orientation.signs (fun _ => false) box27825_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box27825_4_gram4_run (by decide +kernel)

def box27825_4_gram2 : Tree 12 := .split 1 0xa081 0 7 (64837470614226) box27825_4_gram3 box27825_4_gram4
private theorem box27825_4_gram2_checked : box27825_4_gram2.checkToFrom row27825Orientation.signs (fun _ => false) box27825_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box27825_4_gram2_run box27825_4_gram2_left_eq box27825_4_gram2_right_eq box27825_4_gram3_checked box27825_4_gram4_checked

private theorem box27825_4_gram5_run : box27825_4_gram1_right.bind (run row27825Orientation.signs 0 0x0) = box27825_4_gram1_right :=
  run_from_zero row27825Orientation.signs 0 box27825_4_gram1_right

private def box27825_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_4_gram1_right 0 0 0 7 (64837470614226) false).map Grid.toRows)
private def box27825_4_gram5_left : Option (Grid 12) := box27825_4_gram5_leftRows.map Grid.ofRows
private theorem box27825_4_gram5_left_eq : splitChild? row27825Orientation.signs box27825_4_gram1_right 0 0 0 7 (64837470614226) false = box27825_4_gram5_left := by decide +kernel

private def box27825_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_4_gram1_right 0 0 0 7 (64837470614226) true).map Grid.toRows)
private def box27825_4_gram5_right : Option (Grid 12) := box27825_4_gram5_rightRows.map Grid.ofRows
private theorem box27825_4_gram5_right_eq : splitChild? row27825Orientation.signs box27825_4_gram1_right 0 0 0 7 (64837470614226) true = box27825_4_gram5_right := by decide +kernel

private def box27825_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_4_gram5_left.bind (run row27825Orientation.signs 32 0xa094a984a931a92184a084909180a87092308130a31040a880a780a4a184a0849083a981a8219180a370813021307320321080a780a4a084928390832130321040a880a780a4a084a37282a1a281213080a780a4a0848073a07232707320))).map Grid.toRows)
private def box27825_4_gram6_run0 : Option (Grid 12) := box27825_4_gram6_run0Rows.map Grid.ofRows
private theorem box27825_4_gram6_run0_eq : (box27825_4_gram5_left.bind (run row27825Orientation.signs 32 0xa094a984a931a92184a084909180a87092308130a31040a880a780a4a184a0849083a981a8219180a370813021307320321080a780a4a084928390832130321040a880a780a4a084a37282a1a281213080a780a4a0848073a07232707320)) = box27825_4_gram6_run0 := by decide +kernel

private def box27825_4_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_4_gram6_run0.bind (run row27825Orientation.signs 15 0xa094a984a931a92184a084909180a87092308130a31040a880a780a4a184))).map Grid.toRows)
private def box27825_4_gram6_run32 : Option (Grid 12) := box27825_4_gram6_run32Rows.map Grid.ofRows
private theorem box27825_4_gram6_run32_eq : (box27825_4_gram6_run0.bind (run row27825Orientation.signs 15 0xa094a984a931a92184a084909180a87092308130a31040a880a780a4a184)) = box27825_4_gram6_run32 := by decide +kernel

private theorem box27825_4_gram6_run : box27825_4_gram5_left.bind (run row27825Orientation.signs 47 0xa094a984a931a92184a084909180a87092308130a31040a880a780a4a184a0849083a981a8219180a370813021307320321080a780a4a084928390832130321040a880a780a4a084a37282a1a281213080a780a4a0848073a07232707320) = box27825_4_gram6_run32 :=
  run_from_eq row27825Orientation.signs 32 15 0xa094a984a931a92184a084909180a87092308130a31040a880a780a4a184a0849083a981a8219180a370813021307320321080a780a4a084928390832130321040a880a780a4a084a37282a1a281213080a780a4a0848073a07232707320 box27825_4_gram6_run0_eq (box27825_4_gram6_run32_eq)

def box27825_4_gram6 : Tree 12 := .close 47 0xa094a984a931a92184a084909180a87092308130a31040a880a780a4a184a0849083a981a8219180a370813021307320321080a780a4a084928390832130321040a880a780a4a084a37282a1a281213080a780a4a0848073a07232707320
private theorem box27825_4_gram6_checked : box27825_4_gram6.checkToFrom row27825Orientation.signs (fun _ => false) box27825_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box27825_4_gram6_run (by decide +kernel)

private def box27825_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_4_gram5_right.bind (run row27825Orientation.signs 4 0x841040a8a084a072))).map Grid.toRows)
private def box27825_4_gram7_run0 : Option (Grid 12) := box27825_4_gram7_run0Rows.map Grid.ofRows
private theorem box27825_4_gram7_run0_eq : (box27825_4_gram5_right.bind (run row27825Orientation.signs 4 0x841040a8a084a072)) = box27825_4_gram7_run0 := by decide +kernel

private theorem box27825_4_gram7_run : box27825_4_gram5_right.bind (run row27825Orientation.signs 4 0x841040a8a084a072) = box27825_4_gram7_run0 :=
  box27825_4_gram7_run0_eq

def box27825_4_gram7 : Tree 12 := .close 4 0x841040a8a084a072
private theorem box27825_4_gram7_checked : box27825_4_gram7.checkToFrom row27825Orientation.signs (fun _ => false) box27825_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box27825_4_gram7_run (by decide +kernel)

def box27825_4_gram5 : Tree 12 := .split 0 0x0 0 7 (64837470614226) box27825_4_gram6 box27825_4_gram7
private theorem box27825_4_gram5_checked : box27825_4_gram5.checkToFrom row27825Orientation.signs (fun _ => false) box27825_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box27825_4_gram5_run box27825_4_gram5_left_eq box27825_4_gram5_right_eq box27825_4_gram6_checked box27825_4_gram7_checked

def box27825_4_gram1 : Tree 12 := .split 0 0x0 0 8 (114066519206825) box27825_4_gram2 box27825_4_gram5
private theorem box27825_4_gram1_checked : box27825_4_gram1.checkToFrom row27825Orientation.signs (fun _ => false) box27825_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27825_4_gram1_run box27825_4_gram1_left_eq box27825_4_gram1_right_eq box27825_4_gram2_checked box27825_4_gram5_checked

private def box27825_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_4_gram0_right.bind (run row27825Orientation.signs 1 0xa072))).map Grid.toRows)
private def box27825_4_gram8_run0 : Option (Grid 12) := box27825_4_gram8_run0Rows.map Grid.ofRows
private theorem box27825_4_gram8_run0_eq : (box27825_4_gram0_right.bind (run row27825Orientation.signs 1 0xa072)) = box27825_4_gram8_run0 := by decide +kernel

private theorem box27825_4_gram8_run : box27825_4_gram0_right.bind (run row27825Orientation.signs 1 0xa072) = box27825_4_gram8_run0 :=
  box27825_4_gram8_run0_eq

private def box27825_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_4_gram8_run0 0 0 0 8 (150073480769818) false).map Grid.toRows)
private def box27825_4_gram8_left : Option (Grid 12) := box27825_4_gram8_leftRows.map Grid.ofRows
private theorem box27825_4_gram8_left_eq : splitChild? row27825Orientation.signs box27825_4_gram8_run0 0 0 0 8 (150073480769818) false = box27825_4_gram8_left := by decide +kernel

private def box27825_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_4_gram8_run0 0 0 0 8 (150073480769818) true).map Grid.toRows)
private def box27825_4_gram8_right : Option (Grid 12) := box27825_4_gram8_rightRows.map Grid.ofRows
private theorem box27825_4_gram8_right_eq : splitChild? row27825Orientation.signs box27825_4_gram8_run0 0 0 0 8 (150073480769818) true = box27825_4_gram8_right := by decide +kernel

private def box27825_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_4_gram8_left.bind (run row27825Orientation.signs 5 0xa84040a880a4a08480a1))).map Grid.toRows)
private def box27825_4_gram9_run0 : Option (Grid 12) := box27825_4_gram9_run0Rows.map Grid.ofRows
private theorem box27825_4_gram9_run0_eq : (box27825_4_gram8_left.bind (run row27825Orientation.signs 5 0xa84040a880a4a08480a1)) = box27825_4_gram9_run0 := by decide +kernel

private theorem box27825_4_gram9_run : box27825_4_gram8_left.bind (run row27825Orientation.signs 5 0xa84040a880a4a08480a1) = box27825_4_gram9_run0 :=
  box27825_4_gram9_run0_eq

def box27825_4_gram9 : Tree 12 := .close 5 0xa84040a880a4a08480a1
private theorem box27825_4_gram9_checked : box27825_4_gram9.checkToFrom row27825Orientation.signs (fun _ => false) box27825_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box27825_4_gram9_run (by decide +kernel)

private theorem box27825_4_gram10_run : box27825_4_gram8_right.bind (run row27825Orientation.signs 0 0x0) = box27825_4_gram8_right :=
  run_from_zero row27825Orientation.signs 0 box27825_4_gram8_right

private def box27825_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_4_gram8_right 0 0 0 7 (158702531986860) false).map Grid.toRows)
private def box27825_4_gram10_left : Option (Grid 12) := box27825_4_gram10_leftRows.map Grid.ofRows
private theorem box27825_4_gram10_left_eq : splitChild? row27825Orientation.signs box27825_4_gram8_right 0 0 0 7 (158702531986860) false = box27825_4_gram10_left := by decide +kernel

private def box27825_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_4_gram8_right 0 0 0 7 (158702531986860) true).map Grid.toRows)
private def box27825_4_gram10_right : Option (Grid 12) := box27825_4_gram10_rightRows.map Grid.ofRows
private theorem box27825_4_gram10_right_eq : splitChild? row27825Orientation.signs box27825_4_gram8_right 0 0 0 7 (158702531986860) true = box27825_4_gram10_right := by decide +kernel

private def box27825_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_4_gram10_left.bind (run row27825Orientation.signs 4 0x841040a8a084a072))).map Grid.toRows)
private def box27825_4_gram11_run0 : Option (Grid 12) := box27825_4_gram11_run0Rows.map Grid.ofRows
private theorem box27825_4_gram11_run0_eq : (box27825_4_gram10_left.bind (run row27825Orientation.signs 4 0x841040a8a084a072)) = box27825_4_gram11_run0 := by decide +kernel

private theorem box27825_4_gram11_run : box27825_4_gram10_left.bind (run row27825Orientation.signs 4 0x841040a8a084a072) = box27825_4_gram11_run0 :=
  box27825_4_gram11_run0_eq

def box27825_4_gram11 : Tree 12 := .close 4 0x841040a8a084a072
private theorem box27825_4_gram11_checked : box27825_4_gram11.checkToFrom row27825Orientation.signs (fun _ => false) box27825_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box27825_4_gram11_run (by decide +kernel)

private def box27825_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_4_gram10_right.bind (run row27825Orientation.signs 7 0xa84040a8a084a072a281a0718270))).map Grid.toRows)
private def box27825_4_gram12_run0 : Option (Grid 12) := box27825_4_gram12_run0Rows.map Grid.ofRows
private theorem box27825_4_gram12_run0_eq : (box27825_4_gram10_right.bind (run row27825Orientation.signs 7 0xa84040a8a084a072a281a0718270)) = box27825_4_gram12_run0 := by decide +kernel

private theorem box27825_4_gram12_run : box27825_4_gram10_right.bind (run row27825Orientation.signs 7 0xa84040a8a084a072a281a0718270) = box27825_4_gram12_run0 :=
  box27825_4_gram12_run0_eq

def box27825_4_gram12 : Tree 12 := .close 7 0xa84040a8a084a072a281a0718270
private theorem box27825_4_gram12_checked : box27825_4_gram12.checkToFrom row27825Orientation.signs (fun _ => false) box27825_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box27825_4_gram12_run (by decide +kernel)

def box27825_4_gram10 : Tree 12 := .split 0 0x0 0 7 (158702531986860) box27825_4_gram11 box27825_4_gram12
private theorem box27825_4_gram10_checked : box27825_4_gram10.checkToFrom row27825Orientation.signs (fun _ => false) box27825_4_gram8_right = true :=
  Tree.checkToFrom_split_eq box27825_4_gram10_run box27825_4_gram10_left_eq box27825_4_gram10_right_eq box27825_4_gram11_checked box27825_4_gram12_checked

def box27825_4_gram8 : Tree 12 := .split 1 0xa072 0 8 (150073480769818) box27825_4_gram9 box27825_4_gram10
private theorem box27825_4_gram8_checked : box27825_4_gram8.checkToFrom row27825Orientation.signs (fun _ => false) box27825_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27825_4_gram8_run box27825_4_gram8_left_eq box27825_4_gram8_right_eq box27825_4_gram9_checked box27825_4_gram10_checked

def box27825_4_gram0 : Tree 12 := .split 8 0xa28121503210a04150212150a1849184 0 7 (111770001300543) box27825_4_gram1 box27825_4_gram8
private theorem box27825_4_gram0_checked : box27825_4_gram0.checkToFrom row27825Orientation.signs (fun _ => false) box27825_4_start = true :=
  Tree.checkToFrom_split_eq box27825_4_gram0_run box27825_4_gram0_left_eq box27825_4_gram0_right_eq box27825_4_gram1_checked box27825_4_gram8_checked

def box27825_4 : CoherenceTree 12 := .box box27825_4_gram0

theorem box27825_4_checked : box27825_4.withAngles row27825Pattern row27825Orientation.signs row27825Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27825Pattern) (s := row27825Orientation.signs) (cuts := row27825Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box27825_4_gram0)
    box27825_4_start_eq box27825_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
