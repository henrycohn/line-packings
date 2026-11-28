module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_22_gram802_run : box27686_22_gram801_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram801_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram801_left

private def box27686_22_gram802_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram801_left 0 0 1 10 (71131076820883) false).map Grid.toRows)
private def box27686_22_gram802_left : Option (Grid 12) := box27686_22_gram802_leftRows.map Grid.ofRows
private theorem box27686_22_gram802_left_eq : splitChild? row27686Orientation.signs box27686_22_gram801_left 0 0 1 10 (71131076820883) false = box27686_22_gram802_left := by decide +kernel

private def box27686_22_gram802_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram801_left 0 0 1 10 (71131076820883) true).map Grid.toRows)
private def box27686_22_gram802_right : Option (Grid 12) := box27686_22_gram802_rightRows.map Grid.ofRows
private theorem box27686_22_gram802_right_eq : splitChild? row27686Orientation.signs box27686_22_gram801_left 0 0 1 10 (71131076820883) true = box27686_22_gram802_right := by decide +kernel

private theorem box27686_22_gram803_run : box27686_22_gram802_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram802_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram802_left

private def box27686_22_gram803_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram802_left 0 0 3 7 (42124539886282) false).map Grid.toRows)
private def box27686_22_gram803_left : Option (Grid 12) := box27686_22_gram803_leftRows.map Grid.ofRows
private theorem box27686_22_gram803_left_eq : splitChild? row27686Orientation.signs box27686_22_gram802_left 0 0 3 7 (42124539886282) false = box27686_22_gram803_left := by decide +kernel

private def box27686_22_gram803_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram802_left 0 0 3 7 (42124539886282) true).map Grid.toRows)
private def box27686_22_gram803_right : Option (Grid 12) := box27686_22_gram803_rightRows.map Grid.ofRows
private theorem box27686_22_gram803_right_eq : splitChild? row27686Orientation.signs box27686_22_gram802_left 0 0 3 7 (42124539886282) true = box27686_22_gram803_right := by decide +kernel

private theorem box27686_22_gram804_run : box27686_22_gram803_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram803_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram803_left

private def box27686_22_gram804_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram803_left 0 0 1 7 (-93948630028777) false).map Grid.toRows)
private def box27686_22_gram804_left : Option (Grid 12) := box27686_22_gram804_leftRows.map Grid.ofRows
private theorem box27686_22_gram804_left_eq : splitChild? row27686Orientation.signs box27686_22_gram803_left 0 0 1 7 (-93948630028777) false = box27686_22_gram804_left := by decide +kernel

private def box27686_22_gram804_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram803_left 0 0 1 7 (-93948630028777) true).map Grid.toRows)
private def box27686_22_gram804_right : Option (Grid 12) := box27686_22_gram804_rightRows.map Grid.ofRows
private theorem box27686_22_gram804_right_eq : splitChild? row27686Orientation.signs box27686_22_gram803_left 0 0 1 7 (-93948630028777) true = box27686_22_gram804_right := by decide +kernel

private def box27686_22_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram804_left.bind (run row27686Orientation.signs 1 0x8471))).map Grid.toRows)
private def box27686_22_gram805_run0 : Option (Grid 12) := box27686_22_gram805_run0Rows.map Grid.ofRows
private theorem box27686_22_gram805_run0_eq : (box27686_22_gram804_left.bind (run row27686Orientation.signs 1 0x8471)) = box27686_22_gram805_run0 := by decide +kernel

private theorem box27686_22_gram805_run : box27686_22_gram804_left.bind (run row27686Orientation.signs 1 0x8471) = box27686_22_gram805_run0 :=
  box27686_22_gram805_run0_eq

private def box27686_22_gram805_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram805_run0 0 0 1 10 (48313523612990) false).map Grid.toRows)
private def box27686_22_gram805_left : Option (Grid 12) := box27686_22_gram805_leftRows.map Grid.ofRows
private theorem box27686_22_gram805_left_eq : splitChild? row27686Orientation.signs box27686_22_gram805_run0 0 0 1 10 (48313523612990) false = box27686_22_gram805_left := by decide +kernel

private def box27686_22_gram805_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram805_run0 0 0 1 10 (48313523612990) true).map Grid.toRows)
private def box27686_22_gram805_right : Option (Grid 12) := box27686_22_gram805_rightRows.map Grid.ofRows
private theorem box27686_22_gram805_right_eq : splitChild? row27686Orientation.signs box27686_22_gram805_run0 0 0 1 10 (48313523612990) true = box27686_22_gram805_right := by decide +kernel

private def box27686_22_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram805_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_22_gram806_run0 : Option (Grid 12) := box27686_22_gram806_run0Rows.map Grid.ofRows
private theorem box27686_22_gram806_run0_eq : (box27686_22_gram805_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_22_gram806_run0 := by decide +kernel

private theorem box27686_22_gram806_run : box27686_22_gram805_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_22_gram806_run0 :=
  box27686_22_gram806_run0_eq

private def box27686_22_gram806_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram806_run0 0 0 3 7 (30273693016142) false).map Grid.toRows)
private def box27686_22_gram806_left : Option (Grid 12) := box27686_22_gram806_leftRows.map Grid.ofRows
private theorem box27686_22_gram806_left_eq : splitChild? row27686Orientation.signs box27686_22_gram806_run0 0 0 3 7 (30273693016142) false = box27686_22_gram806_left := by decide +kernel

private def box27686_22_gram806_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram806_run0 0 0 3 7 (30273693016142) true).map Grid.toRows)
private def box27686_22_gram806_right : Option (Grid 12) := box27686_22_gram806_rightRows.map Grid.ofRows
private theorem box27686_22_gram806_right_eq : splitChild? row27686Orientation.signs box27686_22_gram806_run0 0 0 3 7 (30273693016142) true = box27686_22_gram806_right := by decide +kernel

private def box27686_22_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram806_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_22_gram807_run0 : Option (Grid 12) := box27686_22_gram807_run0Rows.map Grid.ofRows
private theorem box27686_22_gram807_run0_eq : (box27686_22_gram806_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031)) = box27686_22_gram807_run0 := by decide +kernel

private theorem box27686_22_gram807_run : box27686_22_gram806_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031) = box27686_22_gram807_run0 :=
  box27686_22_gram807_run0_eq

def box27686_22_gram807 : Tree 12 := .close 10 0x874184909840983084a7807387a187a3a3717031
private theorem box27686_22_gram807_checked : box27686_22_gram807.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram806_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram807_run (by decide +kernel)

private def box27686_22_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram806_right.bind (run row27686Orientation.signs 3 0x87a39173a371))).map Grid.toRows)
private def box27686_22_gram808_run0 : Option (Grid 12) := box27686_22_gram808_run0Rows.map Grid.ofRows
private theorem box27686_22_gram808_run0_eq : (box27686_22_gram806_right.bind (run row27686Orientation.signs 3 0x87a39173a371)) = box27686_22_gram808_run0 := by decide +kernel

private theorem box27686_22_gram808_run : box27686_22_gram806_right.bind (run row27686Orientation.signs 3 0x87a39173a371) = box27686_22_gram808_run0 :=
  box27686_22_gram808_run0_eq

private def box27686_22_gram808_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram808_run0 0 0 1 7 (-105357406632723) false).map Grid.toRows)
private def box27686_22_gram808_left : Option (Grid 12) := box27686_22_gram808_leftRows.map Grid.ofRows
private theorem box27686_22_gram808_left_eq : splitChild? row27686Orientation.signs box27686_22_gram808_run0 0 0 1 7 (-105357406632723) false = box27686_22_gram808_left := by decide +kernel

private def box27686_22_gram808_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram808_run0 0 0 1 7 (-105357406632723) true).map Grid.toRows)
private def box27686_22_gram808_right : Option (Grid 12) := box27686_22_gram808_rightRows.map Grid.ofRows
private theorem box27686_22_gram808_right_eq : splitChild? row27686Orientation.signs box27686_22_gram808_run0 0 0 1 7 (-105357406632723) true = box27686_22_gram808_right := by decide +kernel

private def box27686_22_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram808_left.bind (run row27686Orientation.signs 10 0x987387a19871974087a39143a371437197417031))).map Grid.toRows)
private def box27686_22_gram809_run0 : Option (Grid 12) := box27686_22_gram809_run0Rows.map Grid.ofRows
private theorem box27686_22_gram809_run0_eq : (box27686_22_gram808_left.bind (run row27686Orientation.signs 10 0x987387a19871974087a39143a371437197417031)) = box27686_22_gram809_run0 := by decide +kernel

private theorem box27686_22_gram809_run : box27686_22_gram808_left.bind (run row27686Orientation.signs 10 0x987387a19871974087a39143a371437197417031) = box27686_22_gram809_run0 :=
  box27686_22_gram809_run0_eq

def box27686_22_gram809 : Tree 12 := .close 10 0x987387a19871974087a39143a371437197417031
private theorem box27686_22_gram809_checked : box27686_22_gram809.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram808_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram809_run (by decide +kernel)

private def box27686_22_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram808_right.bind (run row27686Orientation.signs 8 0x8741849098108073914387a143717031))).map Grid.toRows)
private def box27686_22_gram810_run0 : Option (Grid 12) := box27686_22_gram810_run0Rows.map Grid.ofRows
private theorem box27686_22_gram810_run0_eq : (box27686_22_gram808_right.bind (run row27686Orientation.signs 8 0x8741849098108073914387a143717031)) = box27686_22_gram810_run0 := by decide +kernel

private theorem box27686_22_gram810_run : box27686_22_gram808_right.bind (run row27686Orientation.signs 8 0x8741849098108073914387a143717031) = box27686_22_gram810_run0 :=
  box27686_22_gram810_run0_eq

def box27686_22_gram810 : Tree 12 := .close 8 0x8741849098108073914387a143717031
private theorem box27686_22_gram810_checked : box27686_22_gram810.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram808_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram810_run (by decide +kernel)

def box27686_22_gram808 : Tree 12 := .split 3 0x87a39173a371 1 7 (-105357406632723) box27686_22_gram809 box27686_22_gram810
private theorem box27686_22_gram808_checked : box27686_22_gram808.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram806_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram808_run box27686_22_gram808_left_eq box27686_22_gram808_right_eq box27686_22_gram809_checked box27686_22_gram810_checked

def box27686_22_gram806 : Tree 12 := .split 1 0xa471 3 7 (30273693016142) box27686_22_gram807 box27686_22_gram808
private theorem box27686_22_gram806_checked : box27686_22_gram806.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram805_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram806_run box27686_22_gram806_left_eq box27686_22_gram806_right_eq box27686_22_gram807_checked box27686_22_gram808_checked

private def box27686_22_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram805_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_22_gram811_run0 : Option (Grid 12) := box27686_22_gram811_run0Rows.map Grid.ofRows
private theorem box27686_22_gram811_run0_eq : (box27686_22_gram805_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_22_gram811_run0 := by decide +kernel

private theorem box27686_22_gram811_run : box27686_22_gram805_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_22_gram811_run0 :=
  box27686_22_gram811_run0_eq

private def box27686_22_gram811_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram811_run0 0 0 3 7 (30273693016142) false).map Grid.toRows)
private def box27686_22_gram811_left : Option (Grid 12) := box27686_22_gram811_leftRows.map Grid.ofRows
private theorem box27686_22_gram811_left_eq : splitChild? row27686Orientation.signs box27686_22_gram811_run0 0 0 3 7 (30273693016142) false = box27686_22_gram811_left := by decide +kernel

private def box27686_22_gram811_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram811_run0 0 0 3 7 (30273693016142) true).map Grid.toRows)
private def box27686_22_gram811_right : Option (Grid 12) := box27686_22_gram811_rightRows.map Grid.ofRows
private theorem box27686_22_gram811_right_eq : splitChild? row27686Orientation.signs box27686_22_gram811_run0 0 0 3 7 (30273693016142) true = box27686_22_gram811_right := by decide +kernel

private def box27686_22_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram811_left.bind (run row27686Orientation.signs 11 0x917497839840983084a7807387a187a39173a3717031))).map Grid.toRows)
private def box27686_22_gram812_run0 : Option (Grid 12) := box27686_22_gram812_run0Rows.map Grid.ofRows
private theorem box27686_22_gram812_run0_eq : (box27686_22_gram811_left.bind (run row27686Orientation.signs 11 0x917497839840983084a7807387a187a39173a3717031)) = box27686_22_gram812_run0 := by decide +kernel

private theorem box27686_22_gram812_run : box27686_22_gram811_left.bind (run row27686Orientation.signs 11 0x917497839840983084a7807387a187a39173a3717031) = box27686_22_gram812_run0 :=
  box27686_22_gram812_run0_eq

def box27686_22_gram812 : Tree 12 := .close 11 0x917497839840983084a7807387a187a39173a3717031
private theorem box27686_22_gram812_checked : box27686_22_gram812.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram811_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram812_run (by decide +kernel)

private def box27686_22_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram811_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_22_gram813_run0 : Option (Grid 12) := box27686_22_gram813_run0Rows.map Grid.ofRows
private theorem box27686_22_gram813_run0_eq : (box27686_22_gram811_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031)) = box27686_22_gram813_run0 := by decide +kernel

private theorem box27686_22_gram813_run : box27686_22_gram811_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031) = box27686_22_gram813_run0 :=
  box27686_22_gram813_run0_eq

def box27686_22_gram813 : Tree 12 := .close 9 0x87418490984084a7807387a187a3a3717031
private theorem box27686_22_gram813_checked : box27686_22_gram813.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram811_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram813_run (by decide +kernel)

def box27686_22_gram811 : Tree 12 := .split 1 0xa471 3 7 (30273693016142) box27686_22_gram812 box27686_22_gram813
private theorem box27686_22_gram811_checked : box27686_22_gram811.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram805_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram811_run box27686_22_gram811_left_eq box27686_22_gram811_right_eq box27686_22_gram812_checked box27686_22_gram813_checked

def box27686_22_gram805 : Tree 12 := .split 1 0x8471 1 10 (48313523612990) box27686_22_gram806 box27686_22_gram811
private theorem box27686_22_gram805_checked : box27686_22_gram805.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram804_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram805_run box27686_22_gram805_left_eq box27686_22_gram805_right_eq box27686_22_gram806_checked box27686_22_gram811_checked

private def box27686_22_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram804_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_22_gram814_run0 : Option (Grid 12) := box27686_22_gram814_run0Rows.map Grid.ofRows
private theorem box27686_22_gram814_run0_eq : (box27686_22_gram804_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_22_gram814_run0 := by decide +kernel

private theorem box27686_22_gram814_run : box27686_22_gram804_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_22_gram814_run0 :=
  box27686_22_gram814_run0_eq

private def box27686_22_gram814_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram814_run0 0 0 1 10 (48313523612990) false).map Grid.toRows)
private def box27686_22_gram814_left : Option (Grid 12) := box27686_22_gram814_leftRows.map Grid.ofRows
private theorem box27686_22_gram814_left_eq : splitChild? row27686Orientation.signs box27686_22_gram814_run0 0 0 1 10 (48313523612990) false = box27686_22_gram814_left := by decide +kernel

private def box27686_22_gram814_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram814_run0 0 0 1 10 (48313523612990) true).map Grid.toRows)
private def box27686_22_gram814_right : Option (Grid 12) := box27686_22_gram814_rightRows.map Grid.ofRows
private theorem box27686_22_gram814_right_eq : splitChild? row27686Orientation.signs box27686_22_gram814_run0 0 0 1 10 (48313523612990) true = box27686_22_gram814_right := by decide +kernel

private def box27686_22_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram814_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471))).map Grid.toRows)
private def box27686_22_gram815_run0 : Option (Grid 12) := box27686_22_gram815_run0Rows.map Grid.ofRows
private theorem box27686_22_gram815_run0_eq : (box27686_22_gram814_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471)) = box27686_22_gram815_run0 := by decide +kernel

private theorem box27686_22_gram815_run : box27686_22_gram814_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471) = box27686_22_gram815_run0 :=
  box27686_22_gram815_run0_eq

def box27686_22_gram815 : Tree 12 := .close 7 0x81748490984084a7807387a1a471
private theorem box27686_22_gram815_checked : box27686_22_gram815.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram814_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram815_run (by decide +kernel)

private def box27686_22_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram814_right.bind (run row27686Orientation.signs 13 0x981091749783807387a1984084a78173807387a187a3a471a371))).map Grid.toRows)
private def box27686_22_gram816_run0 : Option (Grid 12) := box27686_22_gram816_run0Rows.map Grid.ofRows
private theorem box27686_22_gram816_run0_eq : (box27686_22_gram814_right.bind (run row27686Orientation.signs 13 0x981091749783807387a1984084a78173807387a187a3a471a371)) = box27686_22_gram816_run0 := by decide +kernel

private theorem box27686_22_gram816_run : box27686_22_gram814_right.bind (run row27686Orientation.signs 13 0x981091749783807387a1984084a78173807387a187a3a471a371) = box27686_22_gram816_run0 :=
  box27686_22_gram816_run0_eq

def box27686_22_gram816 : Tree 12 := .close 13 0x981091749783807387a1984084a78173807387a187a3a471a371
private theorem box27686_22_gram816_checked : box27686_22_gram816.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram814_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram816_run (by decide +kernel)

def box27686_22_gram814 : Tree 12 := .split 2 0x84717031 1 10 (48313523612990) box27686_22_gram815 box27686_22_gram816
private theorem box27686_22_gram814_checked : box27686_22_gram814.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram804_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram814_run box27686_22_gram814_left_eq box27686_22_gram814_right_eq box27686_22_gram815_checked box27686_22_gram816_checked

def box27686_22_gram804 : Tree 12 := .split 0 0x0 1 7 (-93948630028777) box27686_22_gram805 box27686_22_gram814
private theorem box27686_22_gram804_checked : box27686_22_gram804.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram803_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram804_run box27686_22_gram804_left_eq box27686_22_gram804_right_eq box27686_22_gram805_checked box27686_22_gram814_checked

private theorem box27686_22_gram817_run : box27686_22_gram803_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram803_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram803_right

private def box27686_22_gram817_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram803_right 0 0 1 7 (-93948630028777) false).map Grid.toRows)
private def box27686_22_gram817_left : Option (Grid 12) := box27686_22_gram817_leftRows.map Grid.ofRows
private theorem box27686_22_gram817_left_eq : splitChild? row27686Orientation.signs box27686_22_gram803_right 0 0 1 7 (-93948630028777) false = box27686_22_gram817_left := by decide +kernel

private def box27686_22_gram817_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram803_right 0 0 1 7 (-93948630028777) true).map Grid.toRows)
private def box27686_22_gram817_right : Option (Grid 12) := box27686_22_gram817_rightRows.map Grid.ofRows
private theorem box27686_22_gram817_right_eq : splitChild? row27686Orientation.signs box27686_22_gram803_right 0 0 1 7 (-93948630028777) true = box27686_22_gram817_right := by decide +kernel

private def box27686_22_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram817_left.bind (run row27686Orientation.signs 1 0x4371))).map Grid.toRows)
private def box27686_22_gram818_run0 : Option (Grid 12) := box27686_22_gram818_run0Rows.map Grid.ofRows
private theorem box27686_22_gram818_run0_eq : (box27686_22_gram817_left.bind (run row27686Orientation.signs 1 0x4371)) = box27686_22_gram818_run0 := by decide +kernel

private theorem box27686_22_gram818_run : box27686_22_gram817_left.bind (run row27686Orientation.signs 1 0x4371) = box27686_22_gram818_run0 :=
  box27686_22_gram818_run0_eq

private def box27686_22_gram818_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram818_run0 0 0 1 10 (48313523612990) false).map Grid.toRows)
private def box27686_22_gram818_left : Option (Grid 12) := box27686_22_gram818_leftRows.map Grid.ofRows
private theorem box27686_22_gram818_left_eq : splitChild? row27686Orientation.signs box27686_22_gram818_run0 0 0 1 10 (48313523612990) false = box27686_22_gram818_left := by decide +kernel

private def box27686_22_gram818_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram818_run0 0 0 1 10 (48313523612990) true).map Grid.toRows)
private def box27686_22_gram818_right : Option (Grid 12) := box27686_22_gram818_rightRows.map Grid.ofRows
private theorem box27686_22_gram818_right_eq : splitChild? row27686Orientation.signs box27686_22_gram818_run0 0 0 1 10 (48313523612990) true = box27686_22_gram818_right := by decide +kernel

private def box27686_22_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram818_left.bind (run row27686Orientation.signs 2 0xa341a471))).map Grid.toRows)
private def box27686_22_gram819_run0 : Option (Grid 12) := box27686_22_gram819_run0Rows.map Grid.ofRows
private theorem box27686_22_gram819_run0_eq : (box27686_22_gram818_left.bind (run row27686Orientation.signs 2 0xa341a471)) = box27686_22_gram819_run0 := by decide +kernel

private theorem box27686_22_gram819_run : box27686_22_gram818_left.bind (run row27686Orientation.signs 2 0xa341a471) = box27686_22_gram819_run0 :=
  box27686_22_gram819_run0_eq

private def box27686_22_gram819_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram819_run0 0 0 3 7 (53975386756422) false).map Grid.toRows)
private def box27686_22_gram819_left : Option (Grid 12) := box27686_22_gram819_leftRows.map Grid.ofRows
private theorem box27686_22_gram819_left_eq : splitChild? row27686Orientation.signs box27686_22_gram819_run0 0 0 3 7 (53975386756422) false = box27686_22_gram819_left := by decide +kernel

private def box27686_22_gram819_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram819_run0 0 0 3 7 (53975386756422) true).map Grid.toRows)
private def box27686_22_gram819_right : Option (Grid 12) := box27686_22_gram819_rightRows.map Grid.ofRows
private theorem box27686_22_gram819_right_eq : splitChild? row27686Orientation.signs box27686_22_gram819_run0 0 0 3 7 (53975386756422) true = box27686_22_gram819_right := by decide +kernel

private theorem box27686_22_gram820_run : box27686_22_gram819_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram819_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram819_left

private def box27686_22_gram820_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram819_left 0 0 1 7 (-105357406632723) false).map Grid.toRows)
private def box27686_22_gram820_left : Option (Grid 12) := box27686_22_gram820_leftRows.map Grid.ofRows
private theorem box27686_22_gram820_left_eq : splitChild? row27686Orientation.signs box27686_22_gram819_left 0 0 1 7 (-105357406632723) false = box27686_22_gram820_left := by decide +kernel

private def box27686_22_gram820_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram819_left 0 0 1 7 (-105357406632723) true).map Grid.toRows)
private def box27686_22_gram820_right : Option (Grid 12) := box27686_22_gram820_rightRows.map Grid.ofRows
private theorem box27686_22_gram820_right_eq : splitChild? row27686Orientation.signs box27686_22_gram819_left 0 0 1 7 (-105357406632723) true = box27686_22_gram820_right := by decide +kernel

private def box27686_22_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram820_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371))).map Grid.toRows)
private def box27686_22_gram821_run0 : Option (Grid 12) := box27686_22_gram821_run0Rows.map Grid.ofRows
private theorem box27686_22_gram821_run0_eq : (box27686_22_gram820_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371)) = box27686_22_gram821_run0 := by decide +kernel

private theorem box27686_22_gram821_run : box27686_22_gram820_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371) = box27686_22_gram821_run0 :=
  box27686_22_gram821_run0_eq

def box27686_22_gram821 : Tree 12 := .close 9 0x987387a19871974187a391739143a3714371
private theorem box27686_22_gram821_checked : box27686_22_gram821.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram820_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram821_run (by decide +kernel)

private def box27686_22_gram822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram820_right.bind (run row27686Orientation.signs 10 0x849384a19871974184a787a39143a471a3714371))).map Grid.toRows)
private def box27686_22_gram822_run0 : Option (Grid 12) := box27686_22_gram822_run0Rows.map Grid.ofRows
private theorem box27686_22_gram822_run0_eq : (box27686_22_gram820_right.bind (run row27686Orientation.signs 10 0x849384a19871974184a787a39143a471a3714371)) = box27686_22_gram822_run0 := by decide +kernel

private theorem box27686_22_gram822_run : box27686_22_gram820_right.bind (run row27686Orientation.signs 10 0x849384a19871974184a787a39143a471a3714371) = box27686_22_gram822_run0 :=
  box27686_22_gram822_run0_eq

def box27686_22_gram822 : Tree 12 := .close 10 0x849384a19871974184a787a39143a471a3714371
private theorem box27686_22_gram822_checked : box27686_22_gram822.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram820_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram822_run (by decide +kernel)

def box27686_22_gram820 : Tree 12 := .split 0 0x0 1 7 (-105357406632723) box27686_22_gram821 box27686_22_gram822
private theorem box27686_22_gram820_checked : box27686_22_gram820.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram819_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram820_run box27686_22_gram820_left_eq box27686_22_gram820_right_eq box27686_22_gram821_checked box27686_22_gram822_checked

private def box27686_22_gram823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram819_right.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_22_gram823_run0 : Option (Grid 12) := box27686_22_gram823_run0Rows.map Grid.ofRows
private theorem box27686_22_gram823_run0_eq : (box27686_22_gram819_right.bind (run row27686Orientation.signs 1 0x9173)) = box27686_22_gram823_run0 := by decide +kernel

private theorem box27686_22_gram823_run : box27686_22_gram819_right.bind (run row27686Orientation.signs 1 0x9173) = box27686_22_gram823_run0 :=
  box27686_22_gram823_run0_eq

private def box27686_22_gram823_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram823_run0 0 0 1 7 (-105357406632723) false).map Grid.toRows)
private def box27686_22_gram823_left : Option (Grid 12) := box27686_22_gram823_leftRows.map Grid.ofRows
private theorem box27686_22_gram823_left_eq : splitChild? row27686Orientation.signs box27686_22_gram823_run0 0 0 1 7 (-105357406632723) false = box27686_22_gram823_left := by decide +kernel

private def box27686_22_gram823_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram823_run0 0 0 1 7 (-105357406632723) true).map Grid.toRows)
private def box27686_22_gram823_right : Option (Grid 12) := box27686_22_gram823_rightRows.map Grid.ofRows
private theorem box27686_22_gram823_right_eq : splitChild? row27686Orientation.signs box27686_22_gram823_run0 0 0 1 7 (-105357406632723) true = box27686_22_gram823_right := by decide +kernel

private def box27686_22_gram824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram823_left.bind (run row27686Orientation.signs 17 0x987387a19841974184a084a787a38493a0839173a07380739143a471a37143717031))).map Grid.toRows)
private def box27686_22_gram824_run0 : Option (Grid 12) := box27686_22_gram824_run0Rows.map Grid.ofRows
private theorem box27686_22_gram824_run0_eq : (box27686_22_gram823_left.bind (run row27686Orientation.signs 17 0x987387a19841974184a084a787a38493a0839173a07380739143a471a37143717031)) = box27686_22_gram824_run0 := by decide +kernel

private theorem box27686_22_gram824_run : box27686_22_gram823_left.bind (run row27686Orientation.signs 17 0x987387a19841974184a084a787a38493a0839173a07380739143a471a37143717031) = box27686_22_gram824_run0 :=
  box27686_22_gram824_run0_eq

def box27686_22_gram824 : Tree 12 := .close 17 0x987387a19841974184a084a787a38493a0839173a07380739143a471a37143717031
private theorem box27686_22_gram824_checked : box27686_22_gram824.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram823_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram824_run (by decide +kernel)

private def box27686_22_gram825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram823_right.bind (run row27686Orientation.signs 10 0x91839873817387a19871974187a39143a3714371))).map Grid.toRows)
private def box27686_22_gram825_run0 : Option (Grid 12) := box27686_22_gram825_run0Rows.map Grid.ofRows
private theorem box27686_22_gram825_run0_eq : (box27686_22_gram823_right.bind (run row27686Orientation.signs 10 0x91839873817387a19871974187a39143a3714371)) = box27686_22_gram825_run0 := by decide +kernel

private theorem box27686_22_gram825_run : box27686_22_gram823_right.bind (run row27686Orientation.signs 10 0x91839873817387a19871974187a39143a3714371) = box27686_22_gram825_run0 :=
  box27686_22_gram825_run0_eq

def box27686_22_gram825 : Tree 12 := .close 10 0x91839873817387a19871974187a39143a3714371
private theorem box27686_22_gram825_checked : box27686_22_gram825.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram823_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram825_run (by decide +kernel)

def box27686_22_gram823 : Tree 12 := .split 1 0x9173 1 7 (-105357406632723) box27686_22_gram824 box27686_22_gram825
private theorem box27686_22_gram823_checked : box27686_22_gram823.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram819_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram823_run box27686_22_gram823_left_eq box27686_22_gram823_right_eq box27686_22_gram824_checked box27686_22_gram825_checked

def box27686_22_gram819 : Tree 12 := .split 2 0xa341a471 3 7 (53975386756422) box27686_22_gram820 box27686_22_gram823
private theorem box27686_22_gram819_checked : box27686_22_gram819.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram818_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram819_run box27686_22_gram819_left_eq box27686_22_gram819_right_eq box27686_22_gram820_checked box27686_22_gram823_checked

private def box27686_22_gram826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram818_right.bind (run row27686Orientation.signs 5 0xa3418493435154a1a471))).map Grid.toRows)
private def box27686_22_gram826_run0 : Option (Grid 12) := box27686_22_gram826_run0Rows.map Grid.ofRows
private theorem box27686_22_gram826_run0_eq : (box27686_22_gram818_right.bind (run row27686Orientation.signs 5 0xa3418493435154a1a471)) = box27686_22_gram826_run0 := by decide +kernel

private theorem box27686_22_gram826_run : box27686_22_gram818_right.bind (run row27686Orientation.signs 5 0xa3418493435154a1a471) = box27686_22_gram826_run0 :=
  box27686_22_gram826_run0_eq

private def box27686_22_gram826_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram826_run0 0 0 3 7 (53975386756422) false).map Grid.toRows)
private def box27686_22_gram826_left : Option (Grid 12) := box27686_22_gram826_leftRows.map Grid.ofRows
private theorem box27686_22_gram826_left_eq : splitChild? row27686Orientation.signs box27686_22_gram826_run0 0 0 3 7 (53975386756422) false = box27686_22_gram826_left := by decide +kernel

private def box27686_22_gram826_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram826_run0 0 0 3 7 (53975386756422) true).map Grid.toRows)
private def box27686_22_gram826_right : Option (Grid 12) := box27686_22_gram826_rightRows.map Grid.ofRows
private theorem box27686_22_gram826_right_eq : splitChild? row27686Orientation.signs box27686_22_gram826_run0 0 0 3 7 (53975386756422) true = box27686_22_gram826_right := by decide +kernel

private def box27686_22_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram826_left.bind (run row27686Orientation.signs 3 0x87a3a3717031))).map Grid.toRows)
private def box27686_22_gram827_run0 : Option (Grid 12) := box27686_22_gram827_run0Rows.map Grid.ofRows
private theorem box27686_22_gram827_run0_eq : (box27686_22_gram826_left.bind (run row27686Orientation.signs 3 0x87a3a3717031)) = box27686_22_gram827_run0 := by decide +kernel

private theorem box27686_22_gram827_run : box27686_22_gram826_left.bind (run row27686Orientation.signs 3 0x87a3a3717031) = box27686_22_gram827_run0 :=
  box27686_22_gram827_run0_eq

private def box27686_22_gram827_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram827_run0 0 0 1 10 (59722300216936) false).map Grid.toRows)
private def box27686_22_gram827_left : Option (Grid 12) := box27686_22_gram827_leftRows.map Grid.ofRows
private theorem box27686_22_gram827_left_eq : splitChild? row27686Orientation.signs box27686_22_gram827_run0 0 0 1 10 (59722300216936) false = box27686_22_gram827_left := by decide +kernel

private def box27686_22_gram827_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram827_run0 0 0 1 10 (59722300216936) true).map Grid.toRows)
private def box27686_22_gram827_right : Option (Grid 12) := box27686_22_gram827_rightRows.map Grid.ofRows
private theorem box27686_22_gram827_right_eq : splitChild? row27686Orientation.signs box27686_22_gram827_run0 0 0 1 10 (59722300216936) true = box27686_22_gram827_right := by decide +kernel

private def box27686_22_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram827_left.bind (run row27686Orientation.signs 6 0x87418490984084a7807387a1))).map Grid.toRows)
private def box27686_22_gram828_run0 : Option (Grid 12) := box27686_22_gram828_run0Rows.map Grid.ofRows
private theorem box27686_22_gram828_run0_eq : (box27686_22_gram827_left.bind (run row27686Orientation.signs 6 0x87418490984084a7807387a1)) = box27686_22_gram828_run0 := by decide +kernel

private theorem box27686_22_gram828_run : box27686_22_gram827_left.bind (run row27686Orientation.signs 6 0x87418490984084a7807387a1) = box27686_22_gram828_run0 :=
  box27686_22_gram828_run0_eq

def box27686_22_gram828 : Tree 12 := .close 6 0x87418490984084a7807387a1
private theorem box27686_22_gram828_checked : box27686_22_gram828.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram827_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram828_run (by decide +kernel)

private def box27686_22_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram827_right.bind (run row27686Orientation.signs 6 0x87418490984084a7807387a1))).map Grid.toRows)
private def box27686_22_gram829_run0 : Option (Grid 12) := box27686_22_gram829_run0Rows.map Grid.ofRows
private theorem box27686_22_gram829_run0_eq : (box27686_22_gram827_right.bind (run row27686Orientation.signs 6 0x87418490984084a7807387a1)) = box27686_22_gram829_run0 := by decide +kernel

private theorem box27686_22_gram829_run : box27686_22_gram827_right.bind (run row27686Orientation.signs 6 0x87418490984084a7807387a1) = box27686_22_gram829_run0 :=
  box27686_22_gram829_run0_eq

def box27686_22_gram829 : Tree 12 := .close 6 0x87418490984084a7807387a1
private theorem box27686_22_gram829_checked : box27686_22_gram829.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram827_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram829_run (by decide +kernel)

def box27686_22_gram827 : Tree 12 := .split 3 0x87a3a3717031 1 10 (59722300216936) box27686_22_gram828 box27686_22_gram829
private theorem box27686_22_gram827_checked : box27686_22_gram827.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram826_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram827_run box27686_22_gram827_left_eq box27686_22_gram827_right_eq box27686_22_gram828_checked box27686_22_gram829_checked

private def box27686_22_gram830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram826_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_22_gram830_run0 : Option (Grid 12) := box27686_22_gram830_run0Rows.map Grid.ofRows
private theorem box27686_22_gram830_run0_eq : (box27686_22_gram826_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_22_gram830_run0 := by decide +kernel

private theorem box27686_22_gram830_run : box27686_22_gram826_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_22_gram830_run0 :=
  box27686_22_gram830_run0_eq

private def box27686_22_gram830_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram830_run0 0 0 1 10 (59722300216936) false).map Grid.toRows)
private def box27686_22_gram830_left : Option (Grid 12) := box27686_22_gram830_leftRows.map Grid.ofRows
private theorem box27686_22_gram830_left_eq : splitChild? row27686Orientation.signs box27686_22_gram830_run0 0 0 1 10 (59722300216936) false = box27686_22_gram830_left := by decide +kernel

private def box27686_22_gram830_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram830_run0 0 0 1 10 (59722300216936) true).map Grid.toRows)
private def box27686_22_gram830_right : Option (Grid 12) := box27686_22_gram830_rightRows.map Grid.ofRows
private theorem box27686_22_gram830_right_eq : splitChild? row27686Orientation.signs box27686_22_gram830_run0 0 0 1 10 (59722300216936) true = box27686_22_gram830_right := by decide +kernel

private def box27686_22_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram830_left.bind (run row27686Orientation.signs 7 0x874184909830807387a187a3a371))).map Grid.toRows)
private def box27686_22_gram831_run0 : Option (Grid 12) := box27686_22_gram831_run0Rows.map Grid.ofRows
private theorem box27686_22_gram831_run0_eq : (box27686_22_gram830_left.bind (run row27686Orientation.signs 7 0x874184909830807387a187a3a371)) = box27686_22_gram831_run0 := by decide +kernel

private theorem box27686_22_gram831_run : box27686_22_gram830_left.bind (run row27686Orientation.signs 7 0x874184909830807387a187a3a371) = box27686_22_gram831_run0 :=
  box27686_22_gram831_run0_eq

def box27686_22_gram831 : Tree 12 := .close 7 0x874184909830807387a187a3a371
private theorem box27686_22_gram831_checked : box27686_22_gram831.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram830_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram831_run (by decide +kernel)

private def box27686_22_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram830_right.bind (run row27686Orientation.signs 9 0x874184a084909830a073807387a187a3a371))).map Grid.toRows)
private def box27686_22_gram832_run0 : Option (Grid 12) := box27686_22_gram832_run0Rows.map Grid.ofRows
private theorem box27686_22_gram832_run0_eq : (box27686_22_gram830_right.bind (run row27686Orientation.signs 9 0x874184a084909830a073807387a187a3a371)) = box27686_22_gram832_run0 := by decide +kernel

private theorem box27686_22_gram832_run : box27686_22_gram830_right.bind (run row27686Orientation.signs 9 0x874184a084909830a073807387a187a3a371) = box27686_22_gram832_run0 :=
  box27686_22_gram832_run0_eq

def box27686_22_gram832 : Tree 12 := .close 9 0x874184a084909830a073807387a187a3a371
private theorem box27686_22_gram832_checked : box27686_22_gram832.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram830_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram832_run (by decide +kernel)

def box27686_22_gram830 : Tree 12 := .split 1 0x7031 1 10 (59722300216936) box27686_22_gram831 box27686_22_gram832
private theorem box27686_22_gram830_checked : box27686_22_gram830.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram826_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram830_run box27686_22_gram830_left_eq box27686_22_gram830_right_eq box27686_22_gram831_checked box27686_22_gram832_checked

def box27686_22_gram826 : Tree 12 := .split 5 0xa3418493435154a1a471 3 7 (53975386756422) box27686_22_gram827 box27686_22_gram830
private theorem box27686_22_gram826_checked : box27686_22_gram826.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram818_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram826_run box27686_22_gram826_left_eq box27686_22_gram826_right_eq box27686_22_gram827_checked box27686_22_gram830_checked

def box27686_22_gram818 : Tree 12 := .split 1 0x4371 1 10 (48313523612990) box27686_22_gram819 box27686_22_gram826
private theorem box27686_22_gram818_checked : box27686_22_gram818.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram817_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram818_run box27686_22_gram818_left_eq box27686_22_gram818_right_eq box27686_22_gram819_checked box27686_22_gram826_checked

private def box27686_22_gram833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram817_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_22_gram833_run0 : Option (Grid 12) := box27686_22_gram833_run0Rows.map Grid.ofRows
private theorem box27686_22_gram833_run0_eq : (box27686_22_gram817_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_22_gram833_run0 := by decide +kernel

private theorem box27686_22_gram833_run : box27686_22_gram817_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_22_gram833_run0 :=
  box27686_22_gram833_run0_eq

private def box27686_22_gram833_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram833_run0 0 0 1 10 (48313523612990) false).map Grid.toRows)
private def box27686_22_gram833_left : Option (Grid 12) := box27686_22_gram833_leftRows.map Grid.ofRows
private theorem box27686_22_gram833_left_eq : splitChild? row27686Orientation.signs box27686_22_gram833_run0 0 0 1 10 (48313523612990) false = box27686_22_gram833_left := by decide +kernel

private def box27686_22_gram833_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram833_run0 0 0 1 10 (48313523612990) true).map Grid.toRows)
private def box27686_22_gram833_right : Option (Grid 12) := box27686_22_gram833_rightRows.map Grid.ofRows
private theorem box27686_22_gram833_right_eq : splitChild? row27686Orientation.signs box27686_22_gram833_run0 0 0 1 10 (48313523612990) true = box27686_22_gram833_right := by decide +kernel

private def box27686_22_gram834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram833_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471))).map Grid.toRows)
private def box27686_22_gram834_run0 : Option (Grid 12) := box27686_22_gram834_run0Rows.map Grid.ofRows
private theorem box27686_22_gram834_run0_eq : (box27686_22_gram833_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471)) = box27686_22_gram834_run0 := by decide +kernel

private theorem box27686_22_gram834_run : box27686_22_gram833_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471) = box27686_22_gram834_run0 :=
  box27686_22_gram834_run0_eq

def box27686_22_gram834 : Tree 12 := .close 7 0x81748490984084a7807387a1a471
private theorem box27686_22_gram834_checked : box27686_22_gram834.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram833_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram834_run (by decide +kernel)

private def box27686_22_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram833_right.bind (run row27686Orientation.signs 9 0x81748490984084a7807387a187a3a471a371))).map Grid.toRows)
private def box27686_22_gram835_run0 : Option (Grid 12) := box27686_22_gram835_run0Rows.map Grid.ofRows
private theorem box27686_22_gram835_run0_eq : (box27686_22_gram833_right.bind (run row27686Orientation.signs 9 0x81748490984084a7807387a187a3a471a371)) = box27686_22_gram835_run0 := by decide +kernel

private theorem box27686_22_gram835_run : box27686_22_gram833_right.bind (run row27686Orientation.signs 9 0x81748490984084a7807387a187a3a471a371) = box27686_22_gram835_run0 :=
  box27686_22_gram835_run0_eq

def box27686_22_gram835 : Tree 12 := .close 9 0x81748490984084a7807387a187a3a471a371
private theorem box27686_22_gram835_checked : box27686_22_gram835.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram833_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram835_run (by decide +kernel)

def box27686_22_gram833 : Tree 12 := .split 2 0x84717031 1 10 (48313523612990) box27686_22_gram834 box27686_22_gram835
private theorem box27686_22_gram833_checked : box27686_22_gram833.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram817_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram833_run box27686_22_gram833_left_eq box27686_22_gram833_right_eq box27686_22_gram834_checked box27686_22_gram835_checked

def box27686_22_gram817 : Tree 12 := .split 0 0x0 1 7 (-93948630028777) box27686_22_gram818 box27686_22_gram833
private theorem box27686_22_gram817_checked : box27686_22_gram817.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram803_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram817_run box27686_22_gram817_left_eq box27686_22_gram817_right_eq box27686_22_gram818_checked box27686_22_gram833_checked

def box27686_22_gram803 : Tree 12 := .split 0 0x0 3 7 (42124539886282) box27686_22_gram804 box27686_22_gram817
private theorem box27686_22_gram803_checked : box27686_22_gram803.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram802_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram803_run box27686_22_gram803_left_eq box27686_22_gram803_right_eq box27686_22_gram804_checked box27686_22_gram817_checked

private theorem box27686_22_gram836_run : box27686_22_gram802_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram802_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram802_right

private def box27686_22_gram836_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram802_right 0 0 3 7 (42124539886282) false).map Grid.toRows)
private def box27686_22_gram836_left : Option (Grid 12) := box27686_22_gram836_leftRows.map Grid.ofRows
private theorem box27686_22_gram836_left_eq : splitChild? row27686Orientation.signs box27686_22_gram802_right 0 0 3 7 (42124539886282) false = box27686_22_gram836_left := by decide +kernel

private def box27686_22_gram836_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram802_right 0 0 3 7 (42124539886282) true).map Grid.toRows)
private def box27686_22_gram836_right : Option (Grid 12) := box27686_22_gram836_rightRows.map Grid.ofRows
private theorem box27686_22_gram836_right_eq : splitChild? row27686Orientation.signs box27686_22_gram802_right 0 0 3 7 (42124539886282) true = box27686_22_gram836_right := by decide +kernel

private theorem box27686_22_gram837_run : box27686_22_gram836_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram836_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram836_left

private def box27686_22_gram837_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram836_left 0 0 1 10 (93948630028776) false).map Grid.toRows)
private def box27686_22_gram837_left : Option (Grid 12) := box27686_22_gram837_leftRows.map Grid.ofRows
private theorem box27686_22_gram837_left_eq : splitChild? row27686Orientation.signs box27686_22_gram836_left 0 0 1 10 (93948630028776) false = box27686_22_gram837_left := by decide +kernel

private def box27686_22_gram837_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram836_left 0 0 1 10 (93948630028776) true).map Grid.toRows)
private def box27686_22_gram837_right : Option (Grid 12) := box27686_22_gram837_rightRows.map Grid.ofRows
private theorem box27686_22_gram837_right_eq : splitChild? row27686Orientation.signs box27686_22_gram836_left 0 0 1 10 (93948630028776) true = box27686_22_gram837_right := by decide +kernel

private theorem box27686_22_gram838_run : box27686_22_gram837_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram837_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram837_left

private def box27686_22_gram838_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram837_left 0 0 1 7 (-93948630028777) false).map Grid.toRows)
private def box27686_22_gram838_left : Option (Grid 12) := box27686_22_gram838_leftRows.map Grid.ofRows
private theorem box27686_22_gram838_left_eq : splitChild? row27686Orientation.signs box27686_22_gram837_left 0 0 1 7 (-93948630028777) false = box27686_22_gram838_left := by decide +kernel

private def box27686_22_gram838_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram837_left 0 0 1 7 (-93948630028777) true).map Grid.toRows)
private def box27686_22_gram838_right : Option (Grid 12) := box27686_22_gram838_rightRows.map Grid.ofRows
private theorem box27686_22_gram838_right_eq : splitChild? row27686Orientation.signs box27686_22_gram837_left 0 0 1 7 (-93948630028777) true = box27686_22_gram838_right := by decide +kernel

private def box27686_22_gram839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram838_left.bind (run row27686Orientation.signs 16 0x9174978391809840983084a7807387a187a3a3414371435154a1a47184717031))).map Grid.toRows)
private def box27686_22_gram839_run0 : Option (Grid 12) := box27686_22_gram839_run0Rows.map Grid.ofRows
private theorem box27686_22_gram839_run0_eq : (box27686_22_gram838_left.bind (run row27686Orientation.signs 16 0x9174978391809840983084a7807387a187a3a3414371435154a1a47184717031)) = box27686_22_gram839_run0 := by decide +kernel

private theorem box27686_22_gram839_run : box27686_22_gram838_left.bind (run row27686Orientation.signs 16 0x9174978391809840983084a7807387a187a3a3414371435154a1a47184717031) = box27686_22_gram839_run0 :=
  box27686_22_gram839_run0_eq

def box27686_22_gram839 : Tree 12 := .close 16 0x9174978391809840983084a7807387a187a3a3414371435154a1a47184717031
private theorem box27686_22_gram839_checked : box27686_22_gram839.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram838_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram839_run (by decide +kernel)

private def box27686_22_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram838_right.bind (run row27686Orientation.signs 32 0x817487a184908190981071949174978390839173807387a18091819091809810917497839810917497834031984084a78493807387a14371437587a375a154a1a471a3717031))).map Grid.toRows)
private def box27686_22_gram840_run0 : Option (Grid 12) := box27686_22_gram840_run0Rows.map Grid.ofRows
private theorem box27686_22_gram840_run0_eq : (box27686_22_gram838_right.bind (run row27686Orientation.signs 32 0x817487a184908190981071949174978390839173807387a18091819091809810917497839810917497834031984084a78493807387a14371437587a375a154a1a471a3717031)) = box27686_22_gram840_run0 := by decide +kernel

private def box27686_22_gram840_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram840_run0.bind (run row27686Orientation.signs 3 0x817487a18490))).map Grid.toRows)
private def box27686_22_gram840_run32 : Option (Grid 12) := box27686_22_gram840_run32Rows.map Grid.ofRows
private theorem box27686_22_gram840_run32_eq : (box27686_22_gram840_run0.bind (run row27686Orientation.signs 3 0x817487a18490)) = box27686_22_gram840_run32 := by decide +kernel

private theorem box27686_22_gram840_run : box27686_22_gram838_right.bind (run row27686Orientation.signs 35 0x817487a184908190981071949174978390839173807387a18091819091809810917497839810917497834031984084a78493807387a14371437587a375a154a1a471a3717031) = box27686_22_gram840_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x817487a184908190981071949174978390839173807387a18091819091809810917497839810917497834031984084a78493807387a14371437587a375a154a1a471a3717031 box27686_22_gram840_run0_eq (box27686_22_gram840_run32_eq)

def box27686_22_gram840 : Tree 12 := .close 35 0x817487a184908190981071949174978390839173807387a18091819091809810917497839810917497834031984084a78493807387a14371437587a375a154a1a471a3717031
private theorem box27686_22_gram840_checked : box27686_22_gram840.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram838_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram840_run (by decide +kernel)

def box27686_22_gram838 : Tree 12 := .split 0 0x0 1 7 (-93948630028777) box27686_22_gram839 box27686_22_gram840
private theorem box27686_22_gram838_checked : box27686_22_gram838.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram837_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram838_run box27686_22_gram838_left_eq box27686_22_gram838_right_eq box27686_22_gram839_checked box27686_22_gram840_checked

private theorem box27686_22_gram841_run : box27686_22_gram837_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram837_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram837_right

private def box27686_22_gram841_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram837_right 0 0 1 7 (-93948630028777) false).map Grid.toRows)
private def box27686_22_gram841_left : Option (Grid 12) := box27686_22_gram841_leftRows.map Grid.ofRows
private theorem box27686_22_gram841_left_eq : splitChild? row27686Orientation.signs box27686_22_gram837_right 0 0 1 7 (-93948630028777) false = box27686_22_gram841_left := by decide +kernel

private def box27686_22_gram841_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram837_right 0 0 1 7 (-93948630028777) true).map Grid.toRows)
private def box27686_22_gram841_right : Option (Grid 12) := box27686_22_gram841_rightRows.map Grid.ofRows
private theorem box27686_22_gram841_right_eq : splitChild? row27686Orientation.signs box27686_22_gram837_right 0 0 1 7 (-93948630028777) true = box27686_22_gram841_right := by decide +kernel

private def box27686_22_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram841_left.bind (run row27686Orientation.signs 9 0x87a3a3415041403143714351a94154a1a471))).map Grid.toRows)
private def box27686_22_gram842_run0 : Option (Grid 12) := box27686_22_gram842_run0Rows.map Grid.ofRows
private theorem box27686_22_gram842_run0_eq : (box27686_22_gram841_left.bind (run row27686Orientation.signs 9 0x87a3a3415041403143714351a94154a1a471)) = box27686_22_gram842_run0 := by decide +kernel

private theorem box27686_22_gram842_run : box27686_22_gram841_left.bind (run row27686Orientation.signs 9 0x87a3a3415041403143714351a94154a1a471) = box27686_22_gram842_run0 :=
  box27686_22_gram842_run0_eq

private def box27686_22_gram842_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram842_run0 0 0 3 7 (30273693016142) false).map Grid.toRows)
private def box27686_22_gram842_left : Option (Grid 12) := box27686_22_gram842_leftRows.map Grid.ofRows
private theorem box27686_22_gram842_left_eq : splitChild? row27686Orientation.signs box27686_22_gram842_run0 0 0 3 7 (30273693016142) false = box27686_22_gram842_left := by decide +kernel

private def box27686_22_gram842_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram842_run0 0 0 3 7 (30273693016142) true).map Grid.toRows)
private def box27686_22_gram842_right : Option (Grid 12) := box27686_22_gram842_rightRows.map Grid.ofRows
private theorem box27686_22_gram842_right_eq : splitChild? row27686Orientation.signs box27686_22_gram842_run0 0 0 3 7 (30273693016142) true = box27686_22_gram842_right := by decide +kernel

private def box27686_22_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram842_left.bind (run row27686Orientation.signs 18 0x91749783917387a1819091749783981091749783984084a7807387a187a38493a3717031))).map Grid.toRows)
private def box27686_22_gram843_run0 : Option (Grid 12) := box27686_22_gram843_run0Rows.map Grid.ofRows
private theorem box27686_22_gram843_run0_eq : (box27686_22_gram842_left.bind (run row27686Orientation.signs 18 0x91749783917387a1819091749783981091749783984084a7807387a187a38493a3717031)) = box27686_22_gram843_run0 := by decide +kernel

private theorem box27686_22_gram843_run : box27686_22_gram842_left.bind (run row27686Orientation.signs 18 0x91749783917387a1819091749783981091749783984084a7807387a187a38493a3717031) = box27686_22_gram843_run0 :=
  box27686_22_gram843_run0_eq

def box27686_22_gram843 : Tree 12 := .close 18 0x91749783917387a1819091749783981091749783984084a7807387a187a38493a3717031
private theorem box27686_22_gram843_checked : box27686_22_gram843.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram842_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram843_run (by decide +kernel)

private def box27686_22_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram842_right.bind (run row27686Orientation.signs 28 0x87a18791973181909180917497839873807387a198a09870a940974087a3a983a0738073a051a34197314031983087a38073914343717031))).map Grid.toRows)
private def box27686_22_gram844_run0 : Option (Grid 12) := box27686_22_gram844_run0Rows.map Grid.ofRows
private theorem box27686_22_gram844_run0_eq : (box27686_22_gram842_right.bind (run row27686Orientation.signs 28 0x87a18791973181909180917497839873807387a198a09870a940974087a3a983a0738073a051a34197314031983087a38073914343717031)) = box27686_22_gram844_run0 := by decide +kernel

private theorem box27686_22_gram844_run : box27686_22_gram842_right.bind (run row27686Orientation.signs 28 0x87a18791973181909180917497839873807387a198a09870a940974087a3a983a0738073a051a34197314031983087a38073914343717031) = box27686_22_gram844_run0 :=
  box27686_22_gram844_run0_eq

def box27686_22_gram844 : Tree 12 := .close 28 0x87a18791973181909180917497839873807387a198a09870a940974087a3a983a0738073a051a34197314031983087a38073914343717031
private theorem box27686_22_gram844_checked : box27686_22_gram844.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram842_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram844_run (by decide +kernel)

def box27686_22_gram842 : Tree 12 := .split 9 0x87a3a3415041403143714351a94154a1a471 3 7 (30273693016142) box27686_22_gram843 box27686_22_gram844
private theorem box27686_22_gram842_checked : box27686_22_gram842.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram841_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram842_run box27686_22_gram842_left_eq box27686_22_gram842_right_eq box27686_22_gram843_checked box27686_22_gram844_checked

private def box27686_22_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram841_right.bind (run row27686Orientation.signs 5 0xa341437143a7a471a371))).map Grid.toRows)
private def box27686_22_gram845_run0 : Option (Grid 12) := box27686_22_gram845_run0Rows.map Grid.ofRows
private theorem box27686_22_gram845_run0_eq : (box27686_22_gram841_right.bind (run row27686Orientation.signs 5 0xa341437143a7a471a371)) = box27686_22_gram845_run0 := by decide +kernel

private theorem box27686_22_gram845_run : box27686_22_gram841_right.bind (run row27686Orientation.signs 5 0xa341437143a7a471a371) = box27686_22_gram845_run0 :=
  box27686_22_gram845_run0_eq

private def box27686_22_gram845_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram845_run0 0 0 3 7 (30273693016142) false).map Grid.toRows)
private def box27686_22_gram845_left : Option (Grid 12) := box27686_22_gram845_leftRows.map Grid.ofRows
private theorem box27686_22_gram845_left_eq : splitChild? row27686Orientation.signs box27686_22_gram845_run0 0 0 3 7 (30273693016142) false = box27686_22_gram845_left := by decide +kernel

private def box27686_22_gram845_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram845_run0 0 0 3 7 (30273693016142) true).map Grid.toRows)
private def box27686_22_gram845_right : Option (Grid 12) := box27686_22_gram845_rightRows.map Grid.ofRows
private theorem box27686_22_gram845_right_eq : splitChild? row27686Orientation.signs box27686_22_gram845_run0 0 0 3 7 (30273693016142) true = box27686_22_gram845_right := by decide +kernel

private def box27686_22_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram845_left.bind (run row27686Orientation.signs 15 0x984084939840849398108473807387a1a341403187a39143a37143717031))).map Grid.toRows)
private def box27686_22_gram846_run0 : Option (Grid 12) := box27686_22_gram846_run0Rows.map Grid.ofRows
private theorem box27686_22_gram846_run0_eq : (box27686_22_gram845_left.bind (run row27686Orientation.signs 15 0x984084939840849398108473807387a1a341403187a39143a37143717031)) = box27686_22_gram846_run0 := by decide +kernel

private theorem box27686_22_gram846_run : box27686_22_gram845_left.bind (run row27686Orientation.signs 15 0x984084939840849398108473807387a1a341403187a39143a37143717031) = box27686_22_gram846_run0 :=
  box27686_22_gram846_run0_eq

private def box27686_22_gram846_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram846_run0 0 0 1 7 (-82539853424831) false).map Grid.toRows)
private def box27686_22_gram846_left : Option (Grid 12) := box27686_22_gram846_leftRows.map Grid.ofRows
private theorem box27686_22_gram846_left_eq : splitChild? row27686Orientation.signs box27686_22_gram846_run0 0 0 1 7 (-82539853424831) false = box27686_22_gram846_left := by decide +kernel

private def box27686_22_gram846_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram846_run0 0 0 1 7 (-82539853424831) true).map Grid.toRows)
private def box27686_22_gram846_right : Option (Grid 12) := box27686_22_gram846_rightRows.map Grid.ofRows
private theorem box27686_22_gram846_right_eq : splitChild? row27686Orientation.signs box27686_22_gram846_run0 0 0 1 7 (-82539853424831) true = box27686_22_gram846_right := by decide +kernel

private def box27686_22_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram846_left.bind (run row27686Orientation.signs 32 0xa084a073807387a18091a34184a0a490a9409140a09491748493a98397838173a07380738741a341403184a0981087a38493a07380739143a471a37143717031))).map Grid.toRows)
private def box27686_22_gram847_run0 : Option (Grid 12) := box27686_22_gram847_run0Rows.map Grid.ofRows
private theorem box27686_22_gram847_run0_eq : (box27686_22_gram846_left.bind (run row27686Orientation.signs 32 0xa084a073807387a18091a34184a0a490a9409140a09491748493a98397838173a07380738741a341403184a0981087a38493a07380739143a471a37143717031)) = box27686_22_gram847_run0 := by decide +kernel

private theorem box27686_22_gram847_run : box27686_22_gram846_left.bind (run row27686Orientation.signs 32 0xa084a073807387a18091a34184a0a490a9409140a09491748493a98397838173a07380738741a341403184a0981087a38493a07380739143a471a37143717031) = box27686_22_gram847_run0 :=
  box27686_22_gram847_run0_eq

def box27686_22_gram847 : Tree 12 := .close 32 0xa084a073807387a18091a34184a0a490a9409140a09491748493a98397838173a07380738741a341403184a0981087a38493a07380739143a471a37143717031
private theorem box27686_22_gram847_checked : box27686_22_gram847.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram846_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram847_run (by decide +kernel)

private def box27686_22_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram846_right.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b781b571b398b1989810b794b1849174b193b78397838173807387a18741b39898a381738741a940984087a38493a983817384715371a341403184a03270981087a3a0738073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_22_gram848_run0 : Option (Grid 12) := box27686_22_gram848_run0Rows.map Grid.ofRows
private theorem box27686_22_gram848_run0_eq : (box27686_22_gram846_right.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b781b571b398b1989810b794b1849174b193b78397838173807387a18741b39898a381738741a940984087a38493a983817384715371a341403184a03270981087a3a0738073914375a1a471a37143717031)) = box27686_22_gram848_run0 := by decide +kernel

private def box27686_22_gram848_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram848_run0.bind (run row27686Orientation.signs 14 0x52b6b573b2735273b753b781b571b398b1989810b794b1849174b193))).map Grid.toRows)
private def box27686_22_gram848_run32 : Option (Grid 12) := box27686_22_gram848_run32Rows.map Grid.ofRows
private theorem box27686_22_gram848_run32_eq : (box27686_22_gram848_run0.bind (run row27686Orientation.signs 14 0x52b6b573b2735273b753b781b571b398b1989810b794b1849174b193)) = box27686_22_gram848_run32 := by decide +kernel

private theorem box27686_22_gram848_run : box27686_22_gram846_right.bind (run row27686Orientation.signs 46 0x52b6b573b2735273b753b781b571b398b1989810b794b1849174b193b78397838173807387a18741b39898a381738741a940984087a38493a983817384715371a341403184a03270981087a3a0738073914375a1a471a37143717031) = box27686_22_gram848_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x52b6b573b2735273b753b781b571b398b1989810b794b1849174b193b78397838173807387a18741b39898a381738741a940984087a38493a983817384715371a341403184a03270981087a3a0738073914375a1a471a37143717031 box27686_22_gram848_run0_eq (box27686_22_gram848_run32_eq)

def box27686_22_gram848 : Tree 12 := .close 46 0x52b6b573b2735273b753b781b571b398b1989810b794b1849174b193b78397838173807387a18741b39898a381738741a940984087a38493a983817384715371a341403184a03270981087a3a0738073914375a1a471a37143717031
private theorem box27686_22_gram848_checked : box27686_22_gram848.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram846_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram848_run (by decide +kernel)

def box27686_22_gram846 : Tree 12 := .split 15 0x984084939840849398108473807387a1a341403187a39143a37143717031 1 7 (-82539853424831) box27686_22_gram847 box27686_22_gram848
private theorem box27686_22_gram846_checked : box27686_22_gram846.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram845_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram846_run box27686_22_gram846_left_eq box27686_22_gram846_right_eq box27686_22_gram847_checked box27686_22_gram848_checked

private def box27686_22_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram845_right.bind (run row27686Orientation.signs 11 0x9840849398308473807387a1403187a3a37143717031))).map Grid.toRows)
private def box27686_22_gram849_run0 : Option (Grid 12) := box27686_22_gram849_run0Rows.map Grid.ofRows
private theorem box27686_22_gram849_run0_eq : (box27686_22_gram845_right.bind (run row27686Orientation.signs 11 0x9840849398308473807387a1403187a3a37143717031)) = box27686_22_gram849_run0 := by decide +kernel

private theorem box27686_22_gram849_run : box27686_22_gram845_right.bind (run row27686Orientation.signs 11 0x9840849398308473807387a1403187a3a37143717031) = box27686_22_gram849_run0 :=
  box27686_22_gram849_run0_eq

private def box27686_22_gram849_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram849_run0 0 0 1 7 (-82539853424831) false).map Grid.toRows)
private def box27686_22_gram849_left : Option (Grid 12) := box27686_22_gram849_leftRows.map Grid.ofRows
private theorem box27686_22_gram849_left_eq : splitChild? row27686Orientation.signs box27686_22_gram849_run0 0 0 1 7 (-82539853424831) false = box27686_22_gram849_left := by decide +kernel

private def box27686_22_gram849_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram849_run0 0 0 1 7 (-82539853424831) true).map Grid.toRows)
private def box27686_22_gram849_right : Option (Grid 12) := box27686_22_gram849_rightRows.map Grid.ofRows
private theorem box27686_22_gram849_right_eq : splitChild? row27686Orientation.signs box27686_22_gram849_run0 0 0 1 7 (-82539853424831) true = box27686_22_gram849_right := by decide +kernel

private def box27686_22_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram849_left.bind (run row27686Orientation.signs 17 0x80a4a0948493a983a073a341403184a09810a0738073914387a1a471a37143717031))).map Grid.toRows)
private def box27686_22_gram850_run0 : Option (Grid 12) := box27686_22_gram850_run0Rows.map Grid.ofRows
private theorem box27686_22_gram850_run0_eq : (box27686_22_gram849_left.bind (run row27686Orientation.signs 17 0x80a4a0948493a983a073a341403184a09810a0738073914387a1a471a37143717031)) = box27686_22_gram850_run0 := by decide +kernel

private theorem box27686_22_gram850_run : box27686_22_gram849_left.bind (run row27686Orientation.signs 17 0x80a4a0948493a983a073a341403184a09810a0738073914387a1a471a37143717031) = box27686_22_gram850_run0 :=
  box27686_22_gram850_run0_eq

def box27686_22_gram850 : Tree 12 := .close 17 0x80a4a0948493a983a073a341403184a09810a0738073914387a1a471a37143717031
private theorem box27686_22_gram850_checked : box27686_22_gram850.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram849_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram850_run (by decide +kernel)

private def box27686_22_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram849_right.bind (run row27686Orientation.signs 32 0x93a8a398a974a9839783987387a1a4819731a38791749783817387a187418173874187a38493817384718741a34184a0981087a38493a0739143a471a37143717031))).map Grid.toRows)
private def box27686_22_gram851_run0 : Option (Grid 12) := box27686_22_gram851_run0Rows.map Grid.ofRows
private theorem box27686_22_gram851_run0_eq : (box27686_22_gram849_right.bind (run row27686Orientation.signs 32 0x93a8a398a974a9839783987387a1a4819731a38791749783817387a187418173874187a38493817384718741a34184a0981087a38493a0739143a471a37143717031)) = box27686_22_gram851_run0 := by decide +kernel

private def box27686_22_gram851_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram851_run0.bind (run row27686Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box27686_22_gram851_run32 : Option (Grid 12) := box27686_22_gram851_run32Rows.map Grid.ofRows
private theorem box27686_22_gram851_run32_eq : (box27686_22_gram851_run0.bind (run row27686Orientation.signs 1 0x93a8)) = box27686_22_gram851_run32 := by decide +kernel

private theorem box27686_22_gram851_run : box27686_22_gram849_right.bind (run row27686Orientation.signs 33 0x93a8a398a974a9839783987387a1a4819731a38791749783817387a187418173874187a38493817384718741a34184a0981087a38493a0739143a471a37143717031) = box27686_22_gram851_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x93a8a398a974a9839783987387a1a4819731a38791749783817387a187418173874187a38493817384718741a34184a0981087a38493a0739143a471a37143717031 box27686_22_gram851_run0_eq (box27686_22_gram851_run32_eq)

def box27686_22_gram851 : Tree 12 := .close 33 0x93a8a398a974a9839783987387a1a4819731a38791749783817387a187418173874187a38493817384718741a34184a0981087a38493a0739143a471a37143717031
private theorem box27686_22_gram851_checked : box27686_22_gram851.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram849_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram851_run (by decide +kernel)

def box27686_22_gram849 : Tree 12 := .split 11 0x9840849398308473807387a1403187a3a37143717031 1 7 (-82539853424831) box27686_22_gram850 box27686_22_gram851
private theorem box27686_22_gram849_checked : box27686_22_gram849.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram845_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram849_run box27686_22_gram849_left_eq box27686_22_gram849_right_eq box27686_22_gram850_checked box27686_22_gram851_checked

def box27686_22_gram845 : Tree 12 := .split 5 0xa341437143a7a471a371 3 7 (30273693016142) box27686_22_gram846 box27686_22_gram849
private theorem box27686_22_gram845_checked : box27686_22_gram845.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram841_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram845_run box27686_22_gram845_left_eq box27686_22_gram845_right_eq box27686_22_gram846_checked box27686_22_gram849_checked

def box27686_22_gram841 : Tree 12 := .split 0 0x0 1 7 (-93948630028777) box27686_22_gram842 box27686_22_gram845
private theorem box27686_22_gram841_checked : box27686_22_gram841.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram837_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram841_run box27686_22_gram841_left_eq box27686_22_gram841_right_eq box27686_22_gram842_checked box27686_22_gram845_checked

def box27686_22_gram837 : Tree 12 := .split 0 0x0 1 10 (93948630028776) box27686_22_gram838 box27686_22_gram841
private theorem box27686_22_gram837_checked : box27686_22_gram837.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram836_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram837_run box27686_22_gram837_left_eq box27686_22_gram837_right_eq box27686_22_gram838_checked box27686_22_gram841_checked

private theorem box27686_22_gram852_run : box27686_22_gram836_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram836_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram836_right

private def box27686_22_gram852_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram836_right 0 0 1 10 (93948630028776) false).map Grid.toRows)
private def box27686_22_gram852_left : Option (Grid 12) := box27686_22_gram852_leftRows.map Grid.ofRows
private theorem box27686_22_gram852_left_eq : splitChild? row27686Orientation.signs box27686_22_gram836_right 0 0 1 10 (93948630028776) false = box27686_22_gram852_left := by decide +kernel

private def box27686_22_gram852_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram836_right 0 0 1 10 (93948630028776) true).map Grid.toRows)
private def box27686_22_gram852_right : Option (Grid 12) := box27686_22_gram852_rightRows.map Grid.ofRows
private theorem box27686_22_gram852_right_eq : splitChild? row27686Orientation.signs box27686_22_gram836_right 0 0 1 10 (93948630028776) true = box27686_22_gram852_right := by decide +kernel

private theorem box27686_22_gram853_run : box27686_22_gram852_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram852_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram852_left

private def box27686_22_gram853_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram852_left 0 0 1 7 (-93948630028777) false).map Grid.toRows)
private def box27686_22_gram853_left : Option (Grid 12) := box27686_22_gram853_leftRows.map Grid.ofRows
private theorem box27686_22_gram853_left_eq : splitChild? row27686Orientation.signs box27686_22_gram852_left 0 0 1 7 (-93948630028777) false = box27686_22_gram853_left := by decide +kernel

private def box27686_22_gram853_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram852_left 0 0 1 7 (-93948630028777) true).map Grid.toRows)
private def box27686_22_gram853_right : Option (Grid 12) := box27686_22_gram853_rightRows.map Grid.ofRows
private theorem box27686_22_gram853_right_eq : splitChild? row27686Orientation.signs box27686_22_gram852_left 0 0 1 7 (-93948630028777) true = box27686_22_gram853_right := by decide +kernel

private def box27686_22_gram854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram853_left.bind (run row27686Orientation.signs 11 0x87a3a051a3415041403143714351a94175a154a1a471))).map Grid.toRows)
private def box27686_22_gram854_run0 : Option (Grid 12) := box27686_22_gram854_run0Rows.map Grid.ofRows
private theorem box27686_22_gram854_run0_eq : (box27686_22_gram853_left.bind (run row27686Orientation.signs 11 0x87a3a051a3415041403143714351a94175a154a1a471)) = box27686_22_gram854_run0 := by decide +kernel

private theorem box27686_22_gram854_run : box27686_22_gram853_left.bind (run row27686Orientation.signs 11 0x87a3a051a3415041403143714351a94175a154a1a471) = box27686_22_gram854_run0 :=
  box27686_22_gram854_run0_eq

private def box27686_22_gram854_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram854_run0 0 0 3 7 (53975386756422) false).map Grid.toRows)
private def box27686_22_gram854_left : Option (Grid 12) := box27686_22_gram854_leftRows.map Grid.ofRows
private theorem box27686_22_gram854_left_eq : splitChild? row27686Orientation.signs box27686_22_gram854_run0 0 0 3 7 (53975386756422) false = box27686_22_gram854_left := by decide +kernel

private def box27686_22_gram854_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram854_run0 0 0 3 7 (53975386756422) true).map Grid.toRows)
private def box27686_22_gram854_right : Option (Grid 12) := box27686_22_gram854_rightRows.map Grid.ofRows
private theorem box27686_22_gram854_right_eq : splitChild? row27686Orientation.signs box27686_22_gram854_run0 0 0 3 7 (53975386756422) true = box27686_22_gram854_right := by decide +kernel

private def box27686_22_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram854_left.bind (run row27686Orientation.signs 12 0x874184a084909830a073807387a1403187a3849343717031))).map Grid.toRows)
private def box27686_22_gram855_run0 : Option (Grid 12) := box27686_22_gram855_run0Rows.map Grid.ofRows
private theorem box27686_22_gram855_run0_eq : (box27686_22_gram854_left.bind (run row27686Orientation.signs 12 0x874184a084909830a073807387a1403187a3849343717031)) = box27686_22_gram855_run0 := by decide +kernel

private theorem box27686_22_gram855_run : box27686_22_gram854_left.bind (run row27686Orientation.signs 12 0x874184a084909830a073807387a1403187a3849343717031) = box27686_22_gram855_run0 :=
  box27686_22_gram855_run0_eq

def box27686_22_gram855 : Tree 12 := .close 12 0x874184a084909830a073807387a1403187a3849343717031
private theorem box27686_22_gram855_checked : box27686_22_gram855.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram854_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram855_run (by decide +kernel)

private def box27686_22_gram856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram854_right.bind (run row27686Orientation.signs 16 0x981090a89174a98397838173807387a1a051a940983087a3a073807350737031))).map Grid.toRows)
private def box27686_22_gram856_run0 : Option (Grid 12) := box27686_22_gram856_run0Rows.map Grid.ofRows
private theorem box27686_22_gram856_run0_eq : (box27686_22_gram854_right.bind (run row27686Orientation.signs 16 0x981090a89174a98397838173807387a1a051a940983087a3a073807350737031)) = box27686_22_gram856_run0 := by decide +kernel

private theorem box27686_22_gram856_run : box27686_22_gram854_right.bind (run row27686Orientation.signs 16 0x981090a89174a98397838173807387a1a051a940983087a3a073807350737031) = box27686_22_gram856_run0 :=
  box27686_22_gram856_run0_eq

def box27686_22_gram856 : Tree 12 := .close 16 0x981090a89174a98397838173807387a1a051a940983087a3a073807350737031
private theorem box27686_22_gram856_checked : box27686_22_gram856.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram854_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram856_run (by decide +kernel)

def box27686_22_gram854 : Tree 12 := .split 11 0x87a3a051a3415041403143714351a94175a154a1a471 3 7 (53975386756422) box27686_22_gram855 box27686_22_gram856
private theorem box27686_22_gram854_checked : box27686_22_gram854.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram853_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram854_run box27686_22_gram854_left_eq box27686_22_gram854_right_eq box27686_22_gram855_checked box27686_22_gram856_checked

private def box27686_22_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram853_right.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_22_gram857_run0 : Option (Grid 12) := box27686_22_gram857_run0Rows.map Grid.ofRows
private theorem box27686_22_gram857_run0_eq : (box27686_22_gram853_right.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_22_gram857_run0 := by decide +kernel

private theorem box27686_22_gram857_run : box27686_22_gram853_right.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_22_gram857_run0 :=
  box27686_22_gram857_run0_eq

private def box27686_22_gram857_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram857_run0 0 0 3 7 (53975386756422) false).map Grid.toRows)
private def box27686_22_gram857_left : Option (Grid 12) := box27686_22_gram857_leftRows.map Grid.ofRows
private theorem box27686_22_gram857_left_eq : splitChild? row27686Orientation.signs box27686_22_gram857_run0 0 0 3 7 (53975386756422) false = box27686_22_gram857_left := by decide +kernel

private def box27686_22_gram857_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram857_run0 0 0 3 7 (53975386756422) true).map Grid.toRows)
private def box27686_22_gram857_right : Option (Grid 12) := box27686_22_gram857_rightRows.map Grid.ofRows
private theorem box27686_22_gram857_right_eq : splitChild? row27686Orientation.signs box27686_22_gram857_run0 0 0 3 7 (53975386756422) true = box27686_22_gram857_right := by decide +kernel

private def box27686_22_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram857_left.bind (run row27686Orientation.signs 18 0x981081a491749783a481847187418490984084a7807387a1403187a38493a37143717031))).map Grid.toRows)
private def box27686_22_gram858_run0 : Option (Grid 12) := box27686_22_gram858_run0Rows.map Grid.ofRows
private theorem box27686_22_gram858_run0_eq : (box27686_22_gram857_left.bind (run row27686Orientation.signs 18 0x981081a491749783a481847187418490984084a7807387a1403187a38493a37143717031)) = box27686_22_gram858_run0 := by decide +kernel

private theorem box27686_22_gram858_run : box27686_22_gram857_left.bind (run row27686Orientation.signs 18 0x981081a491749783a481847187418490984084a7807387a1403187a38493a37143717031) = box27686_22_gram858_run0 :=
  box27686_22_gram858_run0_eq

def box27686_22_gram858 : Tree 12 := .close 18 0x981081a491749783a481847187418490984084a7807387a1403187a38493a37143717031
private theorem box27686_22_gram858_checked : box27686_22_gram858.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram857_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram858_run (by decide +kernel)

private def box27686_22_gram859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram857_right.bind (run row27686Orientation.signs 16 0xa1848174a481847187418490983084a7807387a1403187a38493a37143717031))).map Grid.toRows)
private def box27686_22_gram859_run0 : Option (Grid 12) := box27686_22_gram859_run0Rows.map Grid.ofRows
private theorem box27686_22_gram859_run0_eq : (box27686_22_gram857_right.bind (run row27686Orientation.signs 16 0xa1848174a481847187418490983084a7807387a1403187a38493a37143717031)) = box27686_22_gram859_run0 := by decide +kernel

private theorem box27686_22_gram859_run : box27686_22_gram857_right.bind (run row27686Orientation.signs 16 0xa1848174a481847187418490983084a7807387a1403187a38493a37143717031) = box27686_22_gram859_run0 :=
  box27686_22_gram859_run0_eq

def box27686_22_gram859 : Tree 12 := .close 16 0xa1848174a481847187418490983084a7807387a1403187a38493a37143717031
private theorem box27686_22_gram859_checked : box27686_22_gram859.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram857_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram859_run (by decide +kernel)

def box27686_22_gram857 : Tree 12 := .split 3 0x435154a1a471 3 7 (53975386756422) box27686_22_gram858 box27686_22_gram859
private theorem box27686_22_gram857_checked : box27686_22_gram857.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram853_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram857_run box27686_22_gram857_left_eq box27686_22_gram857_right_eq box27686_22_gram858_checked box27686_22_gram859_checked

def box27686_22_gram853 : Tree 12 := .split 0 0x0 1 7 (-93948630028777) box27686_22_gram854 box27686_22_gram857
private theorem box27686_22_gram853_checked : box27686_22_gram853.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram852_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram853_run box27686_22_gram853_left_eq box27686_22_gram853_right_eq box27686_22_gram854_checked box27686_22_gram857_checked

private def box27686_22_gram860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram852_right.bind (run row27686Orientation.signs 2 0xa941a471))).map Grid.toRows)
private def box27686_22_gram860_run0 : Option (Grid 12) := box27686_22_gram860_run0Rows.map Grid.ofRows
private theorem box27686_22_gram860_run0_eq : (box27686_22_gram852_right.bind (run row27686Orientation.signs 2 0xa941a471)) = box27686_22_gram860_run0 := by decide +kernel

private theorem box27686_22_gram860_run : box27686_22_gram852_right.bind (run row27686Orientation.signs 2 0xa941a471) = box27686_22_gram860_run0 :=
  box27686_22_gram860_run0_eq

private def box27686_22_gram860_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram860_run0 0 0 1 7 (-93948630028777) false).map Grid.toRows)
private def box27686_22_gram860_left : Option (Grid 12) := box27686_22_gram860_leftRows.map Grid.ofRows
private theorem box27686_22_gram860_left_eq : splitChild? row27686Orientation.signs box27686_22_gram860_run0 0 0 1 7 (-93948630028777) false = box27686_22_gram860_left := by decide +kernel

private def box27686_22_gram860_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram860_run0 0 0 1 7 (-93948630028777) true).map Grid.toRows)
private def box27686_22_gram860_right : Option (Grid 12) := box27686_22_gram860_rightRows.map Grid.ofRows
private theorem box27686_22_gram860_right_eq : splitChild? row27686Orientation.signs box27686_22_gram860_run0 0 0 1 7 (-93948630028777) true = box27686_22_gram860_right := by decide +kernel

private def box27686_22_gram861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram860_left.bind (run row27686Orientation.signs 8 0x4351a051507375a154a1a47197317031))).map Grid.toRows)
private def box27686_22_gram861_run0 : Option (Grid 12) := box27686_22_gram861_run0Rows.map Grid.ofRows
private theorem box27686_22_gram861_run0_eq : (box27686_22_gram860_left.bind (run row27686Orientation.signs 8 0x4351a051507375a154a1a47197317031)) = box27686_22_gram861_run0 := by decide +kernel

private theorem box27686_22_gram861_run : box27686_22_gram860_left.bind (run row27686Orientation.signs 8 0x4351a051507375a154a1a47197317031) = box27686_22_gram861_run0 :=
  box27686_22_gram861_run0_eq

private def box27686_22_gram861_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram861_run0 0 0 3 7 (53975386756422) false).map Grid.toRows)
private def box27686_22_gram861_left : Option (Grid 12) := box27686_22_gram861_leftRows.map Grid.ofRows
private theorem box27686_22_gram861_left_eq : splitChild? row27686Orientation.signs box27686_22_gram861_run0 0 0 3 7 (53975386756422) false = box27686_22_gram861_left := by decide +kernel

private def box27686_22_gram861_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram861_run0 0 0 3 7 (53975386756422) true).map Grid.toRows)
private def box27686_22_gram861_right : Option (Grid 12) := box27686_22_gram861_rightRows.map Grid.ofRows
private theorem box27686_22_gram861_right_eq : splitChild? row27686Orientation.signs box27686_22_gram861_run0 0 0 3 7 (53975386756422) true = box27686_22_gram861_right := by decide +kernel

private def box27686_22_gram862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram861_left.bind (run row27686Orientation.signs 29 0x981081a780a47194a084917481939783874198a084a08490918084308493a9839173807387a19870a940974087a380a3a073a341403143717031))).map Grid.toRows)
private def box27686_22_gram862_run0 : Option (Grid 12) := box27686_22_gram862_run0Rows.map Grid.ofRows
private theorem box27686_22_gram862_run0_eq : (box27686_22_gram861_left.bind (run row27686Orientation.signs 29 0x981081a780a47194a084917481939783874198a084a08490918084308493a9839173807387a19870a940974087a380a3a073a341403143717031)) = box27686_22_gram862_run0 := by decide +kernel

private theorem box27686_22_gram862_run : box27686_22_gram861_left.bind (run row27686Orientation.signs 29 0x981081a780a47194a084917481939783874198a084a08490918084308493a9839173807387a19870a940974087a380a3a073a341403143717031) = box27686_22_gram862_run0 :=
  box27686_22_gram862_run0_eq

def box27686_22_gram862 : Tree 12 := .close 29 0x981081a780a47194a084917481939783874198a084a08490918084308493a9839173807387a19870a940974087a380a3a073a341403143717031
private theorem box27686_22_gram862_checked : box27686_22_gram862.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram861_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram862_run (by decide +kernel)

private def box27686_22_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram861_right.bind (run row27686Orientation.signs 4 0x9740403143717031))).map Grid.toRows)
private def box27686_22_gram863_run0 : Option (Grid 12) := box27686_22_gram863_run0Rows.map Grid.ofRows
private theorem box27686_22_gram863_run0_eq : (box27686_22_gram861_right.bind (run row27686Orientation.signs 4 0x9740403143717031)) = box27686_22_gram863_run0 := by decide +kernel

private theorem box27686_22_gram863_run : box27686_22_gram861_right.bind (run row27686Orientation.signs 4 0x9740403143717031) = box27686_22_gram863_run0 :=
  box27686_22_gram863_run0_eq

private def box27686_22_gram863_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram863_run0 0 0 1 10 (105357406632722) false).map Grid.toRows)
private def box27686_22_gram863_left : Option (Grid 12) := box27686_22_gram863_leftRows.map Grid.ofRows
private theorem box27686_22_gram863_left_eq : splitChild? row27686Orientation.signs box27686_22_gram863_run0 0 0 1 10 (105357406632722) false = box27686_22_gram863_left := by decide +kernel

private def box27686_22_gram863_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram863_run0 0 0 1 10 (105357406632722) true).map Grid.toRows)
private def box27686_22_gram863_right : Option (Grid 12) := box27686_22_gram863_rightRows.map Grid.ofRows
private theorem box27686_22_gram863_right_eq : splitChild? row27686Orientation.signs box27686_22_gram863_run0 0 0 1 10 (105357406632722) true = box27686_22_gram863_right := by decide +kernel

private def box27686_22_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram863_left.bind (run row27686Orientation.signs 12 0x90a8a983807387a19870a94087a380a3a073a471a051a341))).map Grid.toRows)
private def box27686_22_gram864_run0 : Option (Grid 12) := box27686_22_gram864_run0Rows.map Grid.ofRows
private theorem box27686_22_gram864_run0_eq : (box27686_22_gram863_left.bind (run row27686Orientation.signs 12 0x90a8a983807387a19870a94087a380a3a073a471a051a341)) = box27686_22_gram864_run0 := by decide +kernel

private theorem box27686_22_gram864_run : box27686_22_gram863_left.bind (run row27686Orientation.signs 12 0x90a8a983807387a19870a94087a380a3a073a471a051a341) = box27686_22_gram864_run0 :=
  box27686_22_gram864_run0_eq

def box27686_22_gram864 : Tree 12 := .close 12 0x90a8a983807387a19870a94087a380a3a073a471a051a341
private theorem box27686_22_gram864_checked : box27686_22_gram864.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram863_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram864_run (by decide +kernel)

private def box27686_22_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram863_right.bind (run row27686Orientation.signs 15 0x90a8807387a198a0983087a3a9838073a341a94087a3a073a471a051a341))).map Grid.toRows)
private def box27686_22_gram865_run0 : Option (Grid 12) := box27686_22_gram865_run0Rows.map Grid.ofRows
private theorem box27686_22_gram865_run0_eq : (box27686_22_gram863_right.bind (run row27686Orientation.signs 15 0x90a8807387a198a0983087a3a9838073a341a94087a3a073a471a051a341)) = box27686_22_gram865_run0 := by decide +kernel

private theorem box27686_22_gram865_run : box27686_22_gram863_right.bind (run row27686Orientation.signs 15 0x90a8807387a198a0983087a3a9838073a341a94087a3a073a471a051a341) = box27686_22_gram865_run0 :=
  box27686_22_gram865_run0_eq

def box27686_22_gram865 : Tree 12 := .close 15 0x90a8807387a198a0983087a3a9838073a341a94087a3a073a471a051a341
private theorem box27686_22_gram865_checked : box27686_22_gram865.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram863_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram865_run (by decide +kernel)

def box27686_22_gram863 : Tree 12 := .split 4 0x9740403143717031 1 10 (105357406632722) box27686_22_gram864 box27686_22_gram865
private theorem box27686_22_gram863_checked : box27686_22_gram863.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram861_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram863_run box27686_22_gram863_left_eq box27686_22_gram863_right_eq box27686_22_gram864_checked box27686_22_gram865_checked

def box27686_22_gram861 : Tree 12 := .split 8 0x4351a051507375a154a1a47197317031 3 7 (53975386756422) box27686_22_gram862 box27686_22_gram863
private theorem box27686_22_gram861_checked : box27686_22_gram861.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram860_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram861_run box27686_22_gram861_left_eq box27686_22_gram861_right_eq box27686_22_gram862_checked box27686_22_gram863_checked

private def box27686_22_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram860_right.bind (run row27686Orientation.signs 6 0x954143a775a154a1a471a371))).map Grid.toRows)
private def box27686_22_gram866_run0 : Option (Grid 12) := box27686_22_gram866_run0Rows.map Grid.ofRows
private theorem box27686_22_gram866_run0_eq : (box27686_22_gram860_right.bind (run row27686Orientation.signs 6 0x954143a775a154a1a471a371)) = box27686_22_gram866_run0 := by decide +kernel

private theorem box27686_22_gram866_run : box27686_22_gram860_right.bind (run row27686Orientation.signs 6 0x954143a775a154a1a471a371) = box27686_22_gram866_run0 :=
  box27686_22_gram866_run0_eq

private def box27686_22_gram866_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram866_run0 0 0 3 7 (53975386756422) false).map Grid.toRows)
private def box27686_22_gram866_left : Option (Grid 12) := box27686_22_gram866_leftRows.map Grid.ofRows
private theorem box27686_22_gram866_left_eq : splitChild? row27686Orientation.signs box27686_22_gram866_run0 0 0 3 7 (53975386756422) false = box27686_22_gram866_left := by decide +kernel

private def box27686_22_gram866_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram866_run0 0 0 3 7 (53975386756422) true).map Grid.toRows)
private def box27686_22_gram866_right : Option (Grid 12) := box27686_22_gram866_rightRows.map Grid.ofRows
private theorem box27686_22_gram866_right_eq : splitChild? row27686Orientation.signs box27686_22_gram866_run0 0 0 3 7 (53975386756422) true = box27686_22_gram866_right := by decide +kernel

private def box27686_22_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram866_left.bind (run row27686Orientation.signs 32 0x93a8a398a9749783987387a1a981a481a971a4718471a3718741973184909810719491748193978398739173807387a1809197319031917481939783987387a197418193987391738741973198109174849397839840849384a098308430807387a187a3a073a051a34140315073a37143717031))).map Grid.toRows)
private def box27686_22_gram867_run0 : Option (Grid 12) := box27686_22_gram867_run0Rows.map Grid.ofRows
private theorem box27686_22_gram867_run0_eq : (box27686_22_gram866_left.bind (run row27686Orientation.signs 32 0x93a8a398a9749783987387a1a981a481a971a4718471a3718741973184909810719491748193978398739173807387a1809197319031917481939783987387a197418193987391738741973198109174849397839840849384a098308430807387a187a3a073a051a34140315073a37143717031)) = box27686_22_gram867_run0 := by decide +kernel

private def box27686_22_gram867_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram867_run0.bind (run row27686Orientation.signs 26 0x93a8a398a9749783987387a1a981a481a971a4718471a3718741973184909810719491748193978398739173807387a180919731))).map Grid.toRows)
private def box27686_22_gram867_run32 : Option (Grid 12) := box27686_22_gram867_run32Rows.map Grid.ofRows
private theorem box27686_22_gram867_run32_eq : (box27686_22_gram867_run0.bind (run row27686Orientation.signs 26 0x93a8a398a9749783987387a1a981a481a971a4718471a3718741973184909810719491748193978398739173807387a180919731)) = box27686_22_gram867_run32 := by decide +kernel

private theorem box27686_22_gram867_run : box27686_22_gram866_left.bind (run row27686Orientation.signs 58 0x93a8a398a9749783987387a1a981a481a971a4718471a3718741973184909810719491748193978398739173807387a1809197319031917481939783987387a197418193987391738741973198109174849397839840849384a098308430807387a187a3a073a051a34140315073a37143717031) = box27686_22_gram867_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x93a8a398a9749783987387a1a981a481a971a4718471a3718741973184909810719491748193978398739173807387a1809197319031917481939783987387a197418193987391738741973198109174849397839840849384a098308430807387a187a3a073a051a34140315073a37143717031 box27686_22_gram867_run0_eq (box27686_22_gram867_run32_eq)

def box27686_22_gram867 : Tree 12 := .close 58 0x93a8a398a9749783987387a1a981a481a971a4718471a3718741973184909810719491748193978398739173807387a1809197319031917481939783987387a197418193987391738741973198109174849397839840849384a098308430807387a187a3a073a051a34140315073a37143717031
private theorem box27686_22_gram867_checked : box27686_22_gram867.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram866_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram867_run (by decide +kernel)

private def box27686_22_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram866_right.bind (run row27686Orientation.signs 5 0xa0514031507343717031))).map Grid.toRows)
private def box27686_22_gram868_run0 : Option (Grid 12) := box27686_22_gram868_run0Rows.map Grid.ofRows
private theorem box27686_22_gram868_run0_eq : (box27686_22_gram866_right.bind (run row27686Orientation.signs 5 0xa0514031507343717031)) = box27686_22_gram868_run0 := by decide +kernel

private theorem box27686_22_gram868_run : box27686_22_gram866_right.bind (run row27686Orientation.signs 5 0xa0514031507343717031) = box27686_22_gram868_run0 :=
  box27686_22_gram868_run0_eq

private def box27686_22_gram868_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram868_run0 0 0 1 7 (-82539853424831) false).map Grid.toRows)
private def box27686_22_gram868_left : Option (Grid 12) := box27686_22_gram868_leftRows.map Grid.ofRows
private theorem box27686_22_gram868_left_eq : splitChild? row27686Orientation.signs box27686_22_gram868_run0 0 0 1 7 (-82539853424831) false = box27686_22_gram868_left := by decide +kernel

private def box27686_22_gram868_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram868_run0 0 0 1 7 (-82539853424831) true).map Grid.toRows)
private def box27686_22_gram868_right : Option (Grid 12) := box27686_22_gram868_rightRows.map Grid.ofRows
private theorem box27686_22_gram868_right_eq : splitChild? row27686Orientation.signs box27686_22_gram868_run0 0 0 1 7 (-82539853424831) true = box27686_22_gram868_right := by decide +kernel

private def box27686_22_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram868_left.bind (run row27686Orientation.signs 24 0x981091a490a480a4a08491748493a98397838473a073807387a19871a341a940974087a39143a471a371437197317031))).map Grid.toRows)
private def box27686_22_gram869_run0 : Option (Grid 12) := box27686_22_gram869_run0Rows.map Grid.ofRows
private theorem box27686_22_gram869_run0_eq : (box27686_22_gram868_left.bind (run row27686Orientation.signs 24 0x981091a490a480a4a08491748493a98397838473a073807387a19871a341a940974087a39143a471a371437197317031)) = box27686_22_gram869_run0 := by decide +kernel

private theorem box27686_22_gram869_run : box27686_22_gram868_left.bind (run row27686Orientation.signs 24 0x981091a490a480a4a08491748493a98397838473a073807387a19871a341a940974087a39143a471a371437197317031) = box27686_22_gram869_run0 :=
  box27686_22_gram869_run0_eq

def box27686_22_gram869 : Tree 12 := .close 24 0x981091a490a480a4a08491748493a98397838473a073807387a19871a341a940974087a39143a471a371437197317031
private theorem box27686_22_gram869_checked : box27686_22_gram869.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram868_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram869_run (by decide +kernel)

private def box27686_22_gram870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram868_right.bind (run row27686Orientation.signs 25 0x81a7817487a1874184938193917398438471874184a0917484939783807387a19871974087a3975395439143a37143717031))).map Grid.toRows)
private def box27686_22_gram870_run0 : Option (Grid 12) := box27686_22_gram870_run0Rows.map Grid.ofRows
private theorem box27686_22_gram870_run0_eq : (box27686_22_gram868_right.bind (run row27686Orientation.signs 25 0x81a7817487a1874184938193917398438471874184a0917484939783807387a19871974087a3975395439143a37143717031)) = box27686_22_gram870_run0 := by decide +kernel

private theorem box27686_22_gram870_run : box27686_22_gram868_right.bind (run row27686Orientation.signs 25 0x81a7817487a1874184938193917398438471874184a0917484939783807387a19871974087a3975395439143a37143717031) = box27686_22_gram870_run0 :=
  box27686_22_gram870_run0_eq

def box27686_22_gram870 : Tree 12 := .close 25 0x81a7817487a1874184938193917398438471874184a0917484939783807387a19871974087a3975395439143a37143717031
private theorem box27686_22_gram870_checked : box27686_22_gram870.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram868_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram870_run (by decide +kernel)

def box27686_22_gram868 : Tree 12 := .split 5 0xa0514031507343717031 1 7 (-82539853424831) box27686_22_gram869 box27686_22_gram870
private theorem box27686_22_gram868_checked : box27686_22_gram868.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram866_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram868_run box27686_22_gram868_left_eq box27686_22_gram868_right_eq box27686_22_gram869_checked box27686_22_gram870_checked

def box27686_22_gram866 : Tree 12 := .split 6 0x954143a775a154a1a471a371 3 7 (53975386756422) box27686_22_gram867 box27686_22_gram868
private theorem box27686_22_gram866_checked : box27686_22_gram866.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram860_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram866_run box27686_22_gram866_left_eq box27686_22_gram866_right_eq box27686_22_gram867_checked box27686_22_gram868_checked

def box27686_22_gram860 : Tree 12 := .split 2 0xa941a471 1 7 (-93948630028777) box27686_22_gram861 box27686_22_gram866
private theorem box27686_22_gram860_checked : box27686_22_gram860.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram852_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram860_run box27686_22_gram860_left_eq box27686_22_gram860_right_eq box27686_22_gram861_checked box27686_22_gram866_checked

def box27686_22_gram852 : Tree 12 := .split 0 0x0 1 10 (93948630028776) box27686_22_gram853 box27686_22_gram860
private theorem box27686_22_gram852_checked : box27686_22_gram852.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram836_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram852_run box27686_22_gram852_left_eq box27686_22_gram852_right_eq box27686_22_gram853_checked box27686_22_gram860_checked

def box27686_22_gram836 : Tree 12 := .split 0 0x0 3 7 (42124539886282) box27686_22_gram837 box27686_22_gram852
private theorem box27686_22_gram836_checked : box27686_22_gram836.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram802_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram836_run box27686_22_gram836_left_eq box27686_22_gram836_right_eq box27686_22_gram837_checked box27686_22_gram852_checked

def box27686_22_gram802 : Tree 12 := .split 0 0x0 1 10 (71131076820883) box27686_22_gram803 box27686_22_gram836
theorem box27686_22_gram802_checked : box27686_22_gram802.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram801_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram802_run box27686_22_gram802_left_eq box27686_22_gram802_right_eq box27686_22_gram803_checked box27686_22_gram836_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
