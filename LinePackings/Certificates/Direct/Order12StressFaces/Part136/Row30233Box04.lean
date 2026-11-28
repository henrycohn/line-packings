module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30233Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30233Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30233 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30233_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30233Pattern row30233Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box30233_4_start : Option (Grid 12) := box30233_4_startRows.map Grid.ofRows
private theorem box30233_4_start_eq : (some (angleStart row30233Pattern row30233Cuts (205265626766245, 205635062673177))) = box30233_4_start := by decide +kernel

private def box30233_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_4_start.bind (run row30233Orientation.signs 2 0x87a66072))).map Grid.toRows)
private def box30233_4_gram0_run0 : Option (Grid 12) := box30233_4_gram0_run0Rows.map Grid.ofRows
private theorem box30233_4_gram0_run0_eq : (box30233_4_start.bind (run row30233Orientation.signs 2 0x87a66072)) = box30233_4_gram0_run0 := by decide +kernel

private theorem box30233_4_gram0_run : box30233_4_start.bind (run row30233Orientation.signs 2 0x87a66072) = box30233_4_gram0_run0 :=
  box30233_4_gram0_run0_eq

private def box30233_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_4_gram0_run0 0 0 0 6 (126825762067798) false).map Grid.toRows)
private def box30233_4_gram0_left : Option (Grid 12) := box30233_4_gram0_leftRows.map Grid.ofRows
private theorem box30233_4_gram0_left_eq : splitChild? row30233Orientation.signs box30233_4_gram0_run0 0 0 0 6 (126825762067798) false = box30233_4_gram0_left := by decide +kernel

private def box30233_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_4_gram0_run0 0 0 0 6 (126825762067798) true).map Grid.toRows)
private def box30233_4_gram0_right : Option (Grid 12) := box30233_4_gram0_rightRows.map Grid.ofRows
private theorem box30233_4_gram0_right_eq : splitChild? row30233Orientation.signs box30233_4_gram0_run0 0 0 0 6 (126825762067798) true = box30233_4_gram0_right := by decide +kernel

private def box30233_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_4_gram0_left.bind (run row30233Orientation.signs 32 0xb398b083807298b181b087a282708130b08387a28072827087a2827087a28072827087a280728230807287a282a6823080a6a086a08380a6a072a062a0638063a3623260))).map Grid.toRows)
private def box30233_4_gram1_run0 : Option (Grid 12) := box30233_4_gram1_run0Rows.map Grid.ofRows
private theorem box30233_4_gram1_run0_eq : (box30233_4_gram0_left.bind (run row30233Orientation.signs 32 0xb398b083807298b181b087a282708130b08387a28072827087a2827087a28072827087a280728230807287a282a6823080a6a086a08380a6a072a062a0638063a3623260)) = box30233_4_gram1_run0 := by decide +kernel

private def box30233_4_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_4_gram1_run0.bind (run row30233Orientation.signs 2 0xb398b083))).map Grid.toRows)
private def box30233_4_gram1_run32 : Option (Grid 12) := box30233_4_gram1_run32Rows.map Grid.ofRows
private theorem box30233_4_gram1_run32_eq : (box30233_4_gram1_run0.bind (run row30233Orientation.signs 2 0xb398b083)) = box30233_4_gram1_run32 := by decide +kernel

private theorem box30233_4_gram1_run : box30233_4_gram0_left.bind (run row30233Orientation.signs 34 0xb398b083807298b181b087a282708130b08387a28072827087a2827087a28072827087a280728230807287a282a6823080a6a086a08380a6a072a062a0638063a3623260) = box30233_4_gram1_run32 :=
  run_from_eq row30233Orientation.signs 32 2 0xb398b083807298b181b087a282708130b08387a28072827087a2827087a28072827087a280728230807287a282a6823080a6a086a08380a6a072a062a0638063a3623260 box30233_4_gram1_run0_eq (box30233_4_gram1_run32_eq)

private def box30233_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_4_gram1_run32 0 0 1 3 (78329576057873) false).map Grid.toRows)
private def box30233_4_gram1_left : Option (Grid 12) := box30233_4_gram1_leftRows.map Grid.ofRows
private theorem box30233_4_gram1_left_eq : splitChild? row30233Orientation.signs box30233_4_gram1_run32 0 0 1 3 (78329576057873) false = box30233_4_gram1_left := by decide +kernel

private def box30233_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_4_gram1_run32 0 0 1 3 (78329576057873) true).map Grid.toRows)
private def box30233_4_gram1_right : Option (Grid 12) := box30233_4_gram1_rightRows.map Grid.ofRows
private theorem box30233_4_gram1_right_eq : splitChild? row30233Orientation.signs box30233_4_gram1_run32 0 0 1 3 (78329576057873) true = box30233_4_gram1_right := by decide +kernel

private def box30233_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_4_gram1_left.bind (run row30233Orientation.signs 12 0xb130b31031b8b39898b3b183b083b041403181b08130b310))).map Grid.toRows)
private def box30233_4_gram2_run0 : Option (Grid 12) := box30233_4_gram2_run0Rows.map Grid.ofRows
private theorem box30233_4_gram2_run0_eq : (box30233_4_gram1_left.bind (run row30233Orientation.signs 12 0xb130b31031b8b39898b3b183b083b041403181b08130b310)) = box30233_4_gram2_run0 := by decide +kernel

private theorem box30233_4_gram2_run : box30233_4_gram1_left.bind (run row30233Orientation.signs 12 0xb130b31031b8b39898b3b183b083b041403181b08130b310) = box30233_4_gram2_run0 :=
  box30233_4_gram2_run0_eq

def box30233_4_gram2 : Tree 12 := .close 12 0xb130b31031b8b39898b3b183b083b041403181b08130b310
private theorem box30233_4_gram2_checked : box30233_4_gram2.checkToFrom row30233Orientation.signs (fun _ => false) box30233_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box30233_4_gram2_run (by decide +kernel)

private def box30233_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_4_gram1_right.bind (run row30233Orientation.signs 1 0x8130))).map Grid.toRows)
private def box30233_4_gram3_run0 : Option (Grid 12) := box30233_4_gram3_run0Rows.map Grid.ofRows
private theorem box30233_4_gram3_run0_eq : (box30233_4_gram1_right.bind (run row30233Orientation.signs 1 0x8130)) = box30233_4_gram3_run0 := by decide +kernel

private theorem box30233_4_gram3_run : box30233_4_gram1_right.bind (run row30233Orientation.signs 1 0x8130) = box30233_4_gram3_run0 :=
  box30233_4_gram3_run0_eq

def box30233_4_gram3 : Tree 12 := .close 1 0x8130
private theorem box30233_4_gram3_checked : box30233_4_gram3.checkToFrom row30233Orientation.signs (fun _ => false) box30233_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box30233_4_gram3_run (by decide +kernel)

def box30233_4_gram1 : Tree 12 := .split 34 0xb398b083807298b181b087a282708130b08387a28072827087a2827087a28072827087a280728230807287a282a6823080a6a086a08380a6a072a062a0638063a3623260 1 3 (78329576057873) box30233_4_gram2 box30233_4_gram3
private theorem box30233_4_gram1_checked : box30233_4_gram1.checkToFrom row30233Orientation.signs (fun _ => false) box30233_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box30233_4_gram1_run box30233_4_gram1_left_eq box30233_4_gram1_right_eq box30233_4_gram2_checked box30233_4_gram3_checked

private def box30233_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_4_gram0_right.bind (run row30233Orientation.signs 1 0x3270))).map Grid.toRows)
private def box30233_4_gram4_run0 : Option (Grid 12) := box30233_4_gram4_run0Rows.map Grid.ofRows
private theorem box30233_4_gram4_run0_eq : (box30233_4_gram0_right.bind (run row30233Orientation.signs 1 0x3270)) = box30233_4_gram4_run0 := by decide +kernel

private theorem box30233_4_gram4_run : box30233_4_gram0_right.bind (run row30233Orientation.signs 1 0x3270) = box30233_4_gram4_run0 :=
  box30233_4_gram4_run0_eq

private def box30233_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_4_gram4_run0 0 0 1 3 (78329576057873) false).map Grid.toRows)
private def box30233_4_gram4_left : Option (Grid 12) := box30233_4_gram4_leftRows.map Grid.ofRows
private theorem box30233_4_gram4_left_eq : splitChild? row30233Orientation.signs box30233_4_gram4_run0 0 0 1 3 (78329576057873) false = box30233_4_gram4_left := by decide +kernel

private def box30233_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_4_gram4_run0 0 0 1 3 (78329576057873) true).map Grid.toRows)
private def box30233_4_gram4_right : Option (Grid 12) := box30233_4_gram4_rightRows.map Grid.ofRows
private theorem box30233_4_gram4_right_eq : splitChild? row30233Orientation.signs box30233_4_gram4_run0 0 0 1 3 (78329576057873) true = box30233_4_gram4_right := by decide +kernel

private def box30233_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_4_gram4_left.bind (run row30233Orientation.signs 1 0x9143))).map Grid.toRows)
private def box30233_4_gram5_run0 : Option (Grid 12) := box30233_4_gram5_run0Rows.map Grid.ofRows
private theorem box30233_4_gram5_run0_eq : (box30233_4_gram4_left.bind (run row30233Orientation.signs 1 0x9143)) = box30233_4_gram5_run0 := by decide +kernel

private theorem box30233_4_gram5_run : box30233_4_gram4_left.bind (run row30233Orientation.signs 1 0x9143) = box30233_4_gram5_run0 :=
  box30233_4_gram5_run0_eq

private def box30233_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_4_gram5_run0 0 0 0 6 (166230412370487) false).map Grid.toRows)
private def box30233_4_gram5_left : Option (Grid 12) := box30233_4_gram5_leftRows.map Grid.ofRows
private theorem box30233_4_gram5_left_eq : splitChild? row30233Orientation.signs box30233_4_gram5_run0 0 0 0 6 (166230412370487) false = box30233_4_gram5_left := by decide +kernel

private def box30233_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_4_gram5_run0 0 0 0 6 (166230412370487) true).map Grid.toRows)
private def box30233_4_gram5_right : Option (Grid 12) := box30233_4_gram5_rightRows.map Grid.ofRows
private theorem box30233_4_gram5_right_eq : splitChild? row30233Orientation.signs box30233_4_gram5_run0 0 0 0 6 (166230412370487) true = box30233_4_gram5_right := by decide +kernel

private def box30233_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_4_gram5_left.bind (run row30233Orientation.signs 12 0x83a0a36080a6a076706360a2a062a076a0637063a3623260))).map Grid.toRows)
private def box30233_4_gram6_run0 : Option (Grid 12) := box30233_4_gram6_run0Rows.map Grid.ofRows
private theorem box30233_4_gram6_run0_eq : (box30233_4_gram5_left.bind (run row30233Orientation.signs 12 0x83a0a36080a6a076706360a2a062a076a0637063a3623260)) = box30233_4_gram6_run0 := by decide +kernel

private theorem box30233_4_gram6_run : box30233_4_gram5_left.bind (run row30233Orientation.signs 12 0x83a0a36080a6a076706360a2a062a076a0637063a3623260) = box30233_4_gram6_run0 :=
  box30233_4_gram6_run0_eq

def box30233_4_gram6 : Tree 12 := .close 12 0x83a0a36080a6a076706360a2a062a076a0637063a3623260
private theorem box30233_4_gram6_checked : box30233_4_gram6.checkToFrom row30233Orientation.signs (fun _ => false) box30233_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box30233_4_gram6_run (by decide +kernel)

private def box30233_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_4_gram5_right.bind (run row30233Orientation.signs 3 0x327070633260))).map Grid.toRows)
private def box30233_4_gram7_run0 : Option (Grid 12) := box30233_4_gram7_run0Rows.map Grid.ofRows
private theorem box30233_4_gram7_run0_eq : (box30233_4_gram5_right.bind (run row30233Orientation.signs 3 0x327070633260)) = box30233_4_gram7_run0 := by decide +kernel

private theorem box30233_4_gram7_run : box30233_4_gram5_right.bind (run row30233Orientation.signs 3 0x327070633260) = box30233_4_gram7_run0 :=
  box30233_4_gram7_run0_eq

private def box30233_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_4_gram7_run0 0 0 1 3 (48117257992891) false).map Grid.toRows)
private def box30233_4_gram7_left : Option (Grid 12) := box30233_4_gram7_leftRows.map Grid.ofRows
private theorem box30233_4_gram7_left_eq : splitChild? row30233Orientation.signs box30233_4_gram7_run0 0 0 1 3 (48117257992891) false = box30233_4_gram7_left := by decide +kernel

private def box30233_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_4_gram7_run0 0 0 1 3 (48117257992891) true).map Grid.toRows)
private def box30233_4_gram7_right : Option (Grid 12) := box30233_4_gram7_rightRows.map Grid.ofRows
private theorem box30233_4_gram7_right_eq : splitChild? row30233Orientation.signs box30233_4_gram7_run0 0 0 1 3 (48117257992891) true = box30233_4_gram7_right := by decide +kernel

private def box30233_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_4_gram7_left.bind (run row30233Orientation.signs 15 0x32a732a6a38686a3a683a372a3b8ba61b691b391b631612021939143b391))).map Grid.toRows)
private def box30233_4_gram8_run0 : Option (Grid 12) := box30233_4_gram8_run0Rows.map Grid.ofRows
private theorem box30233_4_gram8_run0_eq : (box30233_4_gram7_left.bind (run row30233Orientation.signs 15 0x32a732a6a38686a3a683a372a3b8ba61b691b391b631612021939143b391)) = box30233_4_gram8_run0 := by decide +kernel

private theorem box30233_4_gram8_run : box30233_4_gram7_left.bind (run row30233Orientation.signs 15 0x32a732a6a38686a3a683a372a3b8ba61b691b391b631612021939143b391) = box30233_4_gram8_run0 :=
  box30233_4_gram8_run0_eq

def box30233_4_gram8 : Tree 12 := .close 15 0x32a732a6a38686a3a683a372a3b8ba61b691b391b631612021939143b391
private theorem box30233_4_gram8_checked : box30233_4_gram8.checkToFrom row30233Orientation.signs (fun _ => false) box30233_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box30233_4_gram8_run (by decide +kernel)

private def box30233_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_4_gram7_right.bind (run row30233Orientation.signs 11 0xa372a362a36161b9a3b8b6a8b391ba61b691b6316130))).map Grid.toRows)
private def box30233_4_gram9_run0 : Option (Grid 12) := box30233_4_gram9_run0Rows.map Grid.ofRows
private theorem box30233_4_gram9_run0_eq : (box30233_4_gram7_right.bind (run row30233Orientation.signs 11 0xa372a362a36161b9a3b8b6a8b391ba61b691b6316130)) = box30233_4_gram9_run0 := by decide +kernel

private theorem box30233_4_gram9_run : box30233_4_gram7_right.bind (run row30233Orientation.signs 11 0xa372a362a36161b9a3b8b6a8b391ba61b691b6316130) = box30233_4_gram9_run0 :=
  box30233_4_gram9_run0_eq

def box30233_4_gram9 : Tree 12 := .close 11 0xa372a362a36161b9a3b8b6a8b391ba61b691b6316130
private theorem box30233_4_gram9_checked : box30233_4_gram9.checkToFrom row30233Orientation.signs (fun _ => false) box30233_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box30233_4_gram9_run (by decide +kernel)

def box30233_4_gram7 : Tree 12 := .split 3 0x327070633260 1 3 (48117257992891) box30233_4_gram8 box30233_4_gram9
private theorem box30233_4_gram7_checked : box30233_4_gram7.checkToFrom row30233Orientation.signs (fun _ => false) box30233_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box30233_4_gram7_run box30233_4_gram7_left_eq box30233_4_gram7_right_eq box30233_4_gram8_checked box30233_4_gram9_checked

def box30233_4_gram5 : Tree 12 := .split 1 0x9143 0 6 (166230412370487) box30233_4_gram6 box30233_4_gram7
private theorem box30233_4_gram5_checked : box30233_4_gram5.checkToFrom row30233Orientation.signs (fun _ => false) box30233_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box30233_4_gram5_run box30233_4_gram5_left_eq box30233_4_gram5_right_eq box30233_4_gram6_checked box30233_4_gram7_checked

private def box30233_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_4_gram4_right.bind (run row30233Orientation.signs 3 0x506250212130))).map Grid.toRows)
private def box30233_4_gram10_run0 : Option (Grid 12) := box30233_4_gram10_run0Rows.map Grid.ofRows
private theorem box30233_4_gram10_run0_eq : (box30233_4_gram4_right.bind (run row30233Orientation.signs 3 0x506250212130)) = box30233_4_gram10_run0 := by decide +kernel

private theorem box30233_4_gram10_run : box30233_4_gram4_right.bind (run row30233Orientation.signs 3 0x506250212130) = box30233_4_gram10_run0 :=
  box30233_4_gram10_run0_eq

private def box30233_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_4_gram10_run0 0 0 0 6 (166230412370487) false).map Grid.toRows)
private def box30233_4_gram10_left : Option (Grid 12) := box30233_4_gram10_leftRows.map Grid.ofRows
private theorem box30233_4_gram10_left_eq : splitChild? row30233Orientation.signs box30233_4_gram10_run0 0 0 0 6 (166230412370487) false = box30233_4_gram10_left := by decide +kernel

private def box30233_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_4_gram10_run0 0 0 0 6 (166230412370487) true).map Grid.toRows)
private def box30233_4_gram10_right : Option (Grid 12) := box30233_4_gram10_rightRows.map Grid.ofRows
private theorem box30233_4_gram10_right_eq : splitChild? row30233Orientation.signs box30233_4_gram10_run0 0 0 0 6 (166230412370487) true = box30233_4_gram10_right := by decide +kernel

private def box30233_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_4_gram10_left.bind (run row30233Orientation.signs 5 0x5021213032a7a3623260))).map Grid.toRows)
private def box30233_4_gram11_run0 : Option (Grid 12) := box30233_4_gram11_run0Rows.map Grid.ofRows
private theorem box30233_4_gram11_run0_eq : (box30233_4_gram10_left.bind (run row30233Orientation.signs 5 0x5021213032a7a3623260)) = box30233_4_gram11_run0 := by decide +kernel

private theorem box30233_4_gram11_run : box30233_4_gram10_left.bind (run row30233Orientation.signs 5 0x5021213032a7a3623260) = box30233_4_gram11_run0 :=
  box30233_4_gram11_run0_eq

def box30233_4_gram11 : Tree 12 := .close 5 0x5021213032a7a3623260
private theorem box30233_4_gram11_checked : box30233_4_gram11.checkToFrom row30233Orientation.signs (fun _ => false) box30233_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box30233_4_gram11_run (by decide +kernel)

private def box30233_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_4_gram10_right.bind (run row30233Orientation.signs 15 0xa0626052a05150212130a07660a2a152a05132702150a076706350626520))).map Grid.toRows)
private def box30233_4_gram12_run0 : Option (Grid 12) := box30233_4_gram12_run0Rows.map Grid.ofRows
private theorem box30233_4_gram12_run0_eq : (box30233_4_gram10_right.bind (run row30233Orientation.signs 15 0xa0626052a05150212130a07660a2a152a05132702150a076706350626520)) = box30233_4_gram12_run0 := by decide +kernel

private theorem box30233_4_gram12_run : box30233_4_gram10_right.bind (run row30233Orientation.signs 15 0xa0626052a05150212130a07660a2a152a05132702150a076706350626520) = box30233_4_gram12_run0 :=
  box30233_4_gram12_run0_eq

def box30233_4_gram12 : Tree 12 := .close 15 0xa0626052a05150212130a07660a2a152a05132702150a076706350626520
private theorem box30233_4_gram12_checked : box30233_4_gram12.checkToFrom row30233Orientation.signs (fun _ => false) box30233_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box30233_4_gram12_run (by decide +kernel)

def box30233_4_gram10 : Tree 12 := .split 3 0x506250212130 0 6 (166230412370487) box30233_4_gram11 box30233_4_gram12
private theorem box30233_4_gram10_checked : box30233_4_gram10.checkToFrom row30233Orientation.signs (fun _ => false) box30233_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box30233_4_gram10_run box30233_4_gram10_left_eq box30233_4_gram10_right_eq box30233_4_gram11_checked box30233_4_gram12_checked

def box30233_4_gram4 : Tree 12 := .split 1 0x3270 1 3 (78329576057873) box30233_4_gram5 box30233_4_gram10
private theorem box30233_4_gram4_checked : box30233_4_gram4.checkToFrom row30233Orientation.signs (fun _ => false) box30233_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box30233_4_gram4_run box30233_4_gram4_left_eq box30233_4_gram4_right_eq box30233_4_gram5_checked box30233_4_gram10_checked

def box30233_4_gram0 : Tree 12 := .split 2 0x87a66072 0 6 (126825762067798) box30233_4_gram1 box30233_4_gram4
private theorem box30233_4_gram0_checked : box30233_4_gram0.checkToFrom row30233Orientation.signs (fun _ => false) box30233_4_start = true :=
  Tree.checkToFrom_split_eq box30233_4_gram0_run box30233_4_gram0_left_eq box30233_4_gram0_right_eq box30233_4_gram1_checked box30233_4_gram4_checked

def box30233_4 : CoherenceTree 12 := .box box30233_4_gram0

theorem box30233_4_checked : box30233_4.withAngles row30233Pattern row30233Orientation.signs row30233Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30233Pattern) (s := row30233Orientation.signs) (cuts := row30233Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box30233_4_gram0)
    box30233_4_start_eq box30233_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
