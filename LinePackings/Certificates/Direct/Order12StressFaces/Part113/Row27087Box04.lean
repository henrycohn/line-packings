module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27087Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27087Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27087 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27087_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27087Pattern row27087Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box27087_4_start : Option (Grid 12) := box27087_4_startRows.map Grid.ofRows
private theorem box27087_4_start_eq : (some (angleStart row27087Pattern row27087Cuts (205265626766245, 205635062673177))) = box27087_4_start := by decide +kernel

private def box27087_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_4_start.bind (run row27087Orientation.signs 9 0xa2533210215050212150a573a04361529041))).map Grid.toRows)
private def box27087_4_gram0_run0 : Option (Grid 12) := box27087_4_gram0_run0Rows.map Grid.ofRows
private theorem box27087_4_gram0_run0_eq : (box27087_4_start.bind (run row27087Orientation.signs 9 0xa2533210215050212150a573a04361529041)) = box27087_4_gram0_run0 := by decide +kernel

private theorem box27087_4_gram0_run : box27087_4_start.bind (run row27087Orientation.signs 9 0xa2533210215050212150a573a04361529041) = box27087_4_gram0_run0 :=
  box27087_4_gram0_run0_eq

private def box27087_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_4_gram0_run0 0 0 3 7 (111770001300543) false).map Grid.toRows)
private def box27087_4_gram0_left : Option (Grid 12) := box27087_4_gram0_leftRows.map Grid.ofRows
private theorem box27087_4_gram0_left_eq : splitChild? row27087Orientation.signs box27087_4_gram0_run0 0 0 3 7 (111770001300543) false = box27087_4_gram0_left := by decide +kernel

private def box27087_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_4_gram0_run0 0 0 3 7 (111770001300543) true).map Grid.toRows)
private def box27087_4_gram0_right : Option (Grid 12) := box27087_4_gram0_rightRows.map Grid.ofRows
private theorem box27087_4_gram0_right_eq : splitChild? row27087Orientation.signs box27087_4_gram0_run0 0 0 3 7 (111770001300543) true = box27087_4_gram0_right := by decide +kernel

private theorem box27087_4_gram1_run : box27087_4_gram0_left.bind (run row27087Orientation.signs 0 0x0) = box27087_4_gram0_left :=
  run_from_zero row27087Orientation.signs 0 box27087_4_gram0_left

private def box27087_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_4_gram0_left 0 0 0 7 (109407824049231) false).map Grid.toRows)
private def box27087_4_gram1_left : Option (Grid 12) := box27087_4_gram1_leftRows.map Grid.ofRows
private theorem box27087_4_gram1_left_eq : splitChild? row27087Orientation.signs box27087_4_gram0_left 0 0 0 7 (109407824049231) false = box27087_4_gram1_left := by decide +kernel

private def box27087_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_4_gram0_left 0 0 0 7 (109407824049231) true).map Grid.toRows)
private def box27087_4_gram1_right : Option (Grid 12) := box27087_4_gram1_rightRows.map Grid.ofRows
private theorem box27087_4_gram1_right_eq : splitChild? row27087Orientation.signs box27087_4_gram0_left 0 0 0 7 (109407824049231) true = box27087_4_gram1_right := by decide +kernel

private theorem box27087_4_gram2_run : box27087_4_gram1_left.bind (run row27087Orientation.signs 0 0x0) = box27087_4_gram1_left :=
  run_from_zero row27087Orientation.signs 0 box27087_4_gram1_left

private def box27087_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_4_gram1_left 0 0 3 7 (64837470614226) false).map Grid.toRows)
private def box27087_4_gram2_left : Option (Grid 12) := box27087_4_gram2_leftRows.map Grid.ofRows
private theorem box27087_4_gram2_left_eq : splitChild? row27087Orientation.signs box27087_4_gram1_left 0 0 3 7 (64837470614226) false = box27087_4_gram2_left := by decide +kernel

private def box27087_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_4_gram1_left 0 0 3 7 (64837470614226) true).map Grid.toRows)
private def box27087_4_gram2_right : Option (Grid 12) := box27087_4_gram2_rightRows.map Grid.ofRows
private theorem box27087_4_gram2_right_eq : splitChild? row27087Orientation.signs box27087_4_gram1_left 0 0 3 7 (64837470614226) true = box27087_4_gram2_right := by decide +kernel

private def box27087_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_4_gram2_left.bind (run row27087Orientation.signs 2 0x312032a7))).map Grid.toRows)
private def box27087_4_gram3_run0 : Option (Grid 12) := box27087_4_gram3_run0Rows.map Grid.ofRows
private theorem box27087_4_gram3_run0_eq : (box27087_4_gram2_left.bind (run row27087Orientation.signs 2 0x312032a7)) = box27087_4_gram3_run0 := by decide +kernel

private theorem box27087_4_gram3_run : box27087_4_gram2_left.bind (run row27087Orientation.signs 2 0x312032a7) = box27087_4_gram3_run0 :=
  box27087_4_gram3_run0_eq

def box27087_4_gram3 : Tree 12 := .close 2 0x312032a7
private theorem box27087_4_gram3_checked : box27087_4_gram3.checkToFrom row27087Orientation.signs (fun _ => false) box27087_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box27087_4_gram3_run (by decide +kernel)

private theorem box27087_4_gram4_run : box27087_4_gram2_right.bind (run row27087Orientation.signs 0 0x0) = box27087_4_gram2_right :=
  run_from_zero row27087Orientation.signs 0 box27087_4_gram2_right

private def box27087_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_4_gram2_right 0 0 0 7 (63656381988570) false).map Grid.toRows)
private def box27087_4_gram4_left : Option (Grid 12) := box27087_4_gram4_leftRows.map Grid.ofRows
private theorem box27087_4_gram4_left_eq : splitChild? row27087Orientation.signs box27087_4_gram2_right 0 0 0 7 (63656381988570) false = box27087_4_gram4_left := by decide +kernel

private def box27087_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_4_gram2_right 0 0 0 7 (63656381988570) true).map Grid.toRows)
private def box27087_4_gram4_right : Option (Grid 12) := box27087_4_gram4_rightRows.map Grid.ofRows
private theorem box27087_4_gram4_right_eq : splitChild? row27087Orientation.signs box27087_4_gram2_right 0 0 0 7 (63656381988570) true = box27087_4_gram4_right := by decide +kernel

private def box27087_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_4_gram4_left.bind (run row27087Orientation.signs 9 0xa073a043a372a07270327320321021303270))).map Grid.toRows)
private def box27087_4_gram5_run0 : Option (Grid 12) := box27087_4_gram5_run0Rows.map Grid.ofRows
private theorem box27087_4_gram5_run0_eq : (box27087_4_gram4_left.bind (run row27087Orientation.signs 9 0xa073a043a372a07270327320321021303270)) = box27087_4_gram5_run0 := by decide +kernel

private theorem box27087_4_gram5_run : box27087_4_gram4_left.bind (run row27087Orientation.signs 9 0xa073a043a372a07270327320321021303270) = box27087_4_gram5_run0 :=
  box27087_4_gram5_run0_eq

def box27087_4_gram5 : Tree 12 := .close 9 0xa073a043a372a07270327320321021303270
private theorem box27087_4_gram5_checked : box27087_4_gram5.checkToFrom row27087Orientation.signs (fun _ => false) box27087_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box27087_4_gram5_run (by decide +kernel)

private def box27087_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_4_gram4_right.bind (run row27087Orientation.signs 21 0x4230321042a774a07430213032a770a3a073a25332707340a5303210423174a042a02130a07232707430))).map Grid.toRows)
private def box27087_4_gram6_run0 : Option (Grid 12) := box27087_4_gram6_run0Rows.map Grid.ofRows
private theorem box27087_4_gram6_run0_eq : (box27087_4_gram4_right.bind (run row27087Orientation.signs 21 0x4230321042a774a07430213032a770a3a073a25332707340a5303210423174a042a02130a07232707430)) = box27087_4_gram6_run0 := by decide +kernel

private theorem box27087_4_gram6_run : box27087_4_gram4_right.bind (run row27087Orientation.signs 21 0x4230321042a774a07430213032a770a3a073a25332707340a5303210423174a042a02130a07232707430) = box27087_4_gram6_run0 :=
  box27087_4_gram6_run0_eq

def box27087_4_gram6 : Tree 12 := .close 21 0x4230321042a774a07430213032a770a3a073a25332707340a5303210423174a042a02130a07232707430
private theorem box27087_4_gram6_checked : box27087_4_gram6.checkToFrom row27087Orientation.signs (fun _ => false) box27087_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box27087_4_gram6_run (by decide +kernel)

def box27087_4_gram4 : Tree 12 := .split 0 0x0 0 7 (63656381988570) box27087_4_gram5 box27087_4_gram6
private theorem box27087_4_gram4_checked : box27087_4_gram4.checkToFrom row27087Orientation.signs (fun _ => false) box27087_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box27087_4_gram4_run box27087_4_gram4_left_eq box27087_4_gram4_right_eq box27087_4_gram5_checked box27087_4_gram6_checked

def box27087_4_gram2 : Tree 12 := .split 0 0x0 3 7 (64837470614226) box27087_4_gram3 box27087_4_gram4
private theorem box27087_4_gram2_checked : box27087_4_gram2.checkToFrom row27087Orientation.signs (fun _ => false) box27087_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box27087_4_gram2_run box27087_4_gram2_left_eq box27087_4_gram2_right_eq box27087_4_gram3_checked box27087_4_gram4_checked

private def box27087_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_4_gram1_right.bind (run row27087Orientation.signs 32 0x80a37083a07280a37083a07280a37083a07280a37083a07280a37083a07280a37083a07280a37083a07280a37083a07280a37083a07280a37083a07280a37083a0727091713080a3a072709197407130))).map Grid.toRows)
private def box27087_4_gram7_run0 : Option (Grid 12) := box27087_4_gram7_run0Rows.map Grid.ofRows
private theorem box27087_4_gram7_run0_eq : (box27087_4_gram1_right.bind (run row27087Orientation.signs 32 0x80a37083a07280a37083a07280a37083a07280a37083a07280a37083a07280a37083a07280a37083a07280a37083a07280a37083a07280a37083a07280a37083a0727091713080a3a072709197407130)) = box27087_4_gram7_run0 := by decide +kernel

private def box27087_4_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_4_gram7_run0.bind (run row27087Orientation.signs 8 0x80a37083a07280a37083a07280a37083))).map Grid.toRows)
private def box27087_4_gram7_run32 : Option (Grid 12) := box27087_4_gram7_run32Rows.map Grid.ofRows
private theorem box27087_4_gram7_run32_eq : (box27087_4_gram7_run0.bind (run row27087Orientation.signs 8 0x80a37083a07280a37083a07280a37083)) = box27087_4_gram7_run32 := by decide +kernel

private theorem box27087_4_gram7_run : box27087_4_gram1_right.bind (run row27087Orientation.signs 40 0x80a37083a07280a37083a07280a37083a07280a37083a07280a37083a07280a37083a07280a37083a07280a37083a07280a37083a07280a37083a07280a37083a0727091713080a3a072709197407130) = box27087_4_gram7_run32 :=
  run_from_eq row27087Orientation.signs 32 8 0x80a37083a07280a37083a07280a37083a07280a37083a07280a37083a07280a37083a07280a37083a07280a37083a07280a37083a07280a37083a07280a37083a0727091713080a3a072709197407130 box27087_4_gram7_run0_eq (box27087_4_gram7_run32_eq)

private def box27087_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_4_gram7_run32 0 0 3 7 (64837470614226) false).map Grid.toRows)
private def box27087_4_gram7_left : Option (Grid 12) := box27087_4_gram7_leftRows.map Grid.ofRows
private theorem box27087_4_gram7_left_eq : splitChild? row27087Orientation.signs box27087_4_gram7_run32 0 0 3 7 (64837470614226) false = box27087_4_gram7_left := by decide +kernel

private def box27087_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_4_gram7_run32 0 0 3 7 (64837470614226) true).map Grid.toRows)
private def box27087_4_gram7_right : Option (Grid 12) := box27087_4_gram7_rightRows.map Grid.ofRows
private theorem box27087_4_gram7_right_eq : splitChild? row27087Orientation.signs box27087_4_gram7_run32 0 0 3 7 (64837470614226) true = box27087_4_gram7_right := by decide +kernel

private def box27087_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_4_gram7_left.bind (run row27087Orientation.signs 4 0x70a3a08370838073))).map Grid.toRows)
private def box27087_4_gram8_run0 : Option (Grid 12) := box27087_4_gram8_run0Rows.map Grid.ofRows
private theorem box27087_4_gram8_run0_eq : (box27087_4_gram7_left.bind (run row27087Orientation.signs 4 0x70a3a08370838073)) = box27087_4_gram8_run0 := by decide +kernel

private theorem box27087_4_gram8_run : box27087_4_gram7_left.bind (run row27087Orientation.signs 4 0x70a3a08370838073) = box27087_4_gram8_run0 :=
  box27087_4_gram8_run0_eq

def box27087_4_gram8 : Tree 12 := .close 4 0x70a3a08370838073
private theorem box27087_4_gram8_checked : box27087_4_gram8.checkToFrom row27087Orientation.signs (fun _ => false) box27087_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box27087_4_gram8_run (by decide +kernel)

private def box27087_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_4_gram7_right.bind (run row27087Orientation.signs 32 0x8043a072a04184a0a18080a3708381438043a07284a080a37083a2538043a072a53284a0327080a37083a253a072a532327080a37083a253a0723270a5308430508780a37083a253a072327080a37083a253a072327080a37083a253a072327080a37083a253a072327080a37083a253a072327080a37083a253a072327085a380a37083a5738073a253a0723270))).map Grid.toRows)
private def box27087_4_gram9_run0 : Option (Grid 12) := box27087_4_gram9_run0Rows.map Grid.ofRows
private theorem box27087_4_gram9_run0_eq : (box27087_4_gram7_right.bind (run row27087Orientation.signs 32 0x8043a072a04184a0a18080a3708381438043a07284a080a37083a2538043a072a53284a0327080a37083a253a072a532327080a37083a253a0723270a5308430508780a37083a253a072327080a37083a253a072327080a37083a253a072327080a37083a253a072327080a37083a253a072327080a37083a253a072327085a380a37083a5738073a253a0723270)) = box27087_4_gram9_run0 := by decide +kernel

private def box27087_4_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_4_gram9_run0.bind (run row27087Orientation.signs 32 0x8043a072a04184a0a18080a3708381438043a07284a080a37083a2538043a072a53284a0327080a37083a253a072a532327080a37083a253a0723270a5308430508780a37083a253a072327080a3))).map Grid.toRows)
private def box27087_4_gram9_run32 : Option (Grid 12) := box27087_4_gram9_run32Rows.map Grid.ofRows
private theorem box27087_4_gram9_run32_eq : (box27087_4_gram9_run0.bind (run row27087Orientation.signs 32 0x8043a072a04184a0a18080a3708381438043a07284a080a37083a2538043a072a53284a0327080a37083a253a072a532327080a37083a253a0723270a5308430508780a37083a253a072327080a3)) = box27087_4_gram9_run32 := by decide +kernel

private def box27087_4_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_4_gram9_run32.bind (run row27087Orientation.signs 7 0x8043a072a04184a0a18080a37083))).map Grid.toRows)
private def box27087_4_gram9_run64 : Option (Grid 12) := box27087_4_gram9_run64Rows.map Grid.ofRows
private theorem box27087_4_gram9_run64_eq : (box27087_4_gram9_run32.bind (run row27087Orientation.signs 7 0x8043a072a04184a0a18080a37083)) = box27087_4_gram9_run64 := by decide +kernel

private theorem box27087_4_gram9_run : box27087_4_gram7_right.bind (run row27087Orientation.signs 71 0x8043a072a04184a0a18080a3708381438043a07284a080a37083a2538043a072a53284a0327080a37083a253a072a532327080a37083a253a0723270a5308430508780a37083a253a072327080a37083a253a072327080a37083a253a072327080a37083a253a072327080a37083a253a072327080a37083a253a072327085a380a37083a5738073a253a0723270) = box27087_4_gram9_run64 :=
  run_from_eq row27087Orientation.signs 32 39 0x8043a072a04184a0a18080a3708381438043a07284a080a37083a2538043a072a53284a0327080a37083a253a072a532327080a37083a253a0723270a5308430508780a37083a253a072327080a37083a253a072327080a37083a253a072327080a37083a253a072327080a37083a253a072327080a37083a253a072327085a380a37083a5738073a253a0723270 box27087_4_gram9_run0_eq (run_from_eq row27087Orientation.signs 32 7 0x8043a072a04184a0a18080a3708381438043a07284a080a37083a2538043a072a53284a0327080a37083a253a072a532327080a37083a253a0723270a5308430508780a37083a253a072327080a3 box27087_4_gram9_run32_eq (box27087_4_gram9_run64_eq))

private def box27087_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_4_gram9_run64 0 0 0 7 (137745470592209) false).map Grid.toRows)
private def box27087_4_gram9_left : Option (Grid 12) := box27087_4_gram9_leftRows.map Grid.ofRows
private theorem box27087_4_gram9_left_eq : splitChild? row27087Orientation.signs box27087_4_gram9_run64 0 0 0 7 (137745470592209) false = box27087_4_gram9_left := by decide +kernel

private def box27087_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_4_gram9_run64 0 0 0 7 (137745470592209) true).map Grid.toRows)
private def box27087_4_gram9_right : Option (Grid 12) := box27087_4_gram9_rightRows.map Grid.ofRows
private theorem box27087_4_gram9_right_eq : splitChild? row27087Orientation.signs box27087_4_gram9_run64 0 0 0 7 (137745470592209) true = box27087_4_gram9_right := by decide +kernel

private def box27087_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_4_gram9_left.bind (run row27087Orientation.signs 7 0x10a4a174a07474a07480a1407430))).map Grid.toRows)
private def box27087_4_gram10_run0 : Option (Grid 12) := box27087_4_gram10_run0Rows.map Grid.ofRows
private theorem box27087_4_gram10_run0_eq : (box27087_4_gram9_left.bind (run row27087Orientation.signs 7 0x10a4a174a07474a07480a1407430)) = box27087_4_gram10_run0 := by decide +kernel

private theorem box27087_4_gram10_run : box27087_4_gram9_left.bind (run row27087Orientation.signs 7 0x10a4a174a07474a07480a1407430) = box27087_4_gram10_run0 :=
  box27087_4_gram10_run0_eq

def box27087_4_gram10 : Tree 12 := .close 7 0x10a4a174a07474a07480a1407430
private theorem box27087_4_gram10_checked : box27087_4_gram10.checkToFrom row27087Orientation.signs (fun _ => false) box27087_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box27087_4_gram10_run (by decide +kernel)

private def box27087_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_4_gram9_right.bind (run row27087Orientation.signs 4 0x71a4a14074307130))).map Grid.toRows)
private def box27087_4_gram11_run0 : Option (Grid 12) := box27087_4_gram11_run0Rows.map Grid.ofRows
private theorem box27087_4_gram11_run0_eq : (box27087_4_gram9_right.bind (run row27087Orientation.signs 4 0x71a4a14074307130)) = box27087_4_gram11_run0 := by decide +kernel

private theorem box27087_4_gram11_run : box27087_4_gram9_right.bind (run row27087Orientation.signs 4 0x71a4a14074307130) = box27087_4_gram11_run0 :=
  box27087_4_gram11_run0_eq

def box27087_4_gram11 : Tree 12 := .close 4 0x71a4a14074307130
private theorem box27087_4_gram11_checked : box27087_4_gram11.checkToFrom row27087Orientation.signs (fun _ => false) box27087_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box27087_4_gram11_run (by decide +kernel)

def box27087_4_gram9 : Tree 12 := .split 71 0x8043a072a04184a0a18080a3708381438043a07284a080a37083a2538043a072a53284a0327080a37083a253a072a532327080a37083a253a0723270a5308430508780a37083a253a072327080a37083a253a072327080a37083a253a072327080a37083a253a072327080a37083a253a072327080a37083a253a072327085a380a37083a5738073a253a0723270 0 7 (137745470592209) box27087_4_gram10 box27087_4_gram11
private theorem box27087_4_gram9_checked : box27087_4_gram9.checkToFrom row27087Orientation.signs (fun _ => false) box27087_4_gram7_right = true :=
  Tree.checkToFrom_split_eq box27087_4_gram9_run box27087_4_gram9_left_eq box27087_4_gram9_right_eq box27087_4_gram10_checked box27087_4_gram11_checked

def box27087_4_gram7 : Tree 12 := .split 40 0x80a37083a07280a37083a07280a37083a07280a37083a07280a37083a07280a37083a07280a37083a07280a37083a07280a37083a07280a37083a07280a37083a0727091713080a3a072709197407130 3 7 (64837470614226) box27087_4_gram8 box27087_4_gram9
private theorem box27087_4_gram7_checked : box27087_4_gram7.checkToFrom row27087Orientation.signs (fun _ => false) box27087_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box27087_4_gram7_run box27087_4_gram7_left_eq box27087_4_gram7_right_eq box27087_4_gram8_checked box27087_4_gram9_checked

def box27087_4_gram1 : Tree 12 := .split 0 0x0 0 7 (109407824049231) box27087_4_gram2 box27087_4_gram7
private theorem box27087_4_gram1_checked : box27087_4_gram1.checkToFrom row27087Orientation.signs (fun _ => false) box27087_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27087_4_gram1_run box27087_4_gram1_left_eq box27087_4_gram1_right_eq box27087_4_gram2_checked box27087_4_gram7_checked

private def box27087_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_4_gram0_right.bind (run row27087Orientation.signs 3 0xa253a5737043))).map Grid.toRows)
private def box27087_4_gram12_run0 : Option (Grid 12) := box27087_4_gram12_run0Rows.map Grid.ofRows
private theorem box27087_4_gram12_run0_eq : (box27087_4_gram0_right.bind (run row27087Orientation.signs 3 0xa253a5737043)) = box27087_4_gram12_run0 := by decide +kernel

private theorem box27087_4_gram12_run : box27087_4_gram0_right.bind (run row27087Orientation.signs 3 0xa253a5737043) = box27087_4_gram12_run0 :=
  box27087_4_gram12_run0_eq

private def box27087_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_4_gram12_run0 0 0 0 7 (115984891815664) false).map Grid.toRows)
private def box27087_4_gram12_left : Option (Grid 12) := box27087_4_gram12_leftRows.map Grid.ofRows
private theorem box27087_4_gram12_left_eq : splitChild? row27087Orientation.signs box27087_4_gram12_run0 0 0 0 7 (115984891815664) false = box27087_4_gram12_left := by decide +kernel

private def box27087_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_4_gram12_run0 0 0 0 7 (115984891815664) true).map Grid.toRows)
private def box27087_4_gram12_right : Option (Grid 12) := box27087_4_gram12_rightRows.map Grid.ofRows
private theorem box27087_4_gram12_right_eq : splitChild? row27087Orientation.signs box27087_4_gram12_run0 0 0 0 7 (115984891815664) true = box27087_4_gram12_right := by decide +kernel

private def box27087_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_4_gram12_left.bind (run row27087Orientation.signs 29 0x21303210703232702130321070323270213032107032213032103270213032107032327021303210703221303210213092878273327097407340))).map Grid.toRows)
private def box27087_4_gram13_run0 : Option (Grid 12) := box27087_4_gram13_run0Rows.map Grid.ofRows
private theorem box27087_4_gram13_run0_eq : (box27087_4_gram12_left.bind (run row27087Orientation.signs 29 0x21303210703232702130321070323270213032107032213032103270213032107032327021303210703221303210213092878273327097407340)) = box27087_4_gram13_run0 := by decide +kernel

private theorem box27087_4_gram13_run : box27087_4_gram12_left.bind (run row27087Orientation.signs 29 0x21303210703232702130321070323270213032107032213032103270213032107032327021303210703221303210213092878273327097407340) = box27087_4_gram13_run0 :=
  box27087_4_gram13_run0_eq

private def box27087_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_4_gram13_run0 0 0 0 7 (81699656338335) false).map Grid.toRows)
private def box27087_4_gram13_left : Option (Grid 12) := box27087_4_gram13_leftRows.map Grid.ofRows
private theorem box27087_4_gram13_left_eq : splitChild? row27087Orientation.signs box27087_4_gram13_run0 0 0 0 7 (81699656338335) false = box27087_4_gram13_left := by decide +kernel

private def box27087_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_4_gram13_run0 0 0 0 7 (81699656338335) true).map Grid.toRows)
private def box27087_4_gram13_right : Option (Grid 12) := box27087_4_gram13_rightRows.map Grid.ofRows
private theorem box27087_4_gram13_right_eq : splitChild? row27087Orientation.signs box27087_4_gram13_run0 0 0 0 7 (81699656338335) true = box27087_4_gram13_right := by decide +kernel

private def box27087_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_4_gram13_left.bind (run row27087Orientation.signs 5 0x31203270703232703210))).map Grid.toRows)
private def box27087_4_gram14_run0 : Option (Grid 12) := box27087_4_gram14_run0Rows.map Grid.ofRows
private theorem box27087_4_gram14_run0_eq : (box27087_4_gram13_left.bind (run row27087Orientation.signs 5 0x31203270703232703210)) = box27087_4_gram14_run0 := by decide +kernel

private theorem box27087_4_gram14_run : box27087_4_gram13_left.bind (run row27087Orientation.signs 5 0x31203270703232703210) = box27087_4_gram14_run0 :=
  box27087_4_gram14_run0_eq

def box27087_4_gram14 : Tree 12 := .close 5 0x31203270703232703210
private theorem box27087_4_gram14_checked : box27087_4_gram14.checkToFrom row27087Orientation.signs (fun _ => false) box27087_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box27087_4_gram14_run (by decide +kernel)

private def box27087_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_4_gram13_right.bind (run row27087Orientation.signs 32 0x8143804384a08470321065a38043532184a0a540213063205410321050a3804360525321502184a054a08470a340a140a5302130321050a354a1a04153215021a340a140a130213080a3a0726352327073407430))).map Grid.toRows)
private def box27087_4_gram15_run0 : Option (Grid 12) := box27087_4_gram15_run0Rows.map Grid.ofRows
private theorem box27087_4_gram15_run0_eq : (box27087_4_gram13_right.bind (run row27087Orientation.signs 32 0x8143804384a08470321065a38043532184a0a540213063205410321050a3804360525321502184a054a08470a340a140a5302130321050a354a1a04153215021a340a140a130213080a3a0726352327073407430)) = box27087_4_gram15_run0 := by decide +kernel

private def box27087_4_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_4_gram15_run0.bind (run row27087Orientation.signs 10 0x8143804384a08470321065a38043532184a0a540))).map Grid.toRows)
private def box27087_4_gram15_run32 : Option (Grid 12) := box27087_4_gram15_run32Rows.map Grid.ofRows
private theorem box27087_4_gram15_run32_eq : (box27087_4_gram15_run0.bind (run row27087Orientation.signs 10 0x8143804384a08470321065a38043532184a0a540)) = box27087_4_gram15_run32 := by decide +kernel

private theorem box27087_4_gram15_run : box27087_4_gram13_right.bind (run row27087Orientation.signs 42 0x8143804384a08470321065a38043532184a0a540213063205410321050a3804360525321502184a054a08470a340a140a5302130321050a354a1a04153215021a340a140a130213080a3a0726352327073407430) = box27087_4_gram15_run32 :=
  run_from_eq row27087Orientation.signs 32 10 0x8143804384a08470321065a38043532184a0a540213063205410321050a3804360525321502184a054a08470a340a140a5302130321050a354a1a04153215021a340a140a130213080a3a0726352327073407430 box27087_4_gram15_run0_eq (box27087_4_gram15_run32_eq)

private def box27087_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_4_gram15_run32 0 0 3 7 (137166419893912) false).map Grid.toRows)
private def box27087_4_gram15_left : Option (Grid 12) := box27087_4_gram15_leftRows.map Grid.ofRows
private theorem box27087_4_gram15_left_eq : splitChild? row27087Orientation.signs box27087_4_gram15_run32 0 0 3 7 (137166419893912) false = box27087_4_gram15_left := by decide +kernel

private def box27087_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_4_gram15_run32 0 0 3 7 (137166419893912) true).map Grid.toRows)
private def box27087_4_gram15_right : Option (Grid 12) := box27087_4_gram15_rightRows.map Grid.ofRows
private theorem box27087_4_gram15_right_eq : splitChild? row27087Orientation.signs box27087_4_gram15_run32 0 0 3 7 (137166419893912) true = box27087_4_gram15_right := by decide +kernel

private def box27087_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_4_gram15_left.bind (run row27087Orientation.signs 2 0x86208273))).map Grid.toRows)
private def box27087_4_gram16_run0 : Option (Grid 12) := box27087_4_gram16_run0Rows.map Grid.ofRows
private theorem box27087_4_gram16_run0_eq : (box27087_4_gram15_left.bind (run row27087Orientation.signs 2 0x86208273)) = box27087_4_gram16_run0 := by decide +kernel

private theorem box27087_4_gram16_run : box27087_4_gram15_left.bind (run row27087Orientation.signs 2 0x86208273) = box27087_4_gram16_run0 :=
  box27087_4_gram16_run0_eq

private def box27087_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_4_gram16_run0 0 0 0 7 (98842274076999) false).map Grid.toRows)
private def box27087_4_gram16_left : Option (Grid 12) := box27087_4_gram16_leftRows.map Grid.ofRows
private theorem box27087_4_gram16_left_eq : splitChild? row27087Orientation.signs box27087_4_gram16_run0 0 0 0 7 (98842274076999) false = box27087_4_gram16_left := by decide +kernel

private def box27087_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_4_gram16_run0 0 0 0 7 (98842274076999) true).map Grid.toRows)
private def box27087_4_gram16_right : Option (Grid 12) := box27087_4_gram16_rightRows.map Grid.ofRows
private theorem box27087_4_gram16_right_eq : splitChild? row27087Orientation.signs box27087_4_gram16_run0 0 0 0 7 (98842274076999) true = box27087_4_gram16_right := by decide +kernel

private def box27087_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_4_gram16_left.bind (run row27087Orientation.signs 31 0x96212130321061a8619792a6917461747642a981978192819671647142318621762174a0a140213061a842a7814376a2a072978174a08470a27032707130))).map Grid.toRows)
private def box27087_4_gram17_run0 : Option (Grid 12) := box27087_4_gram17_run0Rows.map Grid.ofRows
private theorem box27087_4_gram17_run0_eq : (box27087_4_gram16_left.bind (run row27087Orientation.signs 31 0x96212130321061a8619792a6917461747642a981978192819671647142318621762174a0a140213061a842a7814376a2a072978174a08470a27032707130)) = box27087_4_gram17_run0 := by decide +kernel

private theorem box27087_4_gram17_run : box27087_4_gram16_left.bind (run row27087Orientation.signs 31 0x96212130321061a8619792a6917461747642a981978192819671647142318621762174a0a140213061a842a7814376a2a072978174a08470a27032707130) = box27087_4_gram17_run0 :=
  box27087_4_gram17_run0_eq

def box27087_4_gram17 : Tree 12 := .close 31 0x96212130321061a8619792a6917461747642a981978192819671647142318621762174a0a140213061a842a7814376a2a072978174a08470a27032707130
private theorem box27087_4_gram17_checked : box27087_4_gram17.checkToFrom row27087Orientation.signs (fun _ => false) box27087_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box27087_4_gram17_run (by decide +kernel)

private def box27087_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_4_gram16_right.bind (run row27087Orientation.signs 32 0x962161a8619792a6917461747642a98197819281967164718621762174a0827042702130862061a842a7a17491748073814376a2a072978174a08470a270327074307130))).map Grid.toRows)
private def box27087_4_gram18_run0 : Option (Grid 12) := box27087_4_gram18_run0Rows.map Grid.ofRows
private theorem box27087_4_gram18_run0_eq : (box27087_4_gram16_right.bind (run row27087Orientation.signs 32 0x962161a8619792a6917461747642a98197819281967164718621762174a0827042702130862061a842a7a17491748073814376a2a072978174a08470a270327074307130)) = box27087_4_gram18_run0 := by decide +kernel

private def box27087_4_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_4_gram18_run0.bind (run row27087Orientation.signs 2 0x962161a8))).map Grid.toRows)
private def box27087_4_gram18_run32 : Option (Grid 12) := box27087_4_gram18_run32Rows.map Grid.ofRows
private theorem box27087_4_gram18_run32_eq : (box27087_4_gram18_run0.bind (run row27087Orientation.signs 2 0x962161a8)) = box27087_4_gram18_run32 := by decide +kernel

private theorem box27087_4_gram18_run : box27087_4_gram16_right.bind (run row27087Orientation.signs 34 0x962161a8619792a6917461747642a98197819281967164718621762174a0827042702130862061a842a7a17491748073814376a2a072978174a08470a270327074307130) = box27087_4_gram18_run32 :=
  run_from_eq row27087Orientation.signs 32 2 0x962161a8619792a6917461747642a98197819281967164718621762174a0827042702130862061a842a7a17491748073814376a2a072978174a08470a270327074307130 box27087_4_gram18_run0_eq (box27087_4_gram18_run32_eq)

def box27087_4_gram18 : Tree 12 := .close 34 0x962161a8619792a6917461747642a98197819281967164718621762174a0827042702130862061a842a7a17491748073814376a2a072978174a08470a270327074307130
private theorem box27087_4_gram18_checked : box27087_4_gram18.checkToFrom row27087Orientation.signs (fun _ => false) box27087_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box27087_4_gram18_run (by decide +kernel)

def box27087_4_gram16 : Tree 12 := .split 2 0x86208273 0 7 (98842274076999) box27087_4_gram17 box27087_4_gram18
private theorem box27087_4_gram16_checked : box27087_4_gram16.checkToFrom row27087Orientation.signs (fun _ => false) box27087_4_gram15_left = true :=
  Tree.checkToFrom_split_eq box27087_4_gram16_run box27087_4_gram16_left_eq box27087_4_gram16_right_eq box27087_4_gram17_checked box27087_4_gram18_checked

private def box27087_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_4_gram15_right.bind (run row27087Orientation.signs 32 0x91747164619264726172916264526152764276919781928196716471827142317621714074307130213042a761a792b63275b265917465a3a5738273527376538143704363529781532184a084703270714074307130))).map Grid.toRows)
private def box27087_4_gram19_run0 : Option (Grid 12) := box27087_4_gram19_run0Rows.map Grid.ofRows
private theorem box27087_4_gram19_run0_eq : (box27087_4_gram15_right.bind (run row27087Orientation.signs 32 0x91747164619264726172916264526152764276919781928196716471827142317621714074307130213042a761a792b63275b265917465a3a5738273527376538143704363529781532184a084703270714074307130)) = box27087_4_gram19_run0 := by decide +kernel

private def box27087_4_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_4_gram19_run0.bind (run row27087Orientation.signs 11 0x91747164619264726172916264526152764276919781))).map Grid.toRows)
private def box27087_4_gram19_run32 : Option (Grid 12) := box27087_4_gram19_run32Rows.map Grid.ofRows
private theorem box27087_4_gram19_run32_eq : (box27087_4_gram19_run0.bind (run row27087Orientation.signs 11 0x91747164619264726172916264526152764276919781)) = box27087_4_gram19_run32 := by decide +kernel

private theorem box27087_4_gram19_run : box27087_4_gram15_right.bind (run row27087Orientation.signs 43 0x91747164619264726172916264526152764276919781928196716471827142317621714074307130213042a761a792b63275b265917465a3a5738273527376538143704363529781532184a084703270714074307130) = box27087_4_gram19_run32 :=
  run_from_eq row27087Orientation.signs 32 11 0x91747164619264726172916264526152764276919781928196716471827142317621714074307130213042a761a792b63275b265917465a3a5738273527376538143704363529781532184a084703270714074307130 box27087_4_gram19_run0_eq (box27087_4_gram19_run32_eq)

def box27087_4_gram19 : Tree 12 := .close 43 0x91747164619264726172916264526152764276919781928196716471827142317621714074307130213042a761a792b63275b265917465a3a5738273527376538143704363529781532184a084703270714074307130
private theorem box27087_4_gram19_checked : box27087_4_gram19.checkToFrom row27087Orientation.signs (fun _ => false) box27087_4_gram15_right = true :=
  Tree.checkToFrom_close_eq box27087_4_gram19_run (by decide +kernel)

def box27087_4_gram15 : Tree 12 := .split 42 0x8143804384a08470321065a38043532184a0a540213063205410321050a3804360525321502184a054a08470a340a140a5302130321050a354a1a04153215021a340a140a130213080a3a0726352327073407430 3 7 (137166419893912) box27087_4_gram16 box27087_4_gram19
private theorem box27087_4_gram15_checked : box27087_4_gram15.checkToFrom row27087Orientation.signs (fun _ => false) box27087_4_gram13_right = true :=
  Tree.checkToFrom_split_eq box27087_4_gram15_run box27087_4_gram15_left_eq box27087_4_gram15_right_eq box27087_4_gram16_checked box27087_4_gram19_checked

def box27087_4_gram13 : Tree 12 := .split 29 0x21303210703232702130321070323270213032107032213032103270213032107032327021303210703221303210213092878273327097407340 0 7 (81699656338335) box27087_4_gram14 box27087_4_gram15
private theorem box27087_4_gram13_checked : box27087_4_gram13.checkToFrom row27087Orientation.signs (fun _ => false) box27087_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box27087_4_gram13_run box27087_4_gram13_left_eq box27087_4_gram13_right_eq box27087_4_gram14_checked box27087_4_gram15_checked

private def box27087_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_4_gram12_right.bind (run row27087Orientation.signs 11 0x7091978184a0713080a3a07260727091978197407130))).map Grid.toRows)
private def box27087_4_gram20_run0 : Option (Grid 12) := box27087_4_gram20_run0Rows.map Grid.ofRows
private theorem box27087_4_gram20_run0_eq : (box27087_4_gram12_right.bind (run row27087Orientation.signs 11 0x7091978184a0713080a3a07260727091978197407130)) = box27087_4_gram20_run0 := by decide +kernel

private theorem box27087_4_gram20_run : box27087_4_gram12_right.bind (run row27087Orientation.signs 11 0x7091978184a0713080a3a07260727091978197407130) = box27087_4_gram20_run0 :=
  box27087_4_gram20_run0_eq

private def box27087_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_4_gram20_run0 0 0 0 7 (155133483675855) false).map Grid.toRows)
private def box27087_4_gram20_left : Option (Grid 12) := box27087_4_gram20_leftRows.map Grid.ofRows
private theorem box27087_4_gram20_left_eq : splitChild? row27087Orientation.signs box27087_4_gram20_run0 0 0 0 7 (155133483675855) false = box27087_4_gram20_left := by decide +kernel

private def box27087_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_4_gram20_run0 0 0 0 7 (155133483675855) true).map Grid.toRows)
private def box27087_4_gram20_right : Option (Grid 12) := box27087_4_gram20_rightRows.map Grid.ofRows
private theorem box27087_4_gram20_right_eq : splitChild? row27087Orientation.signs box27087_4_gram20_run0 0 0 0 7 (155133483675855) true = box27087_4_gram20_right := by decide +kernel

private def box27087_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_4_gram20_left.bind (run row27087Orientation.signs 6 0xa130928780a3a07274307130))).map Grid.toRows)
private def box27087_4_gram21_run0 : Option (Grid 12) := box27087_4_gram21_run0Rows.map Grid.ofRows
private theorem box27087_4_gram21_run0_eq : (box27087_4_gram20_left.bind (run row27087Orientation.signs 6 0xa130928780a3a07274307130)) = box27087_4_gram21_run0 := by decide +kernel

private theorem box27087_4_gram21_run : box27087_4_gram20_left.bind (run row27087Orientation.signs 6 0xa130928780a3a07274307130) = box27087_4_gram21_run0 :=
  box27087_4_gram21_run0_eq

private def box27087_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_4_gram21_run0 0 0 3 7 (145084886399398) false).map Grid.toRows)
private def box27087_4_gram21_left : Option (Grid 12) := box27087_4_gram21_leftRows.map Grid.ofRows
private theorem box27087_4_gram21_left_eq : splitChild? row27087Orientation.signs box27087_4_gram21_run0 0 0 3 7 (145084886399398) false = box27087_4_gram21_left := by decide +kernel

private def box27087_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_4_gram21_run0 0 0 3 7 (145084886399398) true).map Grid.toRows)
private def box27087_4_gram21_right : Option (Grid 12) := box27087_4_gram21_rightRows.map Grid.ofRows
private theorem box27087_4_gram21_right_eq : splitChild? row27087Orientation.signs box27087_4_gram21_run0 0 0 3 7 (145084886399398) true = box27087_4_gram21_right := by decide +kernel

private def box27087_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_4_gram21_left.bind (run row27087Orientation.signs 32 0x8043a04184a082708430a1748043a04184a074a08430a1748043a04184a074a08430a1748043a04184a074a0a174a04174a0a174a0726052a04174a0a174a2538043a04184a074a0a5305087a17450a380733270))).map Grid.toRows)
private def box27087_4_gram22_run0 : Option (Grid 12) := box27087_4_gram22_run0Rows.map Grid.ofRows
private theorem box27087_4_gram22_run0_eq : (box27087_4_gram21_left.bind (run row27087Orientation.signs 32 0x8043a04184a082708430a1748043a04184a074a08430a1748043a04184a074a08430a1748043a04184a074a0a174a04174a0a174a0726052a04174a0a174a2538043a04184a074a0a5305087a17450a380733270)) = box27087_4_gram22_run0 := by decide +kernel

private def box27087_4_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_4_gram22_run0.bind (run row27087Orientation.signs 10 0x8043a04184a082708430a1748043a04184a074a0))).map Grid.toRows)
private def box27087_4_gram22_run32 : Option (Grid 12) := box27087_4_gram22_run32Rows.map Grid.ofRows
private theorem box27087_4_gram22_run32_eq : (box27087_4_gram22_run0.bind (run row27087Orientation.signs 10 0x8043a04184a082708430a1748043a04184a074a0)) = box27087_4_gram22_run32 := by decide +kernel

private theorem box27087_4_gram22_run : box27087_4_gram21_left.bind (run row27087Orientation.signs 42 0x8043a04184a082708430a1748043a04184a074a08430a1748043a04184a074a08430a1748043a04184a074a0a174a04174a0a174a0726052a04174a0a174a2538043a04184a074a0a5305087a17450a380733270) = box27087_4_gram22_run32 :=
  run_from_eq row27087Orientation.signs 32 10 0x8043a04184a082708430a1748043a04184a074a08430a1748043a04184a074a08430a1748043a04184a074a0a174a04174a0a174a0726052a04174a0a174a2538043a04184a074a0a5305087a17450a380733270 box27087_4_gram22_run0_eq (box27087_4_gram22_run32_eq)

private def box27087_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_4_gram22_run32 0 0 0 7 (135559187745759) false).map Grid.toRows)
private def box27087_4_gram22_left : Option (Grid 12) := box27087_4_gram22_leftRows.map Grid.ofRows
private theorem box27087_4_gram22_left_eq : splitChild? row27087Orientation.signs box27087_4_gram22_run32 0 0 0 7 (135559187745759) false = box27087_4_gram22_left := by decide +kernel

private def box27087_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_4_gram22_run32 0 0 0 7 (135559187745759) true).map Grid.toRows)
private def box27087_4_gram22_right : Option (Grid 12) := box27087_4_gram22_rightRows.map Grid.ofRows
private theorem box27087_4_gram22_right_eq : splitChild? row27087Orientation.signs box27087_4_gram22_run32 0 0 0 7 (135559187745759) true = box27087_4_gram22_right := by decide +kernel

private def box27087_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_4_gram22_left.bind (run row27087Orientation.signs 32 0x3210219892a691748143a98197819671762184a074a0218084708270a940a140714061a8a17490748143804376a2a072978184a074a08470a2703270a14071308620))).map Grid.toRows)
private def box27087_4_gram23_run0 : Option (Grid 12) := box27087_4_gram23_run0Rows.map Grid.ofRows
private theorem box27087_4_gram23_run0_eq : (box27087_4_gram22_left.bind (run row27087Orientation.signs 32 0x3210219892a691748143a98197819671762184a074a0218084708270a940a140714061a8a17490748143804376a2a072978184a074a08470a2703270a14071308620)) = box27087_4_gram23_run0 := by decide +kernel

private def box27087_4_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_4_gram23_run0.bind (run row27087Orientation.signs 1 0x3210))).map Grid.toRows)
private def box27087_4_gram23_run32 : Option (Grid 12) := box27087_4_gram23_run32Rows.map Grid.ofRows
private theorem box27087_4_gram23_run32_eq : (box27087_4_gram23_run0.bind (run row27087Orientation.signs 1 0x3210)) = box27087_4_gram23_run32 := by decide +kernel

private theorem box27087_4_gram23_run : box27087_4_gram22_left.bind (run row27087Orientation.signs 33 0x3210219892a691748143a98197819671762184a074a0218084708270a940a140714061a8a17490748143804376a2a072978184a074a08470a2703270a14071308620) = box27087_4_gram23_run32 :=
  run_from_eq row27087Orientation.signs 32 1 0x3210219892a691748143a98197819671762184a074a0218084708270a940a140714061a8a17490748143804376a2a072978184a074a08470a2703270a14071308620 box27087_4_gram23_run0_eq (box27087_4_gram23_run32_eq)

def box27087_4_gram23 : Tree 12 := .close 33 0x3210219892a691748143a98197819671762184a074a0218084708270a940a140714061a8a17490748143804376a2a072978184a074a08470a2703270a14071308620
private theorem box27087_4_gram23_checked : box27087_4_gram23.checkToFrom row27087Orientation.signs (fun _ => false) box27087_4_gram22_left = true :=
  Tree.checkToFrom_close_eq box27087_4_gram23_run (by decide +kernel)

private def box27087_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_4_gram22_right.bind (run row27087Orientation.signs 4 0x108771a4a1407430))).map Grid.toRows)
private def box27087_4_gram24_run0 : Option (Grid 12) := box27087_4_gram24_run0Rows.map Grid.ofRows
private theorem box27087_4_gram24_run0_eq : (box27087_4_gram22_right.bind (run row27087Orientation.signs 4 0x108771a4a1407430)) = box27087_4_gram24_run0 := by decide +kernel

private theorem box27087_4_gram24_run : box27087_4_gram22_right.bind (run row27087Orientation.signs 4 0x108771a4a1407430) = box27087_4_gram24_run0 :=
  box27087_4_gram24_run0_eq

def box27087_4_gram24 : Tree 12 := .close 4 0x108771a4a1407430
private theorem box27087_4_gram24_checked : box27087_4_gram24.checkToFrom row27087Orientation.signs (fun _ => false) box27087_4_gram22_right = true :=
  Tree.checkToFrom_close_eq box27087_4_gram24_run (by decide +kernel)

def box27087_4_gram22 : Tree 12 := .split 42 0x8043a04184a082708430a1748043a04184a074a08430a1748043a04184a074a08430a1748043a04184a074a0a174a04174a0a174a0726052a04174a0a174a2538043a04184a074a0a5305087a17450a380733270 0 7 (135559187745759) box27087_4_gram23 box27087_4_gram24
private theorem box27087_4_gram22_checked : box27087_4_gram22.checkToFrom row27087Orientation.signs (fun _ => false) box27087_4_gram21_left = true :=
  Tree.checkToFrom_split_eq box27087_4_gram22_run box27087_4_gram22_left_eq box27087_4_gram22_right_eq box27087_4_gram23_checked box27087_4_gram24_checked

private def box27087_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_4_gram21_right.bind (run row27087Orientation.signs 26 0x91626152928196718271527176212130321061a792b632756175b265917465a3a57363529781218082703270a140743071306320))).map Grid.toRows)
private def box27087_4_gram25_run0 : Option (Grid 12) := box27087_4_gram25_run0Rows.map Grid.ofRows
private theorem box27087_4_gram25_run0_eq : (box27087_4_gram21_right.bind (run row27087Orientation.signs 26 0x91626152928196718271527176212130321061a792b632756175b265917465a3a57363529781218082703270a140743071306320)) = box27087_4_gram25_run0 := by decide +kernel

private theorem box27087_4_gram25_run : box27087_4_gram21_right.bind (run row27087Orientation.signs 26 0x91626152928196718271527176212130321061a792b632756175b265917465a3a57363529781218082703270a140743071306320) = box27087_4_gram25_run0 :=
  box27087_4_gram25_run0_eq

def box27087_4_gram25 : Tree 12 := .close 26 0x91626152928196718271527176212130321061a792b632756175b265917465a3a57363529781218082703270a140743071306320
private theorem box27087_4_gram25_checked : box27087_4_gram25.checkToFrom row27087Orientation.signs (fun _ => false) box27087_4_gram21_right = true :=
  Tree.checkToFrom_close_eq box27087_4_gram25_run (by decide +kernel)

def box27087_4_gram21 : Tree 12 := .split 6 0xa130928780a3a07274307130 3 7 (145084886399398) box27087_4_gram22 box27087_4_gram25
private theorem box27087_4_gram21_checked : box27087_4_gram21.checkToFrom row27087Orientation.signs (fun _ => false) box27087_4_gram20_left = true :=
  Tree.checkToFrom_split_eq box27087_4_gram21_run box27087_4_gram21_left_eq box27087_4_gram21_right_eq box27087_4_gram22_checked box27087_4_gram25_checked

private def box27087_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_4_gram20_right.bind (run row27087Orientation.signs 25 0x542121808270824084308130542042a7508780a342838273a072709197818571847182718071734174313270713074107310))).map Grid.toRows)
private def box27087_4_gram26_run0 : Option (Grid 12) := box27087_4_gram26_run0Rows.map Grid.ofRows
private theorem box27087_4_gram26_run0_eq : (box27087_4_gram20_right.bind (run row27087Orientation.signs 25 0x542121808270824084308130542042a7508780a342838273a072709197818571847182718071734174313270713074107310)) = box27087_4_gram26_run0 := by decide +kernel

private theorem box27087_4_gram26_run : box27087_4_gram20_right.bind (run row27087Orientation.signs 25 0x542121808270824084308130542042a7508780a342838273a072709197818571847182718071734174313270713074107310) = box27087_4_gram26_run0 :=
  box27087_4_gram26_run0_eq

def box27087_4_gram26 : Tree 12 := .close 25 0x542121808270824084308130542042a7508780a342838273a072709197818571847182718071734174313270713074107310
private theorem box27087_4_gram26_checked : box27087_4_gram26.checkToFrom row27087Orientation.signs (fun _ => false) box27087_4_gram20_right = true :=
  Tree.checkToFrom_close_eq box27087_4_gram26_run (by decide +kernel)

def box27087_4_gram20 : Tree 12 := .split 11 0x7091978184a0713080a3a07260727091978197407130 0 7 (155133483675855) box27087_4_gram21 box27087_4_gram26
private theorem box27087_4_gram20_checked : box27087_4_gram20.checkToFrom row27087Orientation.signs (fun _ => false) box27087_4_gram12_right = true :=
  Tree.checkToFrom_split_eq box27087_4_gram20_run box27087_4_gram20_left_eq box27087_4_gram20_right_eq box27087_4_gram21_checked box27087_4_gram26_checked

def box27087_4_gram12 : Tree 12 := .split 3 0xa253a5737043 0 7 (115984891815664) box27087_4_gram13 box27087_4_gram20
private theorem box27087_4_gram12_checked : box27087_4_gram12.checkToFrom row27087Orientation.signs (fun _ => false) box27087_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27087_4_gram12_run box27087_4_gram12_left_eq box27087_4_gram12_right_eq box27087_4_gram13_checked box27087_4_gram20_checked

def box27087_4_gram0 : Tree 12 := .split 9 0xa2533210215050212150a573a04361529041 3 7 (111770001300543) box27087_4_gram1 box27087_4_gram12
private theorem box27087_4_gram0_checked : box27087_4_gram0.checkToFrom row27087Orientation.signs (fun _ => false) box27087_4_start = true :=
  Tree.checkToFrom_split_eq box27087_4_gram0_run box27087_4_gram0_left_eq box27087_4_gram0_right_eq box27087_4_gram1_checked box27087_4_gram12_checked

def box27087_4 : CoherenceTree 12 := .box box27087_4_gram0

theorem box27087_4_checked : box27087_4.withAngles row27087Pattern row27087Orientation.signs row27087Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27087Pattern) (s := row27087Orientation.signs) (cuts := row27087Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box27087_4_gram0)
    box27087_4_start_eq box27087_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
