module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30233Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30233Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30233 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30233_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30233Pattern row30233Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box30233_6_start : Option (Grid 12) := box30233_6_startRows.map Grid.ofRows
private theorem box30233_6_start_eq : (some (angleStart row30233Pattern row30233Cuts (206004498580110, 206373934487043))) = box30233_6_start := by decide +kernel

private def box30233_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_6_start.bind (run row30233Orientation.signs 3 0xa38697436072))).map Grid.toRows)
private def box30233_6_gram0_run0 : Option (Grid 12) := box30233_6_gram0_run0Rows.map Grid.ofRows
private theorem box30233_6_gram0_run0_eq : (box30233_6_start.bind (run row30233Orientation.signs 3 0xa38697436072)) = box30233_6_gram0_run0 := by decide +kernel

private theorem box30233_6_gram0_run : box30233_6_start.bind (run row30233Orientation.signs 3 0xa38697436072) = box30233_6_gram0_run0 :=
  box30233_6_gram0_run0_eq

private def box30233_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_6_gram0_run0 0 0 0 6 (128094201590957) false).map Grid.toRows)
private def box30233_6_gram0_left : Option (Grid 12) := box30233_6_gram0_leftRows.map Grid.ofRows
private theorem box30233_6_gram0_left_eq : splitChild? row30233Orientation.signs box30233_6_gram0_run0 0 0 0 6 (128094201590957) false = box30233_6_gram0_left := by decide +kernel

private def box30233_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_6_gram0_run0 0 0 0 6 (128094201590957) true).map Grid.toRows)
private def box30233_6_gram0_right : Option (Grid 12) := box30233_6_gram0_rightRows.map Grid.ofRows
private theorem box30233_6_gram0_right_eq : splitChild? row30233Orientation.signs box30233_6_gram0_run0 0 0 0 6 (128094201590957) true = box30233_6_gram0_right := by decide +kernel

private def box30233_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_6_gram0_left.bind (run row30233Orientation.signs 11 0xb08380a6a086a08380a6a072a062a0638063a3623260))).map Grid.toRows)
private def box30233_6_gram1_run0 : Option (Grid 12) := box30233_6_gram1_run0Rows.map Grid.ofRows
private theorem box30233_6_gram1_run0_eq : (box30233_6_gram0_left.bind (run row30233Orientation.signs 11 0xb08380a6a086a08380a6a072a062a0638063a3623260)) = box30233_6_gram1_run0 := by decide +kernel

private theorem box30233_6_gram1_run : box30233_6_gram0_left.bind (run row30233Orientation.signs 11 0xb08380a6a086a08380a6a072a062a0638063a3623260) = box30233_6_gram1_run0 :=
  box30233_6_gram1_run0_eq

private def box30233_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_6_gram1_run0 0 0 1 3 (79199230761408) false).map Grid.toRows)
private def box30233_6_gram1_left : Option (Grid 12) := box30233_6_gram1_leftRows.map Grid.ofRows
private theorem box30233_6_gram1_left_eq : splitChild? row30233Orientation.signs box30233_6_gram1_run0 0 0 1 3 (79199230761408) false = box30233_6_gram1_left := by decide +kernel

private def box30233_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_6_gram1_run0 0 0 1 3 (79199230761408) true).map Grid.toRows)
private def box30233_6_gram1_right : Option (Grid 12) := box30233_6_gram1_rightRows.map Grid.ofRows
private theorem box30233_6_gram1_right_eq : splitChild? row30233Orientation.signs box30233_6_gram1_run0 0 0 1 3 (79199230761408) true = box30233_6_gram1_right := by decide +kernel

private def box30233_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_6_gram1_left.bind (run row30233Orientation.signs 5 0x81b091439043b0414031))).map Grid.toRows)
private def box30233_6_gram2_run0 : Option (Grid 12) := box30233_6_gram2_run0Rows.map Grid.ofRows
private theorem box30233_6_gram2_run0_eq : (box30233_6_gram1_left.bind (run row30233Orientation.signs 5 0x81b091439043b0414031)) = box30233_6_gram2_run0 := by decide +kernel

private theorem box30233_6_gram2_run : box30233_6_gram1_left.bind (run row30233Orientation.signs 5 0x81b091439043b0414031) = box30233_6_gram2_run0 :=
  box30233_6_gram2_run0_eq

private def box30233_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_6_gram2_run0 0 0 0 6 (88954335142914) false).map Grid.toRows)
private def box30233_6_gram2_left : Option (Grid 12) := box30233_6_gram2_leftRows.map Grid.ofRows
private theorem box30233_6_gram2_left_eq : splitChild? row30233Orientation.signs box30233_6_gram2_run0 0 0 0 6 (88954335142914) false = box30233_6_gram2_left := by decide +kernel

private def box30233_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_6_gram2_run0 0 0 0 6 (88954335142914) true).map Grid.toRows)
private def box30233_6_gram2_right : Option (Grid 12) := box30233_6_gram2_rightRows.map Grid.ofRows
private theorem box30233_6_gram2_right_eq : splitChild? row30233Orientation.signs box30233_6_gram2_run0 0 0 0 6 (88954335142914) true = box30233_6_gram2_right := by decide +kernel

private def box30233_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_6_gram2_left.bind (run row30233Orientation.signs 32 0xb6a2ba62a6b1b6a1b691b251ba2121a0a670a270a160913061302130a1209310b21061b931b8b6a8b398a086b183b0837083867387a2a072ba819831a670a270876082308130213080a6a086907690637063a0726072706272603260))).map Grid.toRows)
private def box30233_6_gram3_run0 : Option (Grid 12) := box30233_6_gram3_run0Rows.map Grid.ofRows
private theorem box30233_6_gram3_run0_eq : (box30233_6_gram2_left.bind (run row30233Orientation.signs 32 0xb6a2ba62a6b1b6a1b691b251ba2121a0a670a270a160913061302130a1209310b21061b931b8b6a8b398a086b183b0837083867387a2a072ba819831a670a270876082308130213080a6a086907690637063a0726072706272603260)) = box30233_6_gram3_run0 := by decide +kernel

private def box30233_6_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_6_gram3_run0.bind (run row30233Orientation.signs 14 0xb6a2ba62a6b1b6a1b691b251ba2121a0a670a270a160913061302130))).map Grid.toRows)
private def box30233_6_gram3_run32 : Option (Grid 12) := box30233_6_gram3_run32Rows.map Grid.ofRows
private theorem box30233_6_gram3_run32_eq : (box30233_6_gram3_run0.bind (run row30233Orientation.signs 14 0xb6a2ba62a6b1b6a1b691b251ba2121a0a670a270a160913061302130)) = box30233_6_gram3_run32 := by decide +kernel

private theorem box30233_6_gram3_run : box30233_6_gram2_left.bind (run row30233Orientation.signs 46 0xb6a2ba62a6b1b6a1b691b251ba2121a0a670a270a160913061302130a1209310b21061b931b8b6a8b398a086b183b0837083867387a2a072ba819831a670a270876082308130213080a6a086907690637063a0726072706272603260) = box30233_6_gram3_run32 :=
  run_from_eq row30233Orientation.signs 32 14 0xb6a2ba62a6b1b6a1b691b251ba2121a0a670a270a160913061302130a1209310b21061b931b8b6a8b398a086b183b0837083867387a2a072ba819831a670a270876082308130213080a6a086907690637063a0726072706272603260 box30233_6_gram3_run0_eq (box30233_6_gram3_run32_eq)

def box30233_6_gram3 : Tree 12 := .close 46 0xb6a2ba62a6b1b6a1b691b251ba2121a0a670a270a160913061302130a1209310b21061b931b8b6a8b398a086b183b0837083867387a2a072ba819831a670a270876082308130213080a6a086907690637063a0726072706272603260
private theorem box30233_6_gram3_checked : box30233_6_gram3.checkToFrom row30233Orientation.signs (fun _ => false) box30233_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box30233_6_gram3_run (by decide +kernel)

private def box30233_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_6_gram2_right.bind (run row30233Orientation.signs 14 0xb1838130b310b083b310b083807287a2823082a680a6823070633260))).map Grid.toRows)
private def box30233_6_gram4_run0 : Option (Grid 12) := box30233_6_gram4_run0Rows.map Grid.ofRows
private theorem box30233_6_gram4_run0_eq : (box30233_6_gram2_right.bind (run row30233Orientation.signs 14 0xb1838130b310b083b310b083807287a2823082a680a6823070633260)) = box30233_6_gram4_run0 := by decide +kernel

private theorem box30233_6_gram4_run : box30233_6_gram2_right.bind (run row30233Orientation.signs 14 0xb1838130b310b083b310b083807287a2823082a680a6823070633260) = box30233_6_gram4_run0 :=
  box30233_6_gram4_run0_eq

def box30233_6_gram4 : Tree 12 := .close 14 0xb1838130b310b083b310b083807287a2823082a680a6823070633260
private theorem box30233_6_gram4_checked : box30233_6_gram4.checkToFrom row30233Orientation.signs (fun _ => false) box30233_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box30233_6_gram4_run (by decide +kernel)

def box30233_6_gram2 : Tree 12 := .split 5 0x81b091439043b0414031 0 6 (88954335142914) box30233_6_gram3 box30233_6_gram4
private theorem box30233_6_gram2_checked : box30233_6_gram2.checkToFrom row30233Orientation.signs (fun _ => false) box30233_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box30233_6_gram2_run box30233_6_gram2_left_eq box30233_6_gram2_right_eq box30233_6_gram3_checked box30233_6_gram4_checked

private def box30233_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_6_gram1_right.bind (run row30233Orientation.signs 2 0xb1808130))).map Grid.toRows)
private def box30233_6_gram5_run0 : Option (Grid 12) := box30233_6_gram5_run0Rows.map Grid.ofRows
private theorem box30233_6_gram5_run0_eq : (box30233_6_gram1_right.bind (run row30233Orientation.signs 2 0xb1808130)) = box30233_6_gram5_run0 := by decide +kernel

private theorem box30233_6_gram5_run : box30233_6_gram1_right.bind (run row30233Orientation.signs 2 0xb1808130) = box30233_6_gram5_run0 :=
  box30233_6_gram5_run0_eq

def box30233_6_gram5 : Tree 12 := .close 2 0xb1808130
private theorem box30233_6_gram5_checked : box30233_6_gram5.checkToFrom row30233Orientation.signs (fun _ => false) box30233_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box30233_6_gram5_run (by decide +kernel)

def box30233_6_gram1 : Tree 12 := .split 11 0xb08380a6a086a08380a6a072a062a0638063a3623260 1 3 (79199230761408) box30233_6_gram2 box30233_6_gram5
private theorem box30233_6_gram1_checked : box30233_6_gram1.checkToFrom row30233Orientation.signs (fun _ => false) box30233_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box30233_6_gram1_run box30233_6_gram1_left_eq box30233_6_gram1_right_eq box30233_6_gram2_checked box30233_6_gram5_checked

private def box30233_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_6_gram0_right.bind (run row30233Orientation.signs 1 0x3270))).map Grid.toRows)
private def box30233_6_gram6_run0 : Option (Grid 12) := box30233_6_gram6_run0Rows.map Grid.ofRows
private theorem box30233_6_gram6_run0_eq : (box30233_6_gram0_right.bind (run row30233Orientation.signs 1 0x3270)) = box30233_6_gram6_run0 := by decide +kernel

private theorem box30233_6_gram6_run : box30233_6_gram0_right.bind (run row30233Orientation.signs 1 0x3270) = box30233_6_gram6_run0 :=
  box30233_6_gram6_run0_eq

private def box30233_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_6_gram6_run0 0 0 1 3 (79199230761408) false).map Grid.toRows)
private def box30233_6_gram6_left : Option (Grid 12) := box30233_6_gram6_leftRows.map Grid.ofRows
private theorem box30233_6_gram6_left_eq : splitChild? row30233Orientation.signs box30233_6_gram6_run0 0 0 1 3 (79199230761408) false = box30233_6_gram6_left := by decide +kernel

private def box30233_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_6_gram6_run0 0 0 1 3 (79199230761408) true).map Grid.toRows)
private def box30233_6_gram6_right : Option (Grid 12) := box30233_6_gram6_rightRows.map Grid.ofRows
private theorem box30233_6_gram6_right_eq : splitChild? row30233Orientation.signs box30233_6_gram6_run0 0 0 1 3 (79199230761408) true = box30233_6_gram6_right := by decide +kernel

private def box30233_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_6_gram6_left.bind (run row30233Orientation.signs 3 0x9143b0414031))).map Grid.toRows)
private def box30233_6_gram7_run0 : Option (Grid 12) := box30233_6_gram7_run0Rows.map Grid.ofRows
private theorem box30233_6_gram7_run0_eq : (box30233_6_gram6_left.bind (run row30233Orientation.signs 3 0x9143b0414031)) = box30233_6_gram7_run0 := by decide +kernel

private theorem box30233_6_gram7_run : box30233_6_gram6_left.bind (run row30233Orientation.signs 3 0x9143b0414031) = box30233_6_gram7_run0 :=
  box30233_6_gram7_run0_eq

private def box30233_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_6_gram7_run0 0 0 0 6 (167234068039000) false).map Grid.toRows)
private def box30233_6_gram7_left : Option (Grid 12) := box30233_6_gram7_leftRows.map Grid.ofRows
private theorem box30233_6_gram7_left_eq : splitChild? row30233Orientation.signs box30233_6_gram7_run0 0 0 0 6 (167234068039000) false = box30233_6_gram7_left := by decide +kernel

private def box30233_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_6_gram7_run0 0 0 0 6 (167234068039000) true).map Grid.toRows)
private def box30233_6_gram7_right : Option (Grid 12) := box30233_6_gram7_rightRows.map Grid.ofRows
private theorem box30233_6_gram7_right_eq : splitChild? row30233Orientation.signs box30233_6_gram7_run0 0 0 0 6 (167234068039000) true = box30233_6_gram7_right := by decide +kernel

private def box30233_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_6_gram7_left.bind (run row30233Orientation.signs 32 0xb0838062b391b08181b086a08230813031b8b3a860a782a632a680a6a376b183b083a063706386a2ba81a6708230813032a760a780a6a076706360a2a062a076a0637063a3623260))).map Grid.toRows)
private def box30233_6_gram8_run0 : Option (Grid 12) := box30233_6_gram8_run0Rows.map Grid.ofRows
private theorem box30233_6_gram8_run0_eq : (box30233_6_gram7_left.bind (run row30233Orientation.signs 32 0xb0838062b391b08181b086a08230813031b8b3a860a782a632a680a6a376b183b083a063706386a2ba81a6708230813032a760a780a6a076706360a2a062a076a0637063a3623260)) = box30233_6_gram8_run0 := by decide +kernel

private def box30233_6_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_6_gram8_run0.bind (run row30233Orientation.signs 4 0xb0838062b391b081))).map Grid.toRows)
private def box30233_6_gram8_run32 : Option (Grid 12) := box30233_6_gram8_run32Rows.map Grid.ofRows
private theorem box30233_6_gram8_run32_eq : (box30233_6_gram8_run0.bind (run row30233Orientation.signs 4 0xb0838062b391b081)) = box30233_6_gram8_run32 := by decide +kernel

private theorem box30233_6_gram8_run : box30233_6_gram7_left.bind (run row30233Orientation.signs 36 0xb0838062b391b08181b086a08230813031b8b3a860a782a632a680a6a376b183b083a063706386a2ba81a6708230813032a760a780a6a076706360a2a062a076a0637063a3623260) = box30233_6_gram8_run32 :=
  run_from_eq row30233Orientation.signs 32 4 0xb0838062b391b08181b086a08230813031b8b3a860a782a632a680a6a376b183b083a063706386a2ba81a6708230813032a760a780a6a076706360a2a062a076a0637063a3623260 box30233_6_gram8_run0_eq (box30233_6_gram8_run32_eq)

def box30233_6_gram8 : Tree 12 := .close 36 0xb0838062b391b08181b086a08230813031b8b3a860a782a632a680a6a376b183b083a063706386a2ba81a6708230813032a760a780a6a076706360a2a062a076a0637063a3623260
private theorem box30233_6_gram8_checked : box30233_6_gram8.checkToFrom row30233Orientation.signs (fun _ => false) box30233_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box30233_6_gram8_run (by decide +kernel)

private def box30233_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_6_gram7_right.bind (run row30233Orientation.signs 4 0x3270a07670633260))).map Grid.toRows)
private def box30233_6_gram9_run0 : Option (Grid 12) := box30233_6_gram9_run0Rows.map Grid.ofRows
private theorem box30233_6_gram9_run0_eq : (box30233_6_gram7_right.bind (run row30233Orientation.signs 4 0x3270a07670633260)) = box30233_6_gram9_run0 := by decide +kernel

private theorem box30233_6_gram9_run : box30233_6_gram7_right.bind (run row30233Orientation.signs 4 0x3270a07670633260) = box30233_6_gram9_run0 :=
  box30233_6_gram9_run0_eq

private def box30233_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_6_gram9_run0 0 0 1 3 (49631669423693) false).map Grid.toRows)
private def box30233_6_gram9_left : Option (Grid 12) := box30233_6_gram9_leftRows.map Grid.ofRows
private theorem box30233_6_gram9_left_eq : splitChild? row30233Orientation.signs box30233_6_gram9_run0 0 0 1 3 (49631669423693) false = box30233_6_gram9_left := by decide +kernel

private def box30233_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_6_gram9_run0 0 0 1 3 (49631669423693) true).map Grid.toRows)
private def box30233_6_gram9_right : Option (Grid 12) := box30233_6_gram9_rightRows.map Grid.ofRows
private theorem box30233_6_gram9_right_eq : splitChild? row30233Orientation.signs box30233_6_gram9_run0 0 0 1 3 (49631669423693) true = box30233_6_gram9_right := by decide +kernel

private def box30233_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_6_gram9_left.bind (run row30233Orientation.signs 7 0xb691b391b63161209143b3912130))).map Grid.toRows)
private def box30233_6_gram10_run0 : Option (Grid 12) := box30233_6_gram10_run0Rows.map Grid.ofRows
private theorem box30233_6_gram10_run0_eq : (box30233_6_gram9_left.bind (run row30233Orientation.signs 7 0xb691b391b63161209143b3912130)) = box30233_6_gram10_run0 := by decide +kernel

private theorem box30233_6_gram10_run : box30233_6_gram9_left.bind (run row30233Orientation.signs 7 0xb691b391b63161209143b3912130) = box30233_6_gram10_run0 :=
  box30233_6_gram10_run0_eq

private def box30233_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_6_gram10_run0 0 0 0 6 (186804001263021) false).map Grid.toRows)
private def box30233_6_gram10_left : Option (Grid 12) := box30233_6_gram10_leftRows.map Grid.ofRows
private theorem box30233_6_gram10_left_eq : splitChild? row30233Orientation.signs box30233_6_gram10_run0 0 0 0 6 (186804001263021) false = box30233_6_gram10_left := by decide +kernel

private def box30233_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_6_gram10_run0 0 0 0 6 (186804001263021) true).map Grid.toRows)
private def box30233_6_gram10_right : Option (Grid 12) := box30233_6_gram10_rightRows.map Grid.ofRows
private theorem box30233_6_gram10_right_eq : splitChild? row30233Orientation.signs box30233_6_gram10_run0 0 0 0 6 (186804001263021) true = box30233_6_gram10_right := by decide +kernel

private def box30233_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_6_gram10_left.bind (run row30233Orientation.signs 6 0x20a6a673a073a372a3623260))).map Grid.toRows)
private def box30233_6_gram11_run0 : Option (Grid 12) := box30233_6_gram11_run0Rows.map Grid.ofRows
private theorem box30233_6_gram11_run0_eq : (box30233_6_gram10_left.bind (run row30233Orientation.signs 6 0x20a6a673a073a372a3623260)) = box30233_6_gram11_run0 := by decide +kernel

private theorem box30233_6_gram11_run : box30233_6_gram10_left.bind (run row30233Orientation.signs 6 0x20a6a673a073a372a3623260) = box30233_6_gram11_run0 :=
  box30233_6_gram11_run0_eq

def box30233_6_gram11 : Tree 12 := .close 6 0x20a6a673a073a372a3623260
private theorem box30233_6_gram11_checked : box30233_6_gram11.checkToFrom row30233Orientation.signs (fun _ => false) box30233_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box30233_6_gram11_run (by decide +kernel)

private def box30233_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_6_gram10_right.bind (run row30233Orientation.signs 9 0xa372a362a3613270a3b87063ba6161306120))).map Grid.toRows)
private def box30233_6_gram12_run0 : Option (Grid 12) := box30233_6_gram12_run0Rows.map Grid.ofRows
private theorem box30233_6_gram12_run0_eq : (box30233_6_gram10_right.bind (run row30233Orientation.signs 9 0xa372a362a3613270a3b87063ba6161306120)) = box30233_6_gram12_run0 := by decide +kernel

private theorem box30233_6_gram12_run : box30233_6_gram10_right.bind (run row30233Orientation.signs 9 0xa372a362a3613270a3b87063ba6161306120) = box30233_6_gram12_run0 :=
  box30233_6_gram12_run0_eq

def box30233_6_gram12 : Tree 12 := .close 9 0xa372a362a3613270a3b87063ba6161306120
private theorem box30233_6_gram12_checked : box30233_6_gram12.checkToFrom row30233Orientation.signs (fun _ => false) box30233_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box30233_6_gram12_run (by decide +kernel)

def box30233_6_gram10 : Tree 12 := .split 7 0xb691b391b63161209143b3912130 0 6 (186804001263021) box30233_6_gram11 box30233_6_gram12
private theorem box30233_6_gram10_checked : box30233_6_gram10.checkToFrom row30233Orientation.signs (fun _ => false) box30233_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box30233_6_gram10_run box30233_6_gram10_left_eq box30233_6_gram10_right_eq box30233_6_gram11_checked box30233_6_gram12_checked

private def box30233_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_6_gram9_right.bind (run row30233Orientation.signs 32 0x21a5a274217442a34293a473a16343a2a372a3b8ba62b36161b9b6a8b296ba62b6a8b2969243ba62b6a8b296429371639243ba614270423161b9b6a821964293ba6161b9b6a8ba6161b9b6a8ba6161b9b6a84296b691ba61643042309143b691b6319231403161302130))).map Grid.toRows)
private def box30233_6_gram13_run0 : Option (Grid 12) := box30233_6_gram13_run0Rows.map Grid.ofRows
private theorem box30233_6_gram13_run0_eq : (box30233_6_gram9_right.bind (run row30233Orientation.signs 32 0x21a5a274217442a34293a473a16343a2a372a3b8ba62b36161b9b6a8b296ba62b6a8b2969243ba62b6a8b296429371639243ba614270423161b9b6a821964293ba6161b9b6a8ba6161b9b6a8ba6161b9b6a84296b691ba61643042309143b691b6319231403161302130)) = box30233_6_gram13_run0 := by decide +kernel

private def box30233_6_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_6_gram13_run0.bind (run row30233Orientation.signs 21 0x21a5a274217442a34293a473a16343a2a372a3b8ba62b36161b9b6a8b296ba62b6a8b2969243ba62b6a8))).map Grid.toRows)
private def box30233_6_gram13_run32 : Option (Grid 12) := box30233_6_gram13_run32Rows.map Grid.ofRows
private theorem box30233_6_gram13_run32_eq : (box30233_6_gram13_run0.bind (run row30233Orientation.signs 21 0x21a5a274217442a34293a473a16343a2a372a3b8ba62b36161b9b6a8b296ba62b6a8b2969243ba62b6a8)) = box30233_6_gram13_run32 := by decide +kernel

private theorem box30233_6_gram13_run : box30233_6_gram9_right.bind (run row30233Orientation.signs 53 0x21a5a274217442a34293a473a16343a2a372a3b8ba62b36161b9b6a8b296ba62b6a8b2969243ba62b6a8b296429371639243ba614270423161b9b6a821964293ba6161b9b6a8ba6161b9b6a8ba6161b9b6a84296b691ba61643042309143b691b6319231403161302130) = box30233_6_gram13_run32 :=
  run_from_eq row30233Orientation.signs 32 21 0x21a5a274217442a34293a473a16343a2a372a3b8ba62b36161b9b6a8b296ba62b6a8b2969243ba62b6a8b296429371639243ba614270423161b9b6a821964293ba6161b9b6a8ba6161b9b6a8ba6161b9b6a84296b691ba61643042309143b691b6319231403161302130 box30233_6_gram13_run0_eq (box30233_6_gram13_run32_eq)

def box30233_6_gram13 : Tree 12 := .close 53 0x21a5a274217442a34293a473a16343a2a372a3b8ba62b36161b9b6a8b296ba62b6a8b2969243ba62b6a8b296429371639243ba614270423161b9b6a821964293ba6161b9b6a8ba6161b9b6a8ba6161b9b6a84296b691ba61643042309143b691b6319231403161302130
private theorem box30233_6_gram13_checked : box30233_6_gram13.checkToFrom row30233Orientation.signs (fun _ => false) box30233_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box30233_6_gram13_run (by decide +kernel)

def box30233_6_gram9 : Tree 12 := .split 4 0x3270a07670633260 1 3 (49631669423693) box30233_6_gram10 box30233_6_gram13
private theorem box30233_6_gram9_checked : box30233_6_gram9.checkToFrom row30233Orientation.signs (fun _ => false) box30233_6_gram7_right = true :=
  Tree.checkToFrom_split_eq box30233_6_gram9_run box30233_6_gram9_left_eq box30233_6_gram9_right_eq box30233_6_gram10_checked box30233_6_gram13_checked

def box30233_6_gram7 : Tree 12 := .split 3 0x9143b0414031 0 6 (167234068039000) box30233_6_gram8 box30233_6_gram9
private theorem box30233_6_gram7_checked : box30233_6_gram7.checkToFrom row30233Orientation.signs (fun _ => false) box30233_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box30233_6_gram7_run box30233_6_gram7_left_eq box30233_6_gram7_right_eq box30233_6_gram8_checked box30233_6_gram9_checked

private def box30233_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_6_gram6_right.bind (run row30233Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box30233_6_gram14_run0 : Option (Grid 12) := box30233_6_gram14_run0Rows.map Grid.ofRows
private theorem box30233_6_gram14_run0_eq : (box30233_6_gram6_right.bind (run row30233Orientation.signs 2 0x50212130)) = box30233_6_gram14_run0 := by decide +kernel

private theorem box30233_6_gram14_run : box30233_6_gram6_right.bind (run row30233Orientation.signs 2 0x50212130) = box30233_6_gram14_run0 :=
  box30233_6_gram14_run0_eq

private def box30233_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_6_gram14_run0 0 0 0 6 (167234068039000) false).map Grid.toRows)
private def box30233_6_gram14_left : Option (Grid 12) := box30233_6_gram14_leftRows.map Grid.ofRows
private theorem box30233_6_gram14_left_eq : splitChild? row30233Orientation.signs box30233_6_gram14_run0 0 0 0 6 (167234068039000) false = box30233_6_gram14_left := by decide +kernel

private def box30233_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_6_gram14_run0 0 0 0 6 (167234068039000) true).map Grid.toRows)
private def box30233_6_gram14_right : Option (Grid 12) := box30233_6_gram14_rightRows.map Grid.ofRows
private theorem box30233_6_gram14_right_eq : splitChild? row30233Orientation.signs box30233_6_gram14_run0 0 0 0 6 (167234068039000) true = box30233_6_gram14_right := by decide +kernel

private def box30233_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_6_gram14_left.bind (run row30233Orientation.signs 8 0xa062a0525021213032a7a063a3623260))).map Grid.toRows)
private def box30233_6_gram15_run0 : Option (Grid 12) := box30233_6_gram15_run0Rows.map Grid.ofRows
private theorem box30233_6_gram15_run0_eq : (box30233_6_gram14_left.bind (run row30233Orientation.signs 8 0xa062a0525021213032a7a063a3623260)) = box30233_6_gram15_run0 := by decide +kernel

private theorem box30233_6_gram15_run : box30233_6_gram14_left.bind (run row30233Orientation.signs 8 0xa062a0525021213032a7a063a3623260) = box30233_6_gram15_run0 :=
  box30233_6_gram15_run0_eq

def box30233_6_gram15 : Tree 12 := .close 8 0xa062a0525021213032a7a063a3623260
private theorem box30233_6_gram15_checked : box30233_6_gram15.checkToFrom row30233Orientation.signs (fun _ => false) box30233_6_gram14_left = true :=
  Tree.checkToFrom_close_eq box30233_6_gram15_run (by decide +kernel)

private def box30233_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_6_gram14_right.bind (run row30233Orientation.signs 18 0xa0626052a05150212150a0767063a1526052502121502130506232706520706350626520))).map Grid.toRows)
private def box30233_6_gram16_run0 : Option (Grid 12) := box30233_6_gram16_run0Rows.map Grid.ofRows
private theorem box30233_6_gram16_run0_eq : (box30233_6_gram14_right.bind (run row30233Orientation.signs 18 0xa0626052a05150212150a0767063a1526052502121502130506232706520706350626520)) = box30233_6_gram16_run0 := by decide +kernel

private theorem box30233_6_gram16_run : box30233_6_gram14_right.bind (run row30233Orientation.signs 18 0xa0626052a05150212150a0767063a1526052502121502130506232706520706350626520) = box30233_6_gram16_run0 :=
  box30233_6_gram16_run0_eq

def box30233_6_gram16 : Tree 12 := .close 18 0xa0626052a05150212150a0767063a1526052502121502130506232706520706350626520
private theorem box30233_6_gram16_checked : box30233_6_gram16.checkToFrom row30233Orientation.signs (fun _ => false) box30233_6_gram14_right = true :=
  Tree.checkToFrom_close_eq box30233_6_gram16_run (by decide +kernel)

def box30233_6_gram14 : Tree 12 := .split 2 0x50212130 0 6 (167234068039000) box30233_6_gram15 box30233_6_gram16
private theorem box30233_6_gram14_checked : box30233_6_gram14.checkToFrom row30233Orientation.signs (fun _ => false) box30233_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box30233_6_gram14_run box30233_6_gram14_left_eq box30233_6_gram14_right_eq box30233_6_gram15_checked box30233_6_gram16_checked

def box30233_6_gram6 : Tree 12 := .split 1 0x3270 1 3 (79199230761408) box30233_6_gram7 box30233_6_gram14
private theorem box30233_6_gram6_checked : box30233_6_gram6.checkToFrom row30233Orientation.signs (fun _ => false) box30233_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box30233_6_gram6_run box30233_6_gram6_left_eq box30233_6_gram6_right_eq box30233_6_gram7_checked box30233_6_gram14_checked

def box30233_6_gram0 : Tree 12 := .split 3 0xa38697436072 0 6 (128094201590957) box30233_6_gram1 box30233_6_gram6
private theorem box30233_6_gram0_checked : box30233_6_gram0.checkToFrom row30233Orientation.signs (fun _ => false) box30233_6_start = true :=
  Tree.checkToFrom_split_eq box30233_6_gram0_run box30233_6_gram0_left_eq box30233_6_gram0_right_eq box30233_6_gram1_checked box30233_6_gram6_checked

def box30233_6 : CoherenceTree 12 := .box box30233_6_gram0

theorem box30233_6_checked : box30233_6.withAngles row30233Pattern row30233Orientation.signs row30233Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30233Pattern) (s := row30233Orientation.signs) (cuts := row30233Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box30233_6_gram0)
    box30233_6_start_eq box30233_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
