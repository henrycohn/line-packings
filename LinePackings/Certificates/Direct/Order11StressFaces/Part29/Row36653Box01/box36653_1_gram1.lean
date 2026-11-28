module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box01.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box01.Bounds

/-! # Gram checks for row 36653 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_1_gram1_run : box36653_1_gram0_left.bind (run row36653Orientation.signs 0 0x0) = box36653_1_gram0_left :=
  run_from_zero row36653Orientation.signs 0 box36653_1_gram0_left

private def box36653_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram0_left 0 0 0 8 (91405350363414) false).map Grid.toRows)
private def box36653_1_gram1_left : Option (Grid 11) := box36653_1_gram1_leftRows.map Grid.ofRows
private theorem box36653_1_gram1_left_eq : splitChild? row36653Orientation.signs box36653_1_gram0_left 0 0 0 8 (91405350363414) false = box36653_1_gram1_left := by decide +kernel

private def box36653_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram0_left 0 0 0 8 (91405350363414) true).map Grid.toRows)
private def box36653_1_gram1_right : Option (Grid 11) := box36653_1_gram1_rightRows.map Grid.ofRows
private theorem box36653_1_gram1_right_eq : splitChild? row36653Orientation.signs box36653_1_gram0_left 0 0 0 8 (91405350363414) true = box36653_1_gram1_right := by decide +kernel

private theorem box36653_1_gram2_run : box36653_1_gram1_left.bind (run row36653Orientation.signs 0 0x0) = box36653_1_gram1_left :=
  run_from_zero row36653Orientation.signs 0 box36653_1_gram1_left

private def box36653_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram1_left 0 0 5 8 (-91405350363414) false).map Grid.toRows)
private def box36653_1_gram2_left : Option (Grid 11) := box36653_1_gram2_leftRows.map Grid.ofRows
private theorem box36653_1_gram2_left_eq : splitChild? row36653Orientation.signs box36653_1_gram1_left 0 0 5 8 (-91405350363414) false = box36653_1_gram2_left := by decide +kernel

private def box36653_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram1_left 0 0 5 8 (-91405350363414) true).map Grid.toRows)
private def box36653_1_gram2_right : Option (Grid 11) := box36653_1_gram2_rightRows.map Grid.ofRows
private theorem box36653_1_gram2_right_eq : splitChild? row36653Orientation.signs box36653_1_gram1_left 0 0 5 8 (-91405350363414) true = box36653_1_gram2_right := by decide +kernel

private theorem box36653_1_gram3_run : box36653_1_gram2_left.bind (run row36653Orientation.signs 0 0x0) = box36653_1_gram2_left :=
  run_from_zero row36653Orientation.signs 0 box36653_1_gram2_left

private def box36653_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram2_left 0 0 0 5 (39569293513950) false).map Grid.toRows)
private def box36653_1_gram3_left : Option (Grid 11) := box36653_1_gram3_leftRows.map Grid.ofRows
private theorem box36653_1_gram3_left_eq : splitChild? row36653Orientation.signs box36653_1_gram2_left 0 0 0 5 (39569293513950) false = box36653_1_gram3_left := by decide +kernel

private def box36653_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram2_left 0 0 0 5 (39569293513950) true).map Grid.toRows)
private def box36653_1_gram3_right : Option (Grid 11) := box36653_1_gram3_rightRows.map Grid.ofRows
private theorem box36653_1_gram3_right_eq : splitChild? row36653Orientation.signs box36653_1_gram2_left 0 0 0 5 (39569293513950) true = box36653_1_gram3_right := by decide +kernel

private def box36653_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram3_left.bind (run row36653Orientation.signs 8 0x50212150405150212150a05150212150))).map Grid.toRows)
private def box36653_1_gram4_run0 : Option (Grid 11) := box36653_1_gram4_run0Rows.map Grid.ofRows
private theorem box36653_1_gram4_run0_eq : (box36653_1_gram3_left.bind (run row36653Orientation.signs 8 0x50212150405150212150a05150212150)) = box36653_1_gram4_run0 := by decide +kernel

private theorem box36653_1_gram4_run : box36653_1_gram3_left.bind (run row36653Orientation.signs 8 0x50212150405150212150a05150212150) = box36653_1_gram4_run0 :=
  box36653_1_gram4_run0_eq

private def box36653_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram4_run0 0 0 0 8 (39569293513950) false).map Grid.toRows)
private def box36653_1_gram4_left : Option (Grid 11) := box36653_1_gram4_leftRows.map Grid.ofRows
private theorem box36653_1_gram4_left_eq : splitChild? row36653Orientation.signs box36653_1_gram4_run0 0 0 0 8 (39569293513950) false = box36653_1_gram4_left := by decide +kernel

private def box36653_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram4_run0 0 0 0 8 (39569293513950) true).map Grid.toRows)
private def box36653_1_gram4_right : Option (Grid 11) := box36653_1_gram4_rightRows.map Grid.ofRows
private theorem box36653_1_gram4_right_eq : splitChild? row36653Orientation.signs box36653_1_gram4_run0 0 0 0 8 (39569293513950) true = box36653_1_gram4_right := by decide +kernel

private def box36653_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram4_left.bind (run row36653Orientation.signs 2 0x80a5a083))).map Grid.toRows)
private def box36653_1_gram5_run0 : Option (Grid 11) := box36653_1_gram5_run0Rows.map Grid.ofRows
private theorem box36653_1_gram5_run0_eq : (box36653_1_gram4_left.bind (run row36653Orientation.signs 2 0x80a5a083)) = box36653_1_gram5_run0 := by decide +kernel

private theorem box36653_1_gram5_run : box36653_1_gram4_left.bind (run row36653Orientation.signs 2 0x80a5a083) = box36653_1_gram5_run0 :=
  box36653_1_gram5_run0_eq

def box36653_1_gram5 : Tree 11 := .close 2 0x80a5a083
private theorem box36653_1_gram5_checked : box36653_1_gram5.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram5_run (by decide +kernel)

private def box36653_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram4_right.bind (run row36653Orientation.signs 8 0x53808540853053a850a880a5a083a34242514051534154a043803180321080a5405154a031808150a083405154a080a5a08380a5a083))).map Grid.toRows)
private def box36653_1_gram6_run0 : Option (Grid 11) := box36653_1_gram6_run0Rows.map Grid.ofRows
private theorem box36653_1_gram6_run0_eq : (box36653_1_gram4_right.bind (run row36653Orientation.signs 8 0x53808540853053a850a880a5a083a34242514051534154a043803180321080a5405154a031808150a083405154a080a5a08380a5a083)) = box36653_1_gram6_run0 := by decide +kernel

private def box36653_1_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram6_run0.bind (run row36653Orientation.signs 8 0x53808540853053a850a880a5a083a34242514051534154a043803180321080a5405154a03180))).map Grid.toRows)
private def box36653_1_gram6_run8 : Option (Grid 11) := box36653_1_gram6_run8Rows.map Grid.ofRows
private theorem box36653_1_gram6_run8_eq : (box36653_1_gram6_run0.bind (run row36653Orientation.signs 8 0x53808540853053a850a880a5a083a34242514051534154a043803180321080a5405154a03180)) = box36653_1_gram6_run8 := by decide +kernel

private def box36653_1_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram6_run8.bind (run row36653Orientation.signs 8 0x53808540853053a850a880a5a083a342425140515341))).map Grid.toRows)
private def box36653_1_gram6_run16 : Option (Grid 11) := box36653_1_gram6_run16Rows.map Grid.ofRows
private theorem box36653_1_gram6_run16_eq : (box36653_1_gram6_run8.bind (run row36653Orientation.signs 8 0x53808540853053a850a880a5a083a342425140515341)) = box36653_1_gram6_run16 := by decide +kernel

private def box36653_1_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram6_run16.bind (run row36653Orientation.signs 3 0x538085408530))).map Grid.toRows)
private def box36653_1_gram6_run24 : Option (Grid 11) := box36653_1_gram6_run24Rows.map Grid.ofRows
private theorem box36653_1_gram6_run24_eq : (box36653_1_gram6_run16.bind (run row36653Orientation.signs 3 0x538085408530)) = box36653_1_gram6_run24 := by decide +kernel

private theorem box36653_1_gram6_run : box36653_1_gram4_right.bind (run row36653Orientation.signs 27 0x53808540853053a850a880a5a083a34242514051534154a043803180321080a5405154a031808150a083405154a080a5a08380a5a083) = box36653_1_gram6_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x53808540853053a850a880a5a083a34242514051534154a043803180321080a5405154a031808150a083405154a080a5a08380a5a083 box36653_1_gram6_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x53808540853053a850a880a5a083a34242514051534154a043803180321080a5405154a03180 box36653_1_gram6_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x53808540853053a850a880a5a083a342425140515341 box36653_1_gram6_run16_eq (box36653_1_gram6_run24_eq)))

def box36653_1_gram6 : Tree 11 := .close 27 0x53808540853053a850a880a5a083a34242514051534154a043803180321080a5405154a031808150a083405154a080a5a08380a5a083
private theorem box36653_1_gram6_checked : box36653_1_gram6.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram6_run (by decide +kernel)

def box36653_1_gram4 : Tree 11 := .split 8 0x50212150405150212150a05150212150 0 8 (39569293513950) box36653_1_gram5 box36653_1_gram6
private theorem box36653_1_gram4_checked : box36653_1_gram4.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram3_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram4_run box36653_1_gram4_left_eq box36653_1_gram4_right_eq box36653_1_gram5_checked box36653_1_gram6_checked

private def box36653_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram3_right.bind (run row36653Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box36653_1_gram7_run0 : Option (Grid 11) := box36653_1_gram7_run0Rows.map Grid.ofRows
private theorem box36653_1_gram7_run0_eq : (box36653_1_gram3_right.bind (run row36653Orientation.signs 2 0x31202150)) = box36653_1_gram7_run0 := by decide +kernel

private theorem box36653_1_gram7_run : box36653_1_gram3_right.bind (run row36653Orientation.signs 2 0x31202150) = box36653_1_gram7_run0 :=
  box36653_1_gram7_run0_eq

private def box36653_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram7_run0 0 0 0 8 (39569293513950) false).map Grid.toRows)
private def box36653_1_gram7_left : Option (Grid 11) := box36653_1_gram7_leftRows.map Grid.ofRows
private theorem box36653_1_gram7_left_eq : splitChild? row36653Orientation.signs box36653_1_gram7_run0 0 0 0 8 (39569293513950) false = box36653_1_gram7_left := by decide +kernel

private def box36653_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram7_run0 0 0 0 8 (39569293513950) true).map Grid.toRows)
private def box36653_1_gram7_right : Option (Grid 11) := box36653_1_gram7_rightRows.map Grid.ofRows
private theorem box36653_1_gram7_right_eq : splitChild? row36653Orientation.signs box36653_1_gram7_run0 0 0 0 8 (39569293513950) true = box36653_1_gram7_right := by decide +kernel

private def box36653_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram7_left.bind (run row36653Orientation.signs 6 0x6032823053203210a0833180))).map Grid.toRows)
private def box36653_1_gram8_run0 : Option (Grid 11) := box36653_1_gram8_run0Rows.map Grid.ofRows
private theorem box36653_1_gram8_run0_eq : (box36653_1_gram7_left.bind (run row36653Orientation.signs 6 0x6032823053203210a0833180)) = box36653_1_gram8_run0 := by decide +kernel

private theorem box36653_1_gram8_run : box36653_1_gram7_left.bind (run row36653Orientation.signs 6 0x6032823053203210a0833180) = box36653_1_gram8_run0 :=
  box36653_1_gram8_run0_eq

private def box36653_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram8_run0 0 0 5 8 (-143241407212878) false).map Grid.toRows)
private def box36653_1_gram8_left : Option (Grid 11) := box36653_1_gram8_leftRows.map Grid.ofRows
private theorem box36653_1_gram8_left_eq : splitChild? row36653Orientation.signs box36653_1_gram8_run0 0 0 5 8 (-143241407212878) false = box36653_1_gram8_left := by decide +kernel

private def box36653_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram8_run0 0 0 5 8 (-143241407212878) true).map Grid.toRows)
private def box36653_1_gram8_right : Option (Grid 11) := box36653_1_gram8_rightRows.map Grid.ofRows
private theorem box36653_1_gram8_right_eq : splitChild? row36653Orientation.signs box36653_1_gram8_run0 0 0 5 8 (-143241407212878) true = box36653_1_gram8_right := by decide +kernel

private def box36653_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram8_left.bind (run row36653Orientation.signs 5 0x50a880a5a085a052a285))).map Grid.toRows)
private def box36653_1_gram9_run0 : Option (Grid 11) := box36653_1_gram9_run0Rows.map Grid.ofRows
private theorem box36653_1_gram9_run0_eq : (box36653_1_gram8_left.bind (run row36653Orientation.signs 5 0x50a880a5a085a052a285)) = box36653_1_gram9_run0 := by decide +kernel

private theorem box36653_1_gram9_run : box36653_1_gram8_left.bind (run row36653Orientation.signs 5 0x50a880a5a085a052a285) = box36653_1_gram9_run0 :=
  box36653_1_gram9_run0_eq

def box36653_1_gram9 : Tree 11 := .close 5 0x50a880a5a085a052a285
private theorem box36653_1_gram9_checked : box36653_1_gram9.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram9_run (by decide +kernel)

private def box36653_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram8_right.bind (run row36653Orientation.signs 8 0x31808150315053a850a880a5a085a36585a0658053a8a386a685a0526532652053a8a2856085))).map Grid.toRows)
private def box36653_1_gram10_run0 : Option (Grid 11) := box36653_1_gram10_run0Rows.map Grid.ofRows
private theorem box36653_1_gram10_run0_eq : (box36653_1_gram8_right.bind (run row36653Orientation.signs 8 0x31808150315053a850a880a5a085a36585a0658053a8a386a685a0526532652053a8a2856085)) = box36653_1_gram10_run0 := by decide +kernel

private def box36653_1_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram10_run0.bind (run row36653Orientation.signs 8 0x31808150315053a850a880a5a085a36585a0658053a8))).map Grid.toRows)
private def box36653_1_gram10_run8 : Option (Grid 11) := box36653_1_gram10_run8Rows.map Grid.ofRows
private theorem box36653_1_gram10_run8_eq : (box36653_1_gram10_run0.bind (run row36653Orientation.signs 8 0x31808150315053a850a880a5a085a36585a0658053a8)) = box36653_1_gram10_run8 := by decide +kernel

private def box36653_1_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram10_run8.bind (run row36653Orientation.signs 3 0x318081503150))).map Grid.toRows)
private def box36653_1_gram10_run16 : Option (Grid 11) := box36653_1_gram10_run16Rows.map Grid.ofRows
private theorem box36653_1_gram10_run16_eq : (box36653_1_gram10_run8.bind (run row36653Orientation.signs 3 0x318081503150)) = box36653_1_gram10_run16 := by decide +kernel

private theorem box36653_1_gram10_run : box36653_1_gram8_right.bind (run row36653Orientation.signs 19 0x31808150315053a850a880a5a085a36585a0658053a8a386a685a0526532652053a8a2856085) = box36653_1_gram10_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x31808150315053a850a880a5a085a36585a0658053a8a386a685a0526532652053a8a2856085 box36653_1_gram10_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x31808150315053a850a880a5a085a36585a0658053a8 box36653_1_gram10_run8_eq (box36653_1_gram10_run16_eq))

def box36653_1_gram10 : Tree 11 := .close 19 0x31808150315053a850a880a5a085a36585a0658053a8a386a685a0526532652053a8a2856085
private theorem box36653_1_gram10_checked : box36653_1_gram10.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram10_run (by decide +kernel)

def box36653_1_gram8 : Tree 11 := .split 6 0x6032823053203210a0833180 5 8 (-143241407212878) box36653_1_gram9 box36653_1_gram10
private theorem box36653_1_gram8_checked : box36653_1_gram8.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram7_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram8_run box36653_1_gram8_left_eq box36653_1_gram8_right_eq box36653_1_gram9_checked box36653_1_gram10_checked

private def box36653_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram7_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_1_gram11_run0 : Option (Grid 11) := box36653_1_gram11_run0Rows.map Grid.ofRows
private theorem box36653_1_gram11_run0_eq : (box36653_1_gram7_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_1_gram11_run0 := by decide +kernel

private theorem box36653_1_gram11_run : box36653_1_gram7_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_1_gram11_run0 :=
  box36653_1_gram11_run0_eq

private def box36653_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram11_run0 0 0 5 8 (-143241407212878) false).map Grid.toRows)
private def box36653_1_gram11_left : Option (Grid 11) := box36653_1_gram11_leftRows.map Grid.ofRows
private theorem box36653_1_gram11_left_eq : splitChild? row36653Orientation.signs box36653_1_gram11_run0 0 0 5 8 (-143241407212878) false = box36653_1_gram11_left := by decide +kernel

private def box36653_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram11_run0 0 0 5 8 (-143241407212878) true).map Grid.toRows)
private def box36653_1_gram11_right : Option (Grid 11) := box36653_1_gram11_rightRows.map Grid.ofRows
private theorem box36653_1_gram11_right_eq : splitChild? row36653Orientation.signs box36653_1_gram11_run0 0 0 5 8 (-143241407212878) true = box36653_1_gram11_right := by decide +kernel

private def box36653_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram11_left.bind (run row36653Orientation.signs 6 0xa685a285821065a854a88150))).map Grid.toRows)
private def box36653_1_gram12_run0 : Option (Grid 11) := box36653_1_gram12_run0Rows.map Grid.ofRows
private theorem box36653_1_gram12_run0_eq : (box36653_1_gram11_left.bind (run row36653Orientation.signs 6 0xa685a285821065a854a88150)) = box36653_1_gram12_run0 := by decide +kernel

private theorem box36653_1_gram12_run : box36653_1_gram11_left.bind (run row36653Orientation.signs 6 0xa685a285821065a854a88150) = box36653_1_gram12_run0 :=
  box36653_1_gram12_run0_eq

private def box36653_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram12_run0 0 0 0 5 (65487321938682) false).map Grid.toRows)
private def box36653_1_gram12_left : Option (Grid 11) := box36653_1_gram12_leftRows.map Grid.ofRows
private theorem box36653_1_gram12_left_eq : splitChild? row36653Orientation.signs box36653_1_gram12_run0 0 0 0 5 (65487321938682) false = box36653_1_gram12_left := by decide +kernel

private def box36653_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram12_run0 0 0 0 5 (65487321938682) true).map Grid.toRows)
private def box36653_1_gram12_right : Option (Grid 11) := box36653_1_gram12_rightRows.map Grid.ofRows
private theorem box36653_1_gram12_right_eq : splitChild? row36653Orientation.signs box36653_1_gram12_run0 0 0 0 5 (65487321938682) true = box36653_1_gram12_right := by decide +kernel

private def box36653_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram12_left.bind (run row36653Orientation.signs 3 0x80a5a085a052))).map Grid.toRows)
private def box36653_1_gram13_run0 : Option (Grid 11) := box36653_1_gram13_run0Rows.map Grid.ofRows
private theorem box36653_1_gram13_run0_eq : (box36653_1_gram12_left.bind (run row36653Orientation.signs 3 0x80a5a085a052)) = box36653_1_gram13_run0 := by decide +kernel

private theorem box36653_1_gram13_run : box36653_1_gram12_left.bind (run row36653Orientation.signs 3 0x80a5a085a052) = box36653_1_gram13_run0 :=
  box36653_1_gram13_run0_eq

def box36653_1_gram13 : Tree 11 := .close 3 0x80a5a085a052
private theorem box36653_1_gram13_checked : box36653_1_gram13.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram12_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram13_run (by decide +kernel)

private def box36653_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram12_right.bind (run row36653Orientation.signs 8 0xa063605265a0a68050a880a5a085a054a052a285821060522150))).map Grid.toRows)
private def box36653_1_gram14_run0 : Option (Grid 11) := box36653_1_gram14_run0Rows.map Grid.ofRows
private theorem box36653_1_gram14_run0_eq : (box36653_1_gram12_right.bind (run row36653Orientation.signs 8 0xa063605265a0a68050a880a5a085a054a052a285821060522150)) = box36653_1_gram14_run0 := by decide +kernel

private def box36653_1_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram14_run0.bind (run row36653Orientation.signs 5 0xa063605265a0a68050a8))).map Grid.toRows)
private def box36653_1_gram14_run8 : Option (Grid 11) := box36653_1_gram14_run8Rows.map Grid.ofRows
private theorem box36653_1_gram14_run8_eq : (box36653_1_gram14_run0.bind (run row36653Orientation.signs 5 0xa063605265a0a68050a8)) = box36653_1_gram14_run8 := by decide +kernel

private theorem box36653_1_gram14_run : box36653_1_gram12_right.bind (run row36653Orientation.signs 13 0xa063605265a0a68050a880a5a085a054a052a285821060522150) = box36653_1_gram14_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0xa063605265a0a68050a880a5a085a054a052a285821060522150 box36653_1_gram14_run0_eq (box36653_1_gram14_run8_eq)

def box36653_1_gram14 : Tree 11 := .close 13 0xa063605265a0a68050a880a5a085a054a052a285821060522150
private theorem box36653_1_gram14_checked : box36653_1_gram14.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram12_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram14_run (by decide +kernel)

def box36653_1_gram12 : Tree 11 := .split 6 0xa685a285821065a854a88150 0 5 (65487321938682) box36653_1_gram13 box36653_1_gram14
private theorem box36653_1_gram12_checked : box36653_1_gram12.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram11_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram12_run box36653_1_gram12_left_eq box36653_1_gram12_right_eq box36653_1_gram13_checked box36653_1_gram14_checked

private def box36653_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram11_right.bind (run row36653Orientation.signs 2 0xa052a285))).map Grid.toRows)
private def box36653_1_gram15_run0 : Option (Grid 11) := box36653_1_gram15_run0Rows.map Grid.ofRows
private theorem box36653_1_gram15_run0_eq : (box36653_1_gram11_right.bind (run row36653Orientation.signs 2 0xa052a285)) = box36653_1_gram15_run0 := by decide +kernel

private theorem box36653_1_gram15_run : box36653_1_gram11_right.bind (run row36653Orientation.signs 2 0xa052a285) = box36653_1_gram15_run0 :=
  box36653_1_gram15_run0_eq

private def box36653_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram15_run0 0 0 0 5 (65487321938682) false).map Grid.toRows)
private def box36653_1_gram15_left : Option (Grid 11) := box36653_1_gram15_leftRows.map Grid.ofRows
private theorem box36653_1_gram15_left_eq : splitChild? row36653Orientation.signs box36653_1_gram15_run0 0 0 0 5 (65487321938682) false = box36653_1_gram15_left := by decide +kernel

private def box36653_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram15_run0 0 0 0 5 (65487321938682) true).map Grid.toRows)
private def box36653_1_gram15_right : Option (Grid 11) := box36653_1_gram15_rightRows.map Grid.ofRows
private theorem box36653_1_gram15_right_eq : splitChild? row36653Orientation.signs box36653_1_gram15_run0 0 0 0 5 (65487321938682) true = box36653_1_gram15_right := by decide +kernel

private def box36653_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram15_left.bind (run row36653Orientation.signs 3 0xa085a05285a0))).map Grid.toRows)
private def box36653_1_gram16_run0 : Option (Grid 11) := box36653_1_gram16_run0Rows.map Grid.ofRows
private theorem box36653_1_gram16_run0_eq : (box36653_1_gram15_left.bind (run row36653Orientation.signs 3 0xa085a05285a0)) = box36653_1_gram16_run0 := by decide +kernel

private theorem box36653_1_gram16_run : box36653_1_gram15_left.bind (run row36653Orientation.signs 3 0xa085a05285a0) = box36653_1_gram16_run0 :=
  box36653_1_gram16_run0_eq

def box36653_1_gram16 : Tree 11 := .close 3 0xa085a05285a0
private theorem box36653_1_gram16_checked : box36653_1_gram16.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram15_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram16_run (by decide +kernel)

private def box36653_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram15_right.bind (run row36653Orientation.signs 2 0x81502150))).map Grid.toRows)
private def box36653_1_gram17_run0 : Option (Grid 11) := box36653_1_gram17_run0Rows.map Grid.ofRows
private theorem box36653_1_gram17_run0_eq : (box36653_1_gram15_right.bind (run row36653Orientation.signs 2 0x81502150)) = box36653_1_gram17_run0 := by decide +kernel

private theorem box36653_1_gram17_run : box36653_1_gram15_right.bind (run row36653Orientation.signs 2 0x81502150) = box36653_1_gram17_run0 :=
  box36653_1_gram17_run0_eq

private def box36653_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram17_run0 0 0 0 8 (65487321938682) false).map Grid.toRows)
private def box36653_1_gram17_left : Option (Grid 11) := box36653_1_gram17_leftRows.map Grid.ofRows
private theorem box36653_1_gram17_left_eq : splitChild? row36653Orientation.signs box36653_1_gram17_run0 0 0 0 8 (65487321938682) false = box36653_1_gram17_left := by decide +kernel

private def box36653_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram17_run0 0 0 0 8 (65487321938682) true).map Grid.toRows)
private def box36653_1_gram17_right : Option (Grid 11) := box36653_1_gram17_rightRows.map Grid.ofRows
private theorem box36653_1_gram17_right_eq : splitChild? row36653Orientation.signs box36653_1_gram17_run0 0 0 0 8 (65487321938682) true = box36653_1_gram17_right := by decide +kernel

private def box36653_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram17_left.bind (run row36653Orientation.signs 3 0xa085a08385a0))).map Grid.toRows)
private def box36653_1_gram18_run0 : Option (Grid 11) := box36653_1_gram18_run0Rows.map Grid.ofRows
private theorem box36653_1_gram18_run0_eq : (box36653_1_gram17_left.bind (run row36653Orientation.signs 3 0xa085a08385a0)) = box36653_1_gram18_run0 := by decide +kernel

private theorem box36653_1_gram18_run : box36653_1_gram17_left.bind (run row36653Orientation.signs 3 0xa085a08385a0) = box36653_1_gram18_run0 :=
  box36653_1_gram18_run0_eq

def box36653_1_gram18 : Tree 11 := .close 3 0xa085a08385a0
private theorem box36653_1_gram18_checked : box36653_1_gram18.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram17_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram18_run (by decide +kernel)

private def box36653_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram17_right.bind (run row36653Orientation.signs 5 0x80a5a085a052a2858210))).map Grid.toRows)
private def box36653_1_gram19_run0 : Option (Grid 11) := box36653_1_gram19_run0Rows.map Grid.ofRows
private theorem box36653_1_gram19_run0_eq : (box36653_1_gram17_right.bind (run row36653Orientation.signs 5 0x80a5a085a052a2858210)) = box36653_1_gram19_run0 := by decide +kernel

private theorem box36653_1_gram19_run : box36653_1_gram17_right.bind (run row36653Orientation.signs 5 0x80a5a085a052a2858210) = box36653_1_gram19_run0 :=
  box36653_1_gram19_run0_eq

def box36653_1_gram19 : Tree 11 := .close 5 0x80a5a085a052a2858210
private theorem box36653_1_gram19_checked : box36653_1_gram19.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram17_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram19_run (by decide +kernel)

def box36653_1_gram17 : Tree 11 := .split 2 0x81502150 0 8 (65487321938682) box36653_1_gram18 box36653_1_gram19
private theorem box36653_1_gram17_checked : box36653_1_gram17.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram15_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram17_run box36653_1_gram17_left_eq box36653_1_gram17_right_eq box36653_1_gram18_checked box36653_1_gram19_checked

def box36653_1_gram15 : Tree 11 := .split 2 0xa052a285 0 5 (65487321938682) box36653_1_gram16 box36653_1_gram17
private theorem box36653_1_gram15_checked : box36653_1_gram15.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram11_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram15_run box36653_1_gram15_left_eq box36653_1_gram15_right_eq box36653_1_gram16_checked box36653_1_gram17_checked

def box36653_1_gram11 : Tree 11 := .split 1 0xa083 5 8 (-143241407212878) box36653_1_gram12 box36653_1_gram15
private theorem box36653_1_gram11_checked : box36653_1_gram11.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram7_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram11_run box36653_1_gram11_left_eq box36653_1_gram11_right_eq box36653_1_gram12_checked box36653_1_gram15_checked

def box36653_1_gram7 : Tree 11 := .split 2 0x31202150 0 8 (39569293513950) box36653_1_gram8 box36653_1_gram11
private theorem box36653_1_gram7_checked : box36653_1_gram7.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram7_run box36653_1_gram7_left_eq box36653_1_gram7_right_eq box36653_1_gram8_checked box36653_1_gram11_checked

def box36653_1_gram3 : Tree 11 := .split 0 0x0 0 5 (39569293513950) box36653_1_gram4 box36653_1_gram7
private theorem box36653_1_gram3_checked : box36653_1_gram3.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram3_run box36653_1_gram3_left_eq box36653_1_gram3_right_eq box36653_1_gram4_checked box36653_1_gram7_checked

private theorem box36653_1_gram20_run : box36653_1_gram2_right.bind (run row36653Orientation.signs 0 0x0) = box36653_1_gram2_right :=
  run_from_zero row36653Orientation.signs 0 box36653_1_gram2_right

private def box36653_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram2_right 0 0 0 5 (39569293513950) false).map Grid.toRows)
private def box36653_1_gram20_left : Option (Grid 11) := box36653_1_gram20_leftRows.map Grid.ofRows
private theorem box36653_1_gram20_left_eq : splitChild? row36653Orientation.signs box36653_1_gram2_right 0 0 0 5 (39569293513950) false = box36653_1_gram20_left := by decide +kernel

private def box36653_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram2_right 0 0 0 5 (39569293513950) true).map Grid.toRows)
private def box36653_1_gram20_right : Option (Grid 11) := box36653_1_gram20_rightRows.map Grid.ofRows
private theorem box36653_1_gram20_right_eq : splitChild? row36653Orientation.signs box36653_1_gram2_right 0 0 0 5 (39569293513950) true = box36653_1_gram20_right := by decide +kernel

private def box36653_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram20_left.bind (run row36653Orientation.signs 8 0x40515021215031203210502121503120a05150212150))).map Grid.toRows)
private def box36653_1_gram21_run0 : Option (Grid 11) := box36653_1_gram21_run0Rows.map Grid.ofRows
private theorem box36653_1_gram21_run0_eq : (box36653_1_gram20_left.bind (run row36653Orientation.signs 8 0x40515021215031203210502121503120a05150212150)) = box36653_1_gram21_run0 := by decide +kernel

private def box36653_1_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram21_run0.bind (run row36653Orientation.signs 3 0x405150212150))).map Grid.toRows)
private def box36653_1_gram21_run8 : Option (Grid 11) := box36653_1_gram21_run8Rows.map Grid.ofRows
private theorem box36653_1_gram21_run8_eq : (box36653_1_gram21_run0.bind (run row36653Orientation.signs 3 0x405150212150)) = box36653_1_gram21_run8 := by decide +kernel

private theorem box36653_1_gram21_run : box36653_1_gram20_left.bind (run row36653Orientation.signs 11 0x40515021215031203210502121503120a05150212150) = box36653_1_gram21_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x40515021215031203210502121503120a05150212150 box36653_1_gram21_run0_eq (box36653_1_gram21_run8_eq)

private def box36653_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram21_run8 0 0 0 8 (39569293513950) false).map Grid.toRows)
private def box36653_1_gram21_left : Option (Grid 11) := box36653_1_gram21_leftRows.map Grid.ofRows
private theorem box36653_1_gram21_left_eq : splitChild? row36653Orientation.signs box36653_1_gram21_run8 0 0 0 8 (39569293513950) false = box36653_1_gram21_left := by decide +kernel

private def box36653_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram21_run8 0 0 0 8 (39569293513950) true).map Grid.toRows)
private def box36653_1_gram21_right : Option (Grid 11) := box36653_1_gram21_rightRows.map Grid.ofRows
private theorem box36653_1_gram21_right_eq : splitChild? row36653Orientation.signs box36653_1_gram21_run8 0 0 0 8 (39569293513950) true = box36653_1_gram21_right := by decide +kernel

private def box36653_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram21_left.bind (run row36653Orientation.signs 8 0x21a5a183a243a342438142515480813031203210408131808150))).map Grid.toRows)
private def box36653_1_gram22_run0 : Option (Grid 11) := box36653_1_gram22_run0Rows.map Grid.ofRows
private theorem box36653_1_gram22_run0_eq : (box36653_1_gram21_left.bind (run row36653Orientation.signs 8 0x21a5a183a243a342438142515480813031203210408131808150)) = box36653_1_gram22_run0 := by decide +kernel

private def box36653_1_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram22_run0.bind (run row36653Orientation.signs 5 0x21a5a183a243a3424381))).map Grid.toRows)
private def box36653_1_gram22_run8 : Option (Grid 11) := box36653_1_gram22_run8Rows.map Grid.ofRows
private theorem box36653_1_gram22_run8_eq : (box36653_1_gram22_run0.bind (run row36653Orientation.signs 5 0x21a5a183a243a3424381)) = box36653_1_gram22_run8 := by decide +kernel

private theorem box36653_1_gram22_run : box36653_1_gram21_left.bind (run row36653Orientation.signs 13 0x21a5a183a243a342438142515480813031203210408131808150) = box36653_1_gram22_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x21a5a183a243a342438142515480813031203210408131808150 box36653_1_gram22_run0_eq (box36653_1_gram22_run8_eq)

def box36653_1_gram22 : Tree 11 := .close 13 0x21a5a183a243a342438142515480813031203210408131808150
private theorem box36653_1_gram22_checked : box36653_1_gram22.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram21_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram22_run (by decide +kernel)

private def box36653_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram21_right.bind (run row36653Orientation.signs 8 0xa45154a0a150a083a3424251405154a043803210a083a342425140515480312032104051548031808150))).map Grid.toRows)
private def box36653_1_gram23_run0 : Option (Grid 11) := box36653_1_gram23_run0Rows.map Grid.ofRows
private theorem box36653_1_gram23_run0_eq : (box36653_1_gram21_right.bind (run row36653Orientation.signs 8 0xa45154a0a150a083a3424251405154a043803210a083a342425140515480312032104051548031808150)) = box36653_1_gram23_run0 := by decide +kernel

private def box36653_1_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram23_run0.bind (run row36653Orientation.signs 8 0xa45154a0a150a083a3424251405154a043803210a083a3424251))).map Grid.toRows)
private def box36653_1_gram23_run8 : Option (Grid 11) := box36653_1_gram23_run8Rows.map Grid.ofRows
private theorem box36653_1_gram23_run8_eq : (box36653_1_gram23_run0.bind (run row36653Orientation.signs 8 0xa45154a0a150a083a3424251405154a043803210a083a3424251)) = box36653_1_gram23_run8 := by decide +kernel

private def box36653_1_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram23_run8.bind (run row36653Orientation.signs 5 0xa45154a0a150a083a342))).map Grid.toRows)
private def box36653_1_gram23_run16 : Option (Grid 11) := box36653_1_gram23_run16Rows.map Grid.ofRows
private theorem box36653_1_gram23_run16_eq : (box36653_1_gram23_run8.bind (run row36653Orientation.signs 5 0xa45154a0a150a083a342)) = box36653_1_gram23_run16 := by decide +kernel

private theorem box36653_1_gram23_run : box36653_1_gram21_right.bind (run row36653Orientation.signs 21 0xa45154a0a150a083a3424251405154a043803210a083a342425140515480312032104051548031808150) = box36653_1_gram23_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0xa45154a0a150a083a3424251405154a043803210a083a342425140515480312032104051548031808150 box36653_1_gram23_run0_eq (run_from_eq row36653Orientation.signs 8 5 0xa45154a0a150a083a3424251405154a043803210a083a3424251 box36653_1_gram23_run8_eq (box36653_1_gram23_run16_eq))

def box36653_1_gram23 : Tree 11 := .close 21 0xa45154a0a150a083a3424251405154a043803210a083a342425140515480312032104051548031808150
private theorem box36653_1_gram23_checked : box36653_1_gram23.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram21_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram23_run (by decide +kernel)

def box36653_1_gram21 : Tree 11 := .split 11 0x40515021215031203210502121503120a05150212150 0 8 (39569293513950) box36653_1_gram22 box36653_1_gram23
private theorem box36653_1_gram21_checked : box36653_1_gram21.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram20_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram21_run box36653_1_gram21_left_eq box36653_1_gram21_right_eq box36653_1_gram22_checked box36653_1_gram23_checked

private def box36653_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram20_right.bind (run row36653Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box36653_1_gram24_run0 : Option (Grid 11) := box36653_1_gram24_run0Rows.map Grid.ofRows
private theorem box36653_1_gram24_run0_eq : (box36653_1_gram20_right.bind (run row36653Orientation.signs 2 0x31202150)) = box36653_1_gram24_run0 := by decide +kernel

private theorem box36653_1_gram24_run : box36653_1_gram20_right.bind (run row36653Orientation.signs 2 0x31202150) = box36653_1_gram24_run0 :=
  box36653_1_gram24_run0_eq

private def box36653_1_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram24_run0 0 0 0 8 (39569293513950) false).map Grid.toRows)
private def box36653_1_gram24_left : Option (Grid 11) := box36653_1_gram24_leftRows.map Grid.ofRows
private theorem box36653_1_gram24_left_eq : splitChild? row36653Orientation.signs box36653_1_gram24_run0 0 0 0 8 (39569293513950) false = box36653_1_gram24_left := by decide +kernel

private def box36653_1_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram24_run0 0 0 0 8 (39569293513950) true).map Grid.toRows)
private def box36653_1_gram24_right : Option (Grid 11) := box36653_1_gram24_rightRows.map Grid.ofRows
private theorem box36653_1_gram24_right_eq : splitChild? row36653Orientation.signs box36653_1_gram24_run0 0 0 0 8 (39569293513950) true = box36653_1_gram24_right := by decide +kernel

private def box36653_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram24_left.bind (run row36653Orientation.signs 8 0xa052a2856582603282305310321031808150))).map Grid.toRows)
private def box36653_1_gram25_run0 : Option (Grid 11) := box36653_1_gram25_run0Rows.map Grid.ofRows
private theorem box36653_1_gram25_run0_eq : (box36653_1_gram24_left.bind (run row36653Orientation.signs 8 0xa052a2856582603282305310321031808150)) = box36653_1_gram25_run0 := by decide +kernel

private def box36653_1_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram25_run0.bind (run row36653Orientation.signs 1 0xa052))).map Grid.toRows)
private def box36653_1_gram25_run8 : Option (Grid 11) := box36653_1_gram25_run8Rows.map Grid.ofRows
private theorem box36653_1_gram25_run8_eq : (box36653_1_gram25_run0.bind (run row36653Orientation.signs 1 0xa052)) = box36653_1_gram25_run8 := by decide +kernel

private theorem box36653_1_gram25_run : box36653_1_gram24_left.bind (run row36653Orientation.signs 9 0xa052a2856582603282305310321031808150) = box36653_1_gram25_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa052a2856582603282305310321031808150 box36653_1_gram25_run0_eq (box36653_1_gram25_run8_eq)

private def box36653_1_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram25_run8 0 0 5 8 (-39569293513950) false).map Grid.toRows)
private def box36653_1_gram25_left : Option (Grid 11) := box36653_1_gram25_leftRows.map Grid.ofRows
private theorem box36653_1_gram25_left_eq : splitChild? row36653Orientation.signs box36653_1_gram25_run8 0 0 5 8 (-39569293513950) false = box36653_1_gram25_left := by decide +kernel

private def box36653_1_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram25_run8 0 0 5 8 (-39569293513950) true).map Grid.toRows)
private def box36653_1_gram25_right : Option (Grid 11) := box36653_1_gram25_rightRows.map Grid.ofRows
private theorem box36653_1_gram25_right_eq : splitChild? row36653Orientation.signs box36653_1_gram25_run8 0 0 5 8 (-39569293513950) true = box36653_1_gram25_right := by decide +kernel

private def box36653_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram25_left.bind (run row36653Orientation.signs 8 0x5320321053a8a365315253a8a6856532a38053a8a085))).map Grid.toRows)
private def box36653_1_gram26_run0 : Option (Grid 11) := box36653_1_gram26_run0Rows.map Grid.ofRows
private theorem box36653_1_gram26_run0_eq : (box36653_1_gram25_left.bind (run row36653Orientation.signs 8 0x5320321053a8a365315253a8a6856532a38053a8a085)) = box36653_1_gram26_run0 := by decide +kernel

private def box36653_1_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram26_run0.bind (run row36653Orientation.signs 3 0x5320321053a8))).map Grid.toRows)
private def box36653_1_gram26_run8 : Option (Grid 11) := box36653_1_gram26_run8Rows.map Grid.ofRows
private theorem box36653_1_gram26_run8_eq : (box36653_1_gram26_run0.bind (run row36653Orientation.signs 3 0x5320321053a8)) = box36653_1_gram26_run8 := by decide +kernel

private theorem box36653_1_gram26_run : box36653_1_gram25_left.bind (run row36653Orientation.signs 11 0x5320321053a8a365315253a8a6856532a38053a8a085) = box36653_1_gram26_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x5320321053a8a365315253a8a6856532a38053a8a085 box36653_1_gram26_run0_eq (box36653_1_gram26_run8_eq)

def box36653_1_gram26 : Tree 11 := .close 11 0x5320321053a8a365315253a8a6856532a38053a8a085
private theorem box36653_1_gram26_checked : box36653_1_gram26.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram25_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram26_run (by decide +kernel)

private def box36653_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram25_right.bind (run row36653Orientation.signs 8 0x63a5a6856580856065205320321053a8a38560856532538031808150))).map Grid.toRows)
private def box36653_1_gram27_run0 : Option (Grid 11) := box36653_1_gram27_run0Rows.map Grid.ofRows
private theorem box36653_1_gram27_run0_eq : (box36653_1_gram25_right.bind (run row36653Orientation.signs 8 0x63a5a6856580856065205320321053a8a38560856532538031808150)) = box36653_1_gram27_run0 := by decide +kernel

private def box36653_1_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram27_run0.bind (run row36653Orientation.signs 6 0x63a5a6856580856065205320))).map Grid.toRows)
private def box36653_1_gram27_run8 : Option (Grid 11) := box36653_1_gram27_run8Rows.map Grid.ofRows
private theorem box36653_1_gram27_run8_eq : (box36653_1_gram27_run0.bind (run row36653Orientation.signs 6 0x63a5a6856580856065205320)) = box36653_1_gram27_run8 := by decide +kernel

private theorem box36653_1_gram27_run : box36653_1_gram25_right.bind (run row36653Orientation.signs 14 0x63a5a6856580856065205320321053a8a38560856532538031808150) = box36653_1_gram27_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x63a5a6856580856065205320321053a8a38560856532538031808150 box36653_1_gram27_run0_eq (box36653_1_gram27_run8_eq)

def box36653_1_gram27 : Tree 11 := .close 14 0x63a5a6856580856065205320321053a8a38560856532538031808150
private theorem box36653_1_gram27_checked : box36653_1_gram27.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram25_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram27_run (by decide +kernel)

def box36653_1_gram25 : Tree 11 := .split 9 0xa052a2856582603282305310321031808150 5 8 (-39569293513950) box36653_1_gram26 box36653_1_gram27
private theorem box36653_1_gram25_checked : box36653_1_gram25.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram24_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram25_run box36653_1_gram25_left_eq box36653_1_gram25_right_eq box36653_1_gram26_checked box36653_1_gram27_checked

private theorem box36653_1_gram28_run : box36653_1_gram24_right.bind (run row36653Orientation.signs 0 0x0) = box36653_1_gram24_right :=
  run_from_zero row36653Orientation.signs 0 box36653_1_gram24_right

private def box36653_1_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram24_right 0 0 5 8 (-39569293513950) false).map Grid.toRows)
private def box36653_1_gram28_left : Option (Grid 11) := box36653_1_gram28_leftRows.map Grid.ofRows
private theorem box36653_1_gram28_left_eq : splitChild? row36653Orientation.signs box36653_1_gram24_right 0 0 5 8 (-39569293513950) false = box36653_1_gram28_left := by decide +kernel

private def box36653_1_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram24_right 0 0 5 8 (-39569293513950) true).map Grid.toRows)
private def box36653_1_gram28_right : Option (Grid 11) := box36653_1_gram28_rightRows.map Grid.ofRows
private theorem box36653_1_gram28_right_eq : splitChild? row36653Orientation.signs box36653_1_gram24_right 0 0 5 8 (-39569293513950) true = box36653_1_gram28_right := by decide +kernel

private def box36653_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram28_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_1_gram29_run0 : Option (Grid 11) := box36653_1_gram29_run0Rows.map Grid.ofRows
private theorem box36653_1_gram29_run0_eq : (box36653_1_gram28_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_1_gram29_run0 := by decide +kernel

private theorem box36653_1_gram29_run : box36653_1_gram28_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_1_gram29_run0 :=
  box36653_1_gram29_run0_eq

private def box36653_1_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram29_run0 0 0 0 5 (65487321938682) false).map Grid.toRows)
private def box36653_1_gram29_left : Option (Grid 11) := box36653_1_gram29_leftRows.map Grid.ofRows
private theorem box36653_1_gram29_left_eq : splitChild? row36653Orientation.signs box36653_1_gram29_run0 0 0 0 5 (65487321938682) false = box36653_1_gram29_left := by decide +kernel

private def box36653_1_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram29_run0 0 0 0 5 (65487321938682) true).map Grid.toRows)
private def box36653_1_gram29_right : Option (Grid 11) := box36653_1_gram29_rightRows.map Grid.ofRows
private theorem box36653_1_gram29_right_eq : splitChild? row36653Orientation.signs box36653_1_gram29_run0 0 0 0 5 (65487321938682) true = box36653_1_gram29_right := by decide +kernel

private def box36653_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram29_left.bind (run row36653Orientation.signs 8 0xa085a0838053a0525380853053203210a2853180825081502150))).map Grid.toRows)
private def box36653_1_gram30_run0 : Option (Grid 11) := box36653_1_gram30_run0Rows.map Grid.ofRows
private theorem box36653_1_gram30_run0_eq : (box36653_1_gram29_left.bind (run row36653Orientation.signs 8 0xa085a0838053a0525380853053203210a2853180825081502150)) = box36653_1_gram30_run0 := by decide +kernel

private def box36653_1_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram30_run0.bind (run row36653Orientation.signs 5 0xa085a0838053a0525380))).map Grid.toRows)
private def box36653_1_gram30_run8 : Option (Grid 11) := box36653_1_gram30_run8Rows.map Grid.ofRows
private theorem box36653_1_gram30_run8_eq : (box36653_1_gram30_run0.bind (run row36653Orientation.signs 5 0xa085a0838053a0525380)) = box36653_1_gram30_run8 := by decide +kernel

private theorem box36653_1_gram30_run : box36653_1_gram29_left.bind (run row36653Orientation.signs 13 0xa085a0838053a0525380853053203210a2853180825081502150) = box36653_1_gram30_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0xa085a0838053a0525380853053203210a2853180825081502150 box36653_1_gram30_run0_eq (box36653_1_gram30_run8_eq)

def box36653_1_gram30 : Tree 11 := .close 13 0xa085a0838053a0525380853053203210a2853180825081502150
private theorem box36653_1_gram30_checked : box36653_1_gram30.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram29_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram30_run (by decide +kernel)

private def box36653_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram29_right.bind (run row36653Orientation.signs 8 0x53a8a36565323250a68565325380325053203210318081502150))).map Grid.toRows)
private def box36653_1_gram31_run0 : Option (Grid 11) := box36653_1_gram31_run0Rows.map Grid.ofRows
private theorem box36653_1_gram31_run0_eq : (box36653_1_gram29_right.bind (run row36653Orientation.signs 8 0x53a8a36565323250a68565325380325053203210318081502150)) = box36653_1_gram31_run0 := by decide +kernel

private def box36653_1_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram31_run0.bind (run row36653Orientation.signs 5 0x53a8a36565323250a685))).map Grid.toRows)
private def box36653_1_gram31_run8 : Option (Grid 11) := box36653_1_gram31_run8Rows.map Grid.ofRows
private theorem box36653_1_gram31_run8_eq : (box36653_1_gram31_run0.bind (run row36653Orientation.signs 5 0x53a8a36565323250a685)) = box36653_1_gram31_run8 := by decide +kernel

private theorem box36653_1_gram31_run : box36653_1_gram29_right.bind (run row36653Orientation.signs 13 0x53a8a36565323250a68565325380325053203210318081502150) = box36653_1_gram31_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x53a8a36565323250a68565325380325053203210318081502150 box36653_1_gram31_run0_eq (box36653_1_gram31_run8_eq)

def box36653_1_gram31 : Tree 11 := .close 13 0x53a8a36565323250a68565325380325053203210318081502150
private theorem box36653_1_gram31_checked : box36653_1_gram31.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram29_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram31_run (by decide +kernel)

def box36653_1_gram29 : Tree 11 := .split 1 0x53a8 0 5 (65487321938682) box36653_1_gram30 box36653_1_gram31
private theorem box36653_1_gram29_checked : box36653_1_gram29.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram28_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram29_run box36653_1_gram29_left_eq box36653_1_gram29_right_eq box36653_1_gram30_checked box36653_1_gram31_checked

private def box36653_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram28_right.bind (run row36653Orientation.signs 8 0xa054a08354a1a45154a0a450a34040a5a08354a140514380a385a154a05254a154805380531053a8a285a18540515480318082508150))).map Grid.toRows)
private def box36653_1_gram32_run0 : Option (Grid 11) := box36653_1_gram32_run0Rows.map Grid.ofRows
private theorem box36653_1_gram32_run0_eq : (box36653_1_gram28_right.bind (run row36653Orientation.signs 8 0xa054a08354a1a45154a0a450a34040a5a08354a140514380a385a154a05254a154805380531053a8a285a18540515480318082508150)) = box36653_1_gram32_run0 := by decide +kernel

private def box36653_1_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram32_run0.bind (run row36653Orientation.signs 8 0xa054a08354a1a45154a0a450a34040a5a08354a140514380a385a154a05254a1548053805310))).map Grid.toRows)
private def box36653_1_gram32_run8 : Option (Grid 11) := box36653_1_gram32_run8Rows.map Grid.ofRows
private theorem box36653_1_gram32_run8_eq : (box36653_1_gram32_run0.bind (run row36653Orientation.signs 8 0xa054a08354a1a45154a0a450a34040a5a08354a140514380a385a154a05254a1548053805310)) = box36653_1_gram32_run8 := by decide +kernel

private def box36653_1_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram32_run8.bind (run row36653Orientation.signs 8 0xa054a08354a1a45154a0a450a34040a5a08354a14051))).map Grid.toRows)
private def box36653_1_gram32_run16 : Option (Grid 11) := box36653_1_gram32_run16Rows.map Grid.ofRows
private theorem box36653_1_gram32_run16_eq : (box36653_1_gram32_run8.bind (run row36653Orientation.signs 8 0xa054a08354a1a45154a0a450a34040a5a08354a14051)) = box36653_1_gram32_run16 := by decide +kernel

private def box36653_1_gram32_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram32_run16.bind (run row36653Orientation.signs 3 0xa054a08354a1))).map Grid.toRows)
private def box36653_1_gram32_run24 : Option (Grid 11) := box36653_1_gram32_run24Rows.map Grid.ofRows
private theorem box36653_1_gram32_run24_eq : (box36653_1_gram32_run16.bind (run row36653Orientation.signs 3 0xa054a08354a1)) = box36653_1_gram32_run24 := by decide +kernel

private theorem box36653_1_gram32_run : box36653_1_gram28_right.bind (run row36653Orientation.signs 27 0xa054a08354a1a45154a0a450a34040a5a08354a140514380a385a154a05254a154805380531053a8a285a18540515480318082508150) = box36653_1_gram32_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0xa054a08354a1a45154a0a450a34040a5a08354a140514380a385a154a05254a154805380531053a8a285a18540515480318082508150 box36653_1_gram32_run0_eq (run_from_eq row36653Orientation.signs 8 11 0xa054a08354a1a45154a0a450a34040a5a08354a140514380a385a154a05254a1548053805310 box36653_1_gram32_run8_eq (run_from_eq row36653Orientation.signs 8 3 0xa054a08354a1a45154a0a450a34040a5a08354a14051 box36653_1_gram32_run16_eq (box36653_1_gram32_run24_eq)))

def box36653_1_gram32 : Tree 11 := .close 27 0xa054a08354a1a45154a0a450a34040a5a08354a140514380a385a154a05254a154805380531053a8a285a18540515480318082508150
private theorem box36653_1_gram32_checked : box36653_1_gram32.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram28_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram32_run (by decide +kernel)

def box36653_1_gram28 : Tree 11 := .split 0 0x0 5 8 (-39569293513950) box36653_1_gram29 box36653_1_gram32
private theorem box36653_1_gram28_checked : box36653_1_gram28.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram24_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram28_run box36653_1_gram28_left_eq box36653_1_gram28_right_eq box36653_1_gram29_checked box36653_1_gram32_checked

def box36653_1_gram24 : Tree 11 := .split 2 0x31202150 0 8 (39569293513950) box36653_1_gram25 box36653_1_gram28
private theorem box36653_1_gram24_checked : box36653_1_gram24.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram20_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram24_run box36653_1_gram24_left_eq box36653_1_gram24_right_eq box36653_1_gram25_checked box36653_1_gram28_checked

def box36653_1_gram20 : Tree 11 := .split 0 0x0 0 5 (39569293513950) box36653_1_gram21 box36653_1_gram24
private theorem box36653_1_gram20_checked : box36653_1_gram20.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram20_run box36653_1_gram20_left_eq box36653_1_gram20_right_eq box36653_1_gram21_checked box36653_1_gram24_checked

def box36653_1_gram2 : Tree 11 := .split 0 0x0 5 8 (-91405350363414) box36653_1_gram3 box36653_1_gram20
private theorem box36653_1_gram2_checked : box36653_1_gram2.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram2_run box36653_1_gram2_left_eq box36653_1_gram2_right_eq box36653_1_gram3_checked box36653_1_gram20_checked

private theorem box36653_1_gram33_run : box36653_1_gram1_right.bind (run row36653Orientation.signs 0 0x0) = box36653_1_gram1_right :=
  run_from_zero row36653Orientation.signs 0 box36653_1_gram1_right

private def box36653_1_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram1_right 0 0 5 8 (-91405350363414) false).map Grid.toRows)
private def box36653_1_gram33_left : Option (Grid 11) := box36653_1_gram33_leftRows.map Grid.ofRows
private theorem box36653_1_gram33_left_eq : splitChild? row36653Orientation.signs box36653_1_gram1_right 0 0 5 8 (-91405350363414) false = box36653_1_gram33_left := by decide +kernel

private def box36653_1_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram1_right 0 0 5 8 (-91405350363414) true).map Grid.toRows)
private def box36653_1_gram33_right : Option (Grid 11) := box36653_1_gram33_rightRows.map Grid.ofRows
private theorem box36653_1_gram33_right_eq : splitChild? row36653Orientation.signs box36653_1_gram1_right 0 0 5 8 (-91405350363414) true = box36653_1_gram33_right := by decide +kernel

private theorem box36653_1_gram34_run : box36653_1_gram33_left.bind (run row36653Orientation.signs 0 0x0) = box36653_1_gram33_left :=
  run_from_zero row36653Orientation.signs 0 box36653_1_gram33_left

private def box36653_1_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram33_left 0 0 0 5 (39569293513950) false).map Grid.toRows)
private def box36653_1_gram34_left : Option (Grid 11) := box36653_1_gram34_leftRows.map Grid.ofRows
private theorem box36653_1_gram34_left_eq : splitChild? row36653Orientation.signs box36653_1_gram33_left 0 0 0 5 (39569293513950) false = box36653_1_gram34_left := by decide +kernel

private def box36653_1_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram33_left 0 0 0 5 (39569293513950) true).map Grid.toRows)
private def box36653_1_gram34_right : Option (Grid 11) := box36653_1_gram34_rightRows.map Grid.ofRows
private theorem box36653_1_gram34_right_eq : splitChild? row36653Orientation.signs box36653_1_gram33_left 0 0 0 5 (39569293513950) true = box36653_1_gram34_right := by decide +kernel

private def box36653_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram34_left.bind (run row36653Orientation.signs 4 0x4251215050212150))).map Grid.toRows)
private def box36653_1_gram35_run0 : Option (Grid 11) := box36653_1_gram35_run0Rows.map Grid.ofRows
private theorem box36653_1_gram35_run0_eq : (box36653_1_gram34_left.bind (run row36653Orientation.signs 4 0x4251215050212150)) = box36653_1_gram35_run0 := by decide +kernel

private theorem box36653_1_gram35_run : box36653_1_gram34_left.bind (run row36653Orientation.signs 4 0x4251215050212150) = box36653_1_gram35_run0 :=
  box36653_1_gram35_run0_eq

private def box36653_1_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram35_run0 0 0 0 8 (143241407212878) false).map Grid.toRows)
private def box36653_1_gram35_left : Option (Grid 11) := box36653_1_gram35_leftRows.map Grid.ofRows
private theorem box36653_1_gram35_left_eq : splitChild? row36653Orientation.signs box36653_1_gram35_run0 0 0 0 8 (143241407212878) false = box36653_1_gram35_left := by decide +kernel

private def box36653_1_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram35_run0 0 0 0 8 (143241407212878) true).map Grid.toRows)
private def box36653_1_gram35_right : Option (Grid 11) := box36653_1_gram35_rightRows.map Grid.ofRows
private theorem box36653_1_gram35_right_eq : splitChild? row36653Orientation.signs box36653_1_gram35_run0 0 0 0 8 (143241407212878) true = box36653_1_gram35_right := by decide +kernel

private def box36653_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram35_left.bind (run row36653Orientation.signs 4 0x5310a08331808150))).map Grid.toRows)
private def box36653_1_gram36_run0 : Option (Grid 11) := box36653_1_gram36_run0Rows.map Grid.ofRows
private theorem box36653_1_gram36_run0_eq : (box36653_1_gram35_left.bind (run row36653Orientation.signs 4 0x5310a08331808150)) = box36653_1_gram36_run0 := by decide +kernel

private theorem box36653_1_gram36_run : box36653_1_gram35_left.bind (run row36653Orientation.signs 4 0x5310a08331808150) = box36653_1_gram36_run0 :=
  box36653_1_gram36_run0_eq

private def box36653_1_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram36_run0 0 0 5 8 (-143241407212878) false).map Grid.toRows)
private def box36653_1_gram36_left : Option (Grid 11) := box36653_1_gram36_leftRows.map Grid.ofRows
private theorem box36653_1_gram36_left_eq : splitChild? row36653Orientation.signs box36653_1_gram36_run0 0 0 5 8 (-143241407212878) false = box36653_1_gram36_left := by decide +kernel

private def box36653_1_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram36_run0 0 0 5 8 (-143241407212878) true).map Grid.toRows)
private def box36653_1_gram36_right : Option (Grid 11) := box36653_1_gram36_rightRows.map Grid.ofRows
private theorem box36653_1_gram36_right_eq : splitChild? row36653Orientation.signs box36653_1_gram36_run0 0 0 5 8 (-143241407212878) true = box36653_1_gram36_right := by decide +kernel

private def box36653_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram36_left.bind (run row36653Orientation.signs 8 0xa054a083a052a34243805410421040a5a285a0528210321054a88150))).map Grid.toRows)
private def box36653_1_gram37_run0 : Option (Grid 11) := box36653_1_gram37_run0Rows.map Grid.ofRows
private theorem box36653_1_gram37_run0_eq : (box36653_1_gram36_left.bind (run row36653Orientation.signs 8 0xa054a083a052a34243805410421040a5a285a0528210321054a88150)) = box36653_1_gram37_run0 := by decide +kernel

private def box36653_1_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram37_run0.bind (run row36653Orientation.signs 6 0xa054a083a052a34243805410))).map Grid.toRows)
private def box36653_1_gram37_run8 : Option (Grid 11) := box36653_1_gram37_run8Rows.map Grid.ofRows
private theorem box36653_1_gram37_run8_eq : (box36653_1_gram37_run0.bind (run row36653Orientation.signs 6 0xa054a083a052a34243805410)) = box36653_1_gram37_run8 := by decide +kernel

private theorem box36653_1_gram37_run : box36653_1_gram36_left.bind (run row36653Orientation.signs 14 0xa054a083a052a34243805410421040a5a285a0528210321054a88150) = box36653_1_gram37_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0xa054a083a052a34243805410421040a5a285a0528210321054a88150 box36653_1_gram37_run0_eq (box36653_1_gram37_run8_eq)

def box36653_1_gram37 : Tree 11 := .close 14 0xa054a083a052a34243805410421040a5a285a0528210321054a88150
private theorem box36653_1_gram37_checked : box36653_1_gram37.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram36_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram37_run (by decide +kernel)

private def box36653_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram36_right.bind (run row36653Orientation.signs 3 0x853053a85380))).map Grid.toRows)
private def box36653_1_gram38_run0 : Option (Grid 11) := box36653_1_gram38_run0Rows.map Grid.ofRows
private theorem box36653_1_gram38_run0_eq : (box36653_1_gram36_right.bind (run row36653Orientation.signs 3 0x853053a85380)) = box36653_1_gram38_run0 := by decide +kernel

private theorem box36653_1_gram38_run : box36653_1_gram36_right.bind (run row36653Orientation.signs 3 0x853053a85380) = box36653_1_gram38_run0 :=
  box36653_1_gram38_run0_eq

def box36653_1_gram38 : Tree 11 := .close 3 0x853053a85380
private theorem box36653_1_gram38_checked : box36653_1_gram38.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram36_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram38_run (by decide +kernel)

def box36653_1_gram36 : Tree 11 := .split 4 0x5310a08331808150 5 8 (-143241407212878) box36653_1_gram37 box36653_1_gram38
private theorem box36653_1_gram36_checked : box36653_1_gram36.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram35_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram36_run box36653_1_gram36_left_eq box36653_1_gram36_right_eq box36653_1_gram37_checked box36653_1_gram38_checked

private def box36653_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram35_right.bind (run row36653Orientation.signs 8 0x42103210408343803160615253606520531060834083318081508130))).map Grid.toRows)
private def box36653_1_gram39_run0 : Option (Grid 11) := box36653_1_gram39_run0Rows.map Grid.ofRows
private theorem box36653_1_gram39_run0_eq : (box36653_1_gram35_right.bind (run row36653Orientation.signs 8 0x42103210408343803160615253606520531060834083318081508130)) = box36653_1_gram39_run0 := by decide +kernel

private def box36653_1_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram39_run0.bind (run row36653Orientation.signs 6 0x421032104083438031606152))).map Grid.toRows)
private def box36653_1_gram39_run8 : Option (Grid 11) := box36653_1_gram39_run8Rows.map Grid.ofRows
private theorem box36653_1_gram39_run8_eq : (box36653_1_gram39_run0.bind (run row36653Orientation.signs 6 0x421032104083438031606152)) = box36653_1_gram39_run8 := by decide +kernel

private theorem box36653_1_gram39_run : box36653_1_gram35_right.bind (run row36653Orientation.signs 14 0x42103210408343803160615253606520531060834083318081508130) = box36653_1_gram39_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x42103210408343803160615253606520531060834083318081508130 box36653_1_gram39_run0_eq (box36653_1_gram39_run8_eq)

private def box36653_1_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram39_run8 0 0 5 8 (-143241407212878) false).map Grid.toRows)
private def box36653_1_gram39_left : Option (Grid 11) := box36653_1_gram39_leftRows.map Grid.ofRows
private theorem box36653_1_gram39_left_eq : splitChild? row36653Orientation.signs box36653_1_gram39_run8 0 0 5 8 (-143241407212878) false = box36653_1_gram39_left := by decide +kernel

private def box36653_1_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram39_run8 0 0 5 8 (-143241407212878) true).map Grid.toRows)
private def box36653_1_gram39_right : Option (Grid 11) := box36653_1_gram39_rightRows.map Grid.ofRows
private theorem box36653_1_gram39_right_eq : splitChild? row36653Orientation.signs box36653_1_gram39_run8 0 0 5 8 (-143241407212878) true = box36653_1_gram39_right := by decide +kernel

private def box36653_1_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram39_left.bind (run row36653Orientation.signs 8 0x53a8a36153603160a68561526052653065a853a8))).map Grid.toRows)
private def box36653_1_gram40_run0 : Option (Grid 11) := box36653_1_gram40_run0Rows.map Grid.ofRows
private theorem box36653_1_gram40_run0_eq : (box36653_1_gram39_left.bind (run row36653Orientation.signs 8 0x53a8a36153603160a68561526052653065a853a8)) = box36653_1_gram40_run0 := by decide +kernel

private def box36653_1_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram40_run0.bind (run row36653Orientation.signs 2 0x53a8a361))).map Grid.toRows)
private def box36653_1_gram40_run8 : Option (Grid 11) := box36653_1_gram40_run8Rows.map Grid.ofRows
private theorem box36653_1_gram40_run8_eq : (box36653_1_gram40_run0.bind (run row36653Orientation.signs 2 0x53a8a361)) = box36653_1_gram40_run8 := by decide +kernel

private theorem box36653_1_gram40_run : box36653_1_gram39_left.bind (run row36653Orientation.signs 10 0x53a8a36153603160a68561526052653065a853a8) = box36653_1_gram40_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x53a8a36153603160a68561526052653065a853a8 box36653_1_gram40_run0_eq (box36653_1_gram40_run8_eq)

def box36653_1_gram40 : Tree 11 := .close 10 0x53a8a36153603160a68561526052653065a853a8
private theorem box36653_1_gram40_checked : box36653_1_gram40.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram39_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram40_run (by decide +kernel)

private def box36653_1_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram39_right.bind (run row36653Orientation.signs 8 0xa085a08350838053a052a3425380853053a8a28553808250))).map Grid.toRows)
private def box36653_1_gram41_run0 : Option (Grid 11) := box36653_1_gram41_run0Rows.map Grid.ofRows
private theorem box36653_1_gram41_run0_eq : (box36653_1_gram39_right.bind (run row36653Orientation.signs 8 0xa085a08350838053a052a3425380853053a8a28553808250)) = box36653_1_gram41_run0 := by decide +kernel

private def box36653_1_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram41_run0.bind (run row36653Orientation.signs 4 0xa085a08350838053))).map Grid.toRows)
private def box36653_1_gram41_run8 : Option (Grid 11) := box36653_1_gram41_run8Rows.map Grid.ofRows
private theorem box36653_1_gram41_run8_eq : (box36653_1_gram41_run0.bind (run row36653Orientation.signs 4 0xa085a08350838053)) = box36653_1_gram41_run8 := by decide +kernel

private theorem box36653_1_gram41_run : box36653_1_gram39_right.bind (run row36653Orientation.signs 12 0xa085a08350838053a052a3425380853053a8a28553808250) = box36653_1_gram41_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0xa085a08350838053a052a3425380853053a8a28553808250 box36653_1_gram41_run0_eq (box36653_1_gram41_run8_eq)

def box36653_1_gram41 : Tree 11 := .close 12 0xa085a08350838053a052a3425380853053a8a28553808250
private theorem box36653_1_gram41_checked : box36653_1_gram41.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram39_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram41_run (by decide +kernel)

def box36653_1_gram39 : Tree 11 := .split 14 0x42103210408343803160615253606520531060834083318081508130 5 8 (-143241407212878) box36653_1_gram40 box36653_1_gram41
private theorem box36653_1_gram39_checked : box36653_1_gram39.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram35_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram39_run box36653_1_gram39_left_eq box36653_1_gram39_right_eq box36653_1_gram40_checked box36653_1_gram41_checked

def box36653_1_gram35 : Tree 11 := .split 4 0x4251215050212150 0 8 (143241407212878) box36653_1_gram36 box36653_1_gram39
private theorem box36653_1_gram35_checked : box36653_1_gram35.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram34_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram35_run box36653_1_gram35_left_eq box36653_1_gram35_right_eq box36653_1_gram36_checked box36653_1_gram39_checked

private def box36653_1_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram34_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_1_gram42_run0 : Option (Grid 11) := box36653_1_gram42_run0Rows.map Grid.ofRows
private theorem box36653_1_gram42_run0_eq : (box36653_1_gram34_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_1_gram42_run0 := by decide +kernel

private theorem box36653_1_gram42_run : box36653_1_gram34_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_1_gram42_run0 :=
  box36653_1_gram42_run0_eq

private def box36653_1_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram42_run0 0 0 0 8 (143241407212878) false).map Grid.toRows)
private def box36653_1_gram42_left : Option (Grid 11) := box36653_1_gram42_leftRows.map Grid.ofRows
private theorem box36653_1_gram42_left_eq : splitChild? row36653Orientation.signs box36653_1_gram42_run0 0 0 0 8 (143241407212878) false = box36653_1_gram42_left := by decide +kernel

private def box36653_1_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram42_run0 0 0 0 8 (143241407212878) true).map Grid.toRows)
private def box36653_1_gram42_right : Option (Grid 11) := box36653_1_gram42_rightRows.map Grid.ofRows
private theorem box36653_1_gram42_right_eq : splitChild? row36653Orientation.signs box36653_1_gram42_run0 0 0 0 8 (143241407212878) true = box36653_1_gram42_right := by decide +kernel

private def box36653_1_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram42_left.bind (run row36653Orientation.signs 2 0xa0838210))).map Grid.toRows)
private def box36653_1_gram43_run0 : Option (Grid 11) := box36653_1_gram43_run0Rows.map Grid.ofRows
private theorem box36653_1_gram43_run0_eq : (box36653_1_gram42_left.bind (run row36653Orientation.signs 2 0xa0838210)) = box36653_1_gram43_run0 := by decide +kernel

private theorem box36653_1_gram43_run : box36653_1_gram42_left.bind (run row36653Orientation.signs 2 0xa0838210) = box36653_1_gram43_run0 :=
  box36653_1_gram43_run0_eq

private def box36653_1_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram43_run0 0 0 5 8 (-143241407212878) false).map Grid.toRows)
private def box36653_1_gram43_left : Option (Grid 11) := box36653_1_gram43_leftRows.map Grid.ofRows
private theorem box36653_1_gram43_left_eq : splitChild? row36653Orientation.signs box36653_1_gram43_run0 0 0 5 8 (-143241407212878) false = box36653_1_gram43_left := by decide +kernel

private def box36653_1_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram43_run0 0 0 5 8 (-143241407212878) true).map Grid.toRows)
private def box36653_1_gram43_right : Option (Grid 11) := box36653_1_gram43_rightRows.map Grid.ofRows
private theorem box36653_1_gram43_right_eq : splitChild? row36653Orientation.signs box36653_1_gram43_run0 0 0 5 8 (-143241407212878) true = box36653_1_gram43_right := by decide +kernel

private def box36653_1_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram43_left.bind (run row36653Orientation.signs 7 0x5310a28565a854a882a531808150))).map Grid.toRows)
private def box36653_1_gram44_run0 : Option (Grid 11) := box36653_1_gram44_run0Rows.map Grid.ofRows
private theorem box36653_1_gram44_run0_eq : (box36653_1_gram43_left.bind (run row36653Orientation.signs 7 0x5310a28565a854a882a531808150)) = box36653_1_gram44_run0 := by decide +kernel

private theorem box36653_1_gram44_run : box36653_1_gram43_left.bind (run row36653Orientation.signs 7 0x5310a28565a854a882a531808150) = box36653_1_gram44_run0 :=
  box36653_1_gram44_run0_eq

private def box36653_1_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram44_run0 0 0 0 5 (65487321938682) false).map Grid.toRows)
private def box36653_1_gram44_left : Option (Grid 11) := box36653_1_gram44_leftRows.map Grid.ofRows
private theorem box36653_1_gram44_left_eq : splitChild? row36653Orientation.signs box36653_1_gram44_run0 0 0 0 5 (65487321938682) false = box36653_1_gram44_left := by decide +kernel

private def box36653_1_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram44_run0 0 0 0 5 (65487321938682) true).map Grid.toRows)
private def box36653_1_gram44_right : Option (Grid 11) := box36653_1_gram44_rightRows.map Grid.ofRows
private theorem box36653_1_gram44_right_eq : splitChild? row36653Orientation.signs box36653_1_gram44_run0 0 0 0 5 (65487321938682) true = box36653_1_gram44_right := by decide +kernel

private def box36653_1_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram44_left.bind (run row36653Orientation.signs 8 0xa083a342438080a5a254a05454104210321040a5a05240512150))).map Grid.toRows)
private def box36653_1_gram45_run0 : Option (Grid 11) := box36653_1_gram45_run0Rows.map Grid.ofRows
private theorem box36653_1_gram45_run0_eq : (box36653_1_gram44_left.bind (run row36653Orientation.signs 8 0xa083a342438080a5a254a05454104210321040a5a05240512150)) = box36653_1_gram45_run0 := by decide +kernel

private def box36653_1_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram45_run0.bind (run row36653Orientation.signs 5 0xa083a342438080a5a254))).map Grid.toRows)
private def box36653_1_gram45_run8 : Option (Grid 11) := box36653_1_gram45_run8Rows.map Grid.ofRows
private theorem box36653_1_gram45_run8_eq : (box36653_1_gram45_run0.bind (run row36653Orientation.signs 5 0xa083a342438080a5a254)) = box36653_1_gram45_run8 := by decide +kernel

private theorem box36653_1_gram45_run : box36653_1_gram44_left.bind (run row36653Orientation.signs 13 0xa083a342438080a5a254a05454104210321040a5a05240512150) = box36653_1_gram45_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0xa083a342438080a5a254a05454104210321040a5a05240512150 box36653_1_gram45_run0_eq (box36653_1_gram45_run8_eq)

def box36653_1_gram45 : Tree 11 := .close 13 0xa083a342438080a5a254a05454104210321040a5a05240512150
private theorem box36653_1_gram45_checked : box36653_1_gram45.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram44_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram45_run (by decide +kernel)

private def box36653_1_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram44_right.bind (run row36653Orientation.signs 7 0xa054a052a2855360821060522150))).map Grid.toRows)
private def box36653_1_gram46_run0 : Option (Grid 11) := box36653_1_gram46_run0Rows.map Grid.ofRows
private theorem box36653_1_gram46_run0_eq : (box36653_1_gram44_right.bind (run row36653Orientation.signs 7 0xa054a052a2855360821060522150)) = box36653_1_gram46_run0 := by decide +kernel

private theorem box36653_1_gram46_run : box36653_1_gram44_right.bind (run row36653Orientation.signs 7 0xa054a052a2855360821060522150) = box36653_1_gram46_run0 :=
  box36653_1_gram46_run0_eq

private def box36653_1_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram46_run0 0 0 0 8 (117323378788146) false).map Grid.toRows)
private def box36653_1_gram46_left : Option (Grid 11) := box36653_1_gram46_leftRows.map Grid.ofRows
private theorem box36653_1_gram46_left_eq : splitChild? row36653Orientation.signs box36653_1_gram46_run0 0 0 0 8 (117323378788146) false = box36653_1_gram46_left := by decide +kernel

private def box36653_1_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram46_run0 0 0 0 8 (117323378788146) true).map Grid.toRows)
private def box36653_1_gram46_right : Option (Grid 11) := box36653_1_gram46_rightRows.map Grid.ofRows
private theorem box36653_1_gram46_right_eq : splitChild? row36653Orientation.signs box36653_1_gram46_run0 0 0 0 8 (117323378788146) true = box36653_1_gram46_right := by decide +kernel

private def box36653_1_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram46_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_1_gram47_run0 : Option (Grid 11) := box36653_1_gram47_run0Rows.map Grid.ofRows
private theorem box36653_1_gram47_run0_eq : (box36653_1_gram46_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_1_gram47_run0 := by decide +kernel

private theorem box36653_1_gram47_run : box36653_1_gram46_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_1_gram47_run0 :=
  box36653_1_gram47_run0_eq

private def box36653_1_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram47_run0 0 0 5 8 (-169159435637610) false).map Grid.toRows)
private def box36653_1_gram47_left : Option (Grid 11) := box36653_1_gram47_leftRows.map Grid.ofRows
private theorem box36653_1_gram47_left_eq : splitChild? row36653Orientation.signs box36653_1_gram47_run0 0 0 5 8 (-169159435637610) false = box36653_1_gram47_left := by decide +kernel

private def box36653_1_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram47_run0 0 0 5 8 (-169159435637610) true).map Grid.toRows)
private def box36653_1_gram47_right : Option (Grid 11) := box36653_1_gram47_rightRows.map Grid.ofRows
private theorem box36653_1_gram47_right_eq : splitChild? row36653Orientation.signs box36653_1_gram47_run0 0 0 5 8 (-169159435637610) true = box36653_1_gram47_right := by decide +kernel

private def box36653_1_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram47_left.bind (run row36653Orientation.signs 4 0xa083a360a685a085))).map Grid.toRows)
private def box36653_1_gram48_run0 : Option (Grid 11) := box36653_1_gram48_run0Rows.map Grid.ofRows
private theorem box36653_1_gram48_run0_eq : (box36653_1_gram47_left.bind (run row36653Orientation.signs 4 0xa083a360a685a085)) = box36653_1_gram48_run0 := by decide +kernel

private theorem box36653_1_gram48_run : box36653_1_gram47_left.bind (run row36653Orientation.signs 4 0xa083a360a685a085) = box36653_1_gram48_run0 :=
  box36653_1_gram48_run0_eq

def box36653_1_gram48 : Tree 11 := .close 4 0xa083a360a685a085
private theorem box36653_1_gram48_checked : box36653_1_gram48.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram47_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram48_run (by decide +kernel)

private def box36653_1_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram47_right.bind (run row36653Orientation.signs 3 0x50a880a5a085))).map Grid.toRows)
private def box36653_1_gram49_run0 : Option (Grid 11) := box36653_1_gram49_run0Rows.map Grid.ofRows
private theorem box36653_1_gram49_run0_eq : (box36653_1_gram47_right.bind (run row36653Orientation.signs 3 0x50a880a5a085)) = box36653_1_gram49_run0 := by decide +kernel

private theorem box36653_1_gram49_run : box36653_1_gram47_right.bind (run row36653Orientation.signs 3 0x50a880a5a085) = box36653_1_gram49_run0 :=
  box36653_1_gram49_run0_eq

def box36653_1_gram49 : Tree 11 := .close 3 0x50a880a5a085
private theorem box36653_1_gram49_checked : box36653_1_gram49.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram47_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram49_run (by decide +kernel)

def box36653_1_gram47 : Tree 11 := .split 1 0xa083 5 8 (-169159435637610) box36653_1_gram48 box36653_1_gram49
private theorem box36653_1_gram47_checked : box36653_1_gram47.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram46_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram47_run box36653_1_gram47_left_eq box36653_1_gram47_right_eq box36653_1_gram48_checked box36653_1_gram49_checked

private def box36653_1_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram46_right.bind (run row36653Orientation.signs 1 0x4380))).map Grid.toRows)
private def box36653_1_gram50_run0 : Option (Grid 11) := box36653_1_gram50_run0Rows.map Grid.ofRows
private theorem box36653_1_gram50_run0_eq : (box36653_1_gram46_right.bind (run row36653Orientation.signs 1 0x4380)) = box36653_1_gram50_run0 := by decide +kernel

private theorem box36653_1_gram50_run : box36653_1_gram46_right.bind (run row36653Orientation.signs 1 0x4380) = box36653_1_gram50_run0 :=
  box36653_1_gram50_run0_eq

private def box36653_1_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram50_run0 0 0 5 8 (-169159435637610) false).map Grid.toRows)
private def box36653_1_gram50_left : Option (Grid 11) := box36653_1_gram50_leftRows.map Grid.ofRows
private theorem box36653_1_gram50_left_eq : splitChild? row36653Orientation.signs box36653_1_gram50_run0 0 0 5 8 (-169159435637610) false = box36653_1_gram50_left := by decide +kernel

private def box36653_1_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram50_run0 0 0 5 8 (-169159435637610) true).map Grid.toRows)
private def box36653_1_gram50_right : Option (Grid 11) := box36653_1_gram50_rightRows.map Grid.ofRows
private theorem box36653_1_gram50_right_eq : splitChild? row36653Orientation.signs box36653_1_gram50_run0 0 0 5 8 (-169159435637610) true = box36653_1_gram50_right := by decide +kernel

private def box36653_1_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram50_left.bind (run row36653Orientation.signs 8 0xa65365a063a0a3605360a650a63053a8a386a685a054a083605265a854a8a386a685))).map Grid.toRows)
private def box36653_1_gram51_run0 : Option (Grid 11) := box36653_1_gram51_run0Rows.map Grid.ofRows
private theorem box36653_1_gram51_run0_eq : (box36653_1_gram50_left.bind (run row36653Orientation.signs 8 0xa65365a063a0a3605360a650a63053a8a386a685a054a083605265a854a8a386a685)) = box36653_1_gram51_run0 := by decide +kernel

private def box36653_1_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram51_run0.bind (run row36653Orientation.signs 8 0xa65365a063a0a3605360a650a63053a8a386))).map Grid.toRows)
private def box36653_1_gram51_run8 : Option (Grid 11) := box36653_1_gram51_run8Rows.map Grid.ofRows
private theorem box36653_1_gram51_run8_eq : (box36653_1_gram51_run0.bind (run row36653Orientation.signs 8 0xa65365a063a0a3605360a650a63053a8a386)) = box36653_1_gram51_run8 := by decide +kernel

private def box36653_1_gram51_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram51_run8.bind (run row36653Orientation.signs 1 0xa653))).map Grid.toRows)
private def box36653_1_gram51_run16 : Option (Grid 11) := box36653_1_gram51_run16Rows.map Grid.ofRows
private theorem box36653_1_gram51_run16_eq : (box36653_1_gram51_run8.bind (run row36653Orientation.signs 1 0xa653)) = box36653_1_gram51_run16 := by decide +kernel

private theorem box36653_1_gram51_run : box36653_1_gram50_left.bind (run row36653Orientation.signs 17 0xa65365a063a0a3605360a650a63053a8a386a685a054a083605265a854a8a386a685) = box36653_1_gram51_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0xa65365a063a0a3605360a650a63053a8a386a685a054a083605265a854a8a386a685 box36653_1_gram51_run0_eq (run_from_eq row36653Orientation.signs 8 1 0xa65365a063a0a3605360a650a63053a8a386 box36653_1_gram51_run8_eq (box36653_1_gram51_run16_eq))

def box36653_1_gram51 : Tree 11 := .close 17 0xa65365a063a0a3605360a650a63053a8a386a685a054a083605265a854a8a386a685
private theorem box36653_1_gram51_checked : box36653_1_gram51.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram50_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram51_run (by decide +kernel)

private def box36653_1_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram50_right.bind (run row36653Orientation.signs 8 0xa650a6306530a085a054a083605254313150653053a8a386a685538031808150))).map Grid.toRows)
private def box36653_1_gram52_run0 : Option (Grid 11) := box36653_1_gram52_run0Rows.map Grid.ofRows
private theorem box36653_1_gram52_run0_eq : (box36653_1_gram50_right.bind (run row36653Orientation.signs 8 0xa650a6306530a085a054a083605254313150653053a8a386a685538031808150)) = box36653_1_gram52_run0 := by decide +kernel

private def box36653_1_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram52_run0.bind (run row36653Orientation.signs 8 0xa650a6306530a085a054a08360525431))).map Grid.toRows)
private def box36653_1_gram52_run8 : Option (Grid 11) := box36653_1_gram52_run8Rows.map Grid.ofRows
private theorem box36653_1_gram52_run8_eq : (box36653_1_gram52_run0.bind (run row36653Orientation.signs 8 0xa650a6306530a085a054a08360525431)) = box36653_1_gram52_run8 := by decide +kernel

private theorem box36653_1_gram52_run : box36653_1_gram50_right.bind (run row36653Orientation.signs 16 0xa650a6306530a085a054a083605254313150653053a8a386a685538031808150) = box36653_1_gram52_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0xa650a6306530a085a054a083605254313150653053a8a386a685538031808150 box36653_1_gram52_run0_eq (box36653_1_gram52_run8_eq)

def box36653_1_gram52 : Tree 11 := .close 16 0xa650a6306530a085a054a083605254313150653053a8a386a685538031808150
private theorem box36653_1_gram52_checked : box36653_1_gram52.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram50_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram52_run (by decide +kernel)

def box36653_1_gram50 : Tree 11 := .split 1 0x4380 5 8 (-169159435637610) box36653_1_gram51 box36653_1_gram52
private theorem box36653_1_gram50_checked : box36653_1_gram50.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram46_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram50_run box36653_1_gram50_left_eq box36653_1_gram50_right_eq box36653_1_gram51_checked box36653_1_gram52_checked

def box36653_1_gram46 : Tree 11 := .split 7 0xa054a052a2855360821060522150 0 8 (117323378788146) box36653_1_gram47 box36653_1_gram50
private theorem box36653_1_gram46_checked : box36653_1_gram46.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram44_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram46_run box36653_1_gram46_left_eq box36653_1_gram46_right_eq box36653_1_gram47_checked box36653_1_gram50_checked

def box36653_1_gram44 : Tree 11 := .split 7 0x5310a28565a854a882a531808150 0 5 (65487321938682) box36653_1_gram45 box36653_1_gram46
private theorem box36653_1_gram44_checked : box36653_1_gram44.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram43_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram44_run box36653_1_gram44_left_eq box36653_1_gram44_right_eq box36653_1_gram45_checked box36653_1_gram46_checked

private def box36653_1_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram43_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_1_gram53_run0 : Option (Grid 11) := box36653_1_gram53_run0Rows.map Grid.ofRows
private theorem box36653_1_gram53_run0_eq : (box36653_1_gram43_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_1_gram53_run0 := by decide +kernel

private theorem box36653_1_gram53_run : box36653_1_gram43_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_1_gram53_run0 :=
  box36653_1_gram53_run0_eq

private def box36653_1_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram53_run0 0 0 0 5 (65487321938682) false).map Grid.toRows)
private def box36653_1_gram53_left : Option (Grid 11) := box36653_1_gram53_leftRows.map Grid.ofRows
private theorem box36653_1_gram53_left_eq : splitChild? row36653Orientation.signs box36653_1_gram53_run0 0 0 0 5 (65487321938682) false = box36653_1_gram53_left := by decide +kernel

private def box36653_1_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram53_run0 0 0 0 5 (65487321938682) true).map Grid.toRows)
private def box36653_1_gram53_right : Option (Grid 11) := box36653_1_gram53_rightRows.map Grid.ofRows
private theorem box36653_1_gram53_right_eq : splitChild? row36653Orientation.signs box36653_1_gram53_run0 0 0 0 5 (65487321938682) true = box36653_1_gram53_right := by decide +kernel

private def box36653_1_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram53_left.bind (run row36653Orientation.signs 6 0xa052a2858210825081502150))).map Grid.toRows)
private def box36653_1_gram54_run0 : Option (Grid 11) := box36653_1_gram54_run0Rows.map Grid.ofRows
private theorem box36653_1_gram54_run0_eq : (box36653_1_gram53_left.bind (run row36653Orientation.signs 6 0xa052a2858210825081502150)) = box36653_1_gram54_run0 := by decide +kernel

private theorem box36653_1_gram54_run : box36653_1_gram53_left.bind (run row36653Orientation.signs 6 0xa052a2858210825081502150) = box36653_1_gram54_run0 :=
  box36653_1_gram54_run0_eq

private def box36653_1_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram54_run0 0 0 0 8 (117323378788146) false).map Grid.toRows)
private def box36653_1_gram54_left : Option (Grid 11) := box36653_1_gram54_leftRows.map Grid.ofRows
private theorem box36653_1_gram54_left_eq : splitChild? row36653Orientation.signs box36653_1_gram54_run0 0 0 0 8 (117323378788146) false = box36653_1_gram54_left := by decide +kernel

private def box36653_1_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram54_run0 0 0 0 8 (117323378788146) true).map Grid.toRows)
private def box36653_1_gram54_right : Option (Grid 11) := box36653_1_gram54_rightRows.map Grid.ofRows
private theorem box36653_1_gram54_right_eq : splitChild? row36653Orientation.signs box36653_1_gram54_run0 0 0 0 8 (117323378788146) true = box36653_1_gram54_right := by decide +kernel

private def box36653_1_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram54_left.bind (run row36653Orientation.signs 3 0x85a080a5a083))).map Grid.toRows)
private def box36653_1_gram55_run0 : Option (Grid 11) := box36653_1_gram55_run0Rows.map Grid.ofRows
private theorem box36653_1_gram55_run0_eq : (box36653_1_gram54_left.bind (run row36653Orientation.signs 3 0x85a080a5a083)) = box36653_1_gram55_run0 := by decide +kernel

private theorem box36653_1_gram55_run : box36653_1_gram54_left.bind (run row36653Orientation.signs 3 0x85a080a5a083) = box36653_1_gram55_run0 :=
  box36653_1_gram55_run0_eq

def box36653_1_gram55 : Tree 11 := .close 3 0x85a080a5a083
private theorem box36653_1_gram55_checked : box36653_1_gram55.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram54_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram55_run (by decide +kernel)

private def box36653_1_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram54_right.bind (run row36653Orientation.signs 4 0x8053538053103180))).map Grid.toRows)
private def box36653_1_gram56_run0 : Option (Grid 11) := box36653_1_gram56_run0Rows.map Grid.ofRows
private theorem box36653_1_gram56_run0_eq : (box36653_1_gram54_right.bind (run row36653Orientation.signs 4 0x8053538053103180)) = box36653_1_gram56_run0 := by decide +kernel

private theorem box36653_1_gram56_run : box36653_1_gram54_right.bind (run row36653Orientation.signs 4 0x8053538053103180) = box36653_1_gram56_run0 :=
  box36653_1_gram56_run0_eq

def box36653_1_gram56 : Tree 11 := .close 4 0x8053538053103180
private theorem box36653_1_gram56_checked : box36653_1_gram56.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram54_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram56_run (by decide +kernel)

def box36653_1_gram54 : Tree 11 := .split 6 0xa052a2858210825081502150 0 8 (117323378788146) box36653_1_gram55 box36653_1_gram56
private theorem box36653_1_gram54_checked : box36653_1_gram54.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram53_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram54_run box36653_1_gram54_left_eq box36653_1_gram54_right_eq box36653_1_gram55_checked box36653_1_gram56_checked

private theorem box36653_1_gram57_run : box36653_1_gram53_right.bind (run row36653Orientation.signs 0 0x0) = box36653_1_gram53_right :=
  run_from_zero row36653Orientation.signs 0 box36653_1_gram53_right

private def box36653_1_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram53_right 0 0 0 8 (117323378788146) false).map Grid.toRows)
private def box36653_1_gram57_left : Option (Grid 11) := box36653_1_gram57_leftRows.map Grid.ofRows
private theorem box36653_1_gram57_left_eq : splitChild? row36653Orientation.signs box36653_1_gram53_right 0 0 0 8 (117323378788146) false = box36653_1_gram57_left := by decide +kernel

private def box36653_1_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram53_right 0 0 0 8 (117323378788146) true).map Grid.toRows)
private def box36653_1_gram57_right : Option (Grid 11) := box36653_1_gram57_rightRows.map Grid.ofRows
private theorem box36653_1_gram57_right_eq : splitChild? row36653Orientation.signs box36653_1_gram53_right 0 0 0 8 (117323378788146) true = box36653_1_gram57_right := by decide +kernel

private def box36653_1_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram57_left.bind (run row36653Orientation.signs 7 0xa052a28553108210a08331808150))).map Grid.toRows)
private def box36653_1_gram58_run0 : Option (Grid 11) := box36653_1_gram58_run0Rows.map Grid.ofRows
private theorem box36653_1_gram58_run0_eq : (box36653_1_gram57_left.bind (run row36653Orientation.signs 7 0xa052a28553108210a08331808150)) = box36653_1_gram58_run0 := by decide +kernel

private theorem box36653_1_gram58_run : box36653_1_gram57_left.bind (run row36653Orientation.signs 7 0xa052a28553108210a08331808150) = box36653_1_gram58_run0 :=
  box36653_1_gram58_run0_eq

private def box36653_1_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram58_run0 0 0 5 8 (-117323378788146) false).map Grid.toRows)
private def box36653_1_gram58_left : Option (Grid 11) := box36653_1_gram58_leftRows.map Grid.ofRows
private theorem box36653_1_gram58_left_eq : splitChild? row36653Orientation.signs box36653_1_gram58_run0 0 0 5 8 (-117323378788146) false = box36653_1_gram58_left := by decide +kernel

private def box36653_1_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram58_run0 0 0 5 8 (-117323378788146) true).map Grid.toRows)
private def box36653_1_gram58_right : Option (Grid 11) := box36653_1_gram58_rightRows.map Grid.ofRows
private theorem box36653_1_gram58_right_eq : splitChild? row36653Orientation.signs box36653_1_gram58_run0 0 0 5 8 (-117323378788146) true = box36653_1_gram58_right := by decide +kernel

private def box36653_1_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram58_left.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_1_gram59_run0 : Option (Grid 11) := box36653_1_gram59_run0Rows.map Grid.ofRows
private theorem box36653_1_gram59_run0_eq : (box36653_1_gram58_left.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_1_gram59_run0 := by decide +kernel

private theorem box36653_1_gram59_run : box36653_1_gram58_left.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_1_gram59_run0 :=
  box36653_1_gram59_run0_eq

def box36653_1_gram59 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_1_gram59_checked : box36653_1_gram59.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram58_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram59_run (by decide +kernel)

private def box36653_1_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram58_right.bind (run row36653Orientation.signs 2 0x80535380))).map Grid.toRows)
private def box36653_1_gram60_run0 : Option (Grid 11) := box36653_1_gram60_run0Rows.map Grid.ofRows
private theorem box36653_1_gram60_run0_eq : (box36653_1_gram58_right.bind (run row36653Orientation.signs 2 0x80535380)) = box36653_1_gram60_run0 := by decide +kernel

private theorem box36653_1_gram60_run : box36653_1_gram58_right.bind (run row36653Orientation.signs 2 0x80535380) = box36653_1_gram60_run0 :=
  box36653_1_gram60_run0_eq

def box36653_1_gram60 : Tree 11 := .close 2 0x80535380
private theorem box36653_1_gram60_checked : box36653_1_gram60.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram58_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram60_run (by decide +kernel)

def box36653_1_gram58 : Tree 11 := .split 7 0xa052a28553108210a08331808150 5 8 (-117323378788146) box36653_1_gram59 box36653_1_gram60
private theorem box36653_1_gram58_checked : box36653_1_gram58.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram57_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram58_run box36653_1_gram58_left_eq box36653_1_gram58_right_eq box36653_1_gram59_checked box36653_1_gram60_checked

private def box36653_1_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram57_right.bind (run row36653Orientation.signs 2 0x53103180))).map Grid.toRows)
private def box36653_1_gram61_run0 : Option (Grid 11) := box36653_1_gram61_run0Rows.map Grid.ofRows
private theorem box36653_1_gram61_run0_eq : (box36653_1_gram57_right.bind (run row36653Orientation.signs 2 0x53103180)) = box36653_1_gram61_run0 := by decide +kernel

private theorem box36653_1_gram61_run : box36653_1_gram57_right.bind (run row36653Orientation.signs 2 0x53103180) = box36653_1_gram61_run0 :=
  box36653_1_gram61_run0_eq

private def box36653_1_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram61_run0 0 0 5 8 (-117323378788146) false).map Grid.toRows)
private def box36653_1_gram61_left : Option (Grid 11) := box36653_1_gram61_leftRows.map Grid.ofRows
private theorem box36653_1_gram61_left_eq : splitChild? row36653Orientation.signs box36653_1_gram61_run0 0 0 5 8 (-117323378788146) false = box36653_1_gram61_left := by decide +kernel

private def box36653_1_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram61_run0 0 0 5 8 (-117323378788146) true).map Grid.toRows)
private def box36653_1_gram61_right : Option (Grid 11) := box36653_1_gram61_rightRows.map Grid.ofRows
private theorem box36653_1_gram61_right_eq : splitChild? row36653Orientation.signs box36653_1_gram61_run0 0 0 5 8 (-117323378788146) true = box36653_1_gram61_right := by decide +kernel

private def box36653_1_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram61_left.bind (run row36653Orientation.signs 7 0x508380535380531053a831808150))).map Grid.toRows)
private def box36653_1_gram62_run0 : Option (Grid 11) := box36653_1_gram62_run0Rows.map Grid.ofRows
private theorem box36653_1_gram62_run0_eq : (box36653_1_gram61_left.bind (run row36653Orientation.signs 7 0x508380535380531053a831808150)) = box36653_1_gram62_run0 := by decide +kernel

private theorem box36653_1_gram62_run : box36653_1_gram61_left.bind (run row36653Orientation.signs 7 0x508380535380531053a831808150) = box36653_1_gram62_run0 :=
  box36653_1_gram62_run0_eq

def box36653_1_gram62 : Tree 11 := .close 7 0x508380535380531053a831808150
private theorem box36653_1_gram62_checked : box36653_1_gram62.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram61_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram62_run (by decide +kernel)

private def box36653_1_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram61_right.bind (run row36653Orientation.signs 3 0x508380535380))).map Grid.toRows)
private def box36653_1_gram63_run0 : Option (Grid 11) := box36653_1_gram63_run0Rows.map Grid.ofRows
private theorem box36653_1_gram63_run0_eq : (box36653_1_gram61_right.bind (run row36653Orientation.signs 3 0x508380535380)) = box36653_1_gram63_run0 := by decide +kernel

private theorem box36653_1_gram63_run : box36653_1_gram61_right.bind (run row36653Orientation.signs 3 0x508380535380) = box36653_1_gram63_run0 :=
  box36653_1_gram63_run0_eq

def box36653_1_gram63 : Tree 11 := .close 3 0x508380535380
private theorem box36653_1_gram63_checked : box36653_1_gram63.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram61_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram63_run (by decide +kernel)

def box36653_1_gram61 : Tree 11 := .split 2 0x53103180 5 8 (-117323378788146) box36653_1_gram62 box36653_1_gram63
private theorem box36653_1_gram61_checked : box36653_1_gram61.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram57_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram61_run box36653_1_gram61_left_eq box36653_1_gram61_right_eq box36653_1_gram62_checked box36653_1_gram63_checked

def box36653_1_gram57 : Tree 11 := .split 0 0x0 0 8 (117323378788146) box36653_1_gram58 box36653_1_gram61
private theorem box36653_1_gram57_checked : box36653_1_gram57.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram53_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram57_run box36653_1_gram57_left_eq box36653_1_gram57_right_eq box36653_1_gram58_checked box36653_1_gram61_checked

def box36653_1_gram53 : Tree 11 := .split 1 0x53a8 0 5 (65487321938682) box36653_1_gram54 box36653_1_gram57
private theorem box36653_1_gram53_checked : box36653_1_gram53.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram43_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram53_run box36653_1_gram53_left_eq box36653_1_gram53_right_eq box36653_1_gram54_checked box36653_1_gram57_checked

def box36653_1_gram43 : Tree 11 := .split 2 0xa0838210 5 8 (-143241407212878) box36653_1_gram44 box36653_1_gram53
private theorem box36653_1_gram43_checked : box36653_1_gram43.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram42_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram43_run box36653_1_gram43_left_eq box36653_1_gram43_right_eq box36653_1_gram44_checked box36653_1_gram53_checked

private def box36653_1_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram42_right.bind (run row36653Orientation.signs 4 0x8210608340838130))).map Grid.toRows)
private def box36653_1_gram64_run0 : Option (Grid 11) := box36653_1_gram64_run0Rows.map Grid.ofRows
private theorem box36653_1_gram64_run0_eq : (box36653_1_gram42_right.bind (run row36653Orientation.signs 4 0x8210608340838130)) = box36653_1_gram64_run0 := by decide +kernel

private theorem box36653_1_gram64_run : box36653_1_gram42_right.bind (run row36653Orientation.signs 4 0x8210608340838130) = box36653_1_gram64_run0 :=
  box36653_1_gram64_run0_eq

private def box36653_1_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram64_run0 0 0 5 8 (-143241407212878) false).map Grid.toRows)
private def box36653_1_gram64_left : Option (Grid 11) := box36653_1_gram64_leftRows.map Grid.ofRows
private theorem box36653_1_gram64_left_eq : splitChild? row36653Orientation.signs box36653_1_gram64_run0 0 0 5 8 (-143241407212878) false = box36653_1_gram64_left := by decide +kernel

private def box36653_1_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram64_run0 0 0 5 8 (-143241407212878) true).map Grid.toRows)
private def box36653_1_gram64_right : Option (Grid 11) := box36653_1_gram64_rightRows.map Grid.ofRows
private theorem box36653_1_gram64_right_eq : splitChild? row36653Orientation.signs box36653_1_gram64_run0 0 0 5 8 (-143241407212878) true = box36653_1_gram64_right := by decide +kernel

private def box36653_1_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram64_left.bind (run row36653Orientation.signs 7 0xa052a285318065a854a882a581a5))).map Grid.toRows)
private def box36653_1_gram65_run0 : Option (Grid 11) := box36653_1_gram65_run0Rows.map Grid.ofRows
private theorem box36653_1_gram65_run0_eq : (box36653_1_gram64_left.bind (run row36653Orientation.signs 7 0xa052a285318065a854a882a581a5)) = box36653_1_gram65_run0 := by decide +kernel

private theorem box36653_1_gram65_run : box36653_1_gram64_left.bind (run row36653Orientation.signs 7 0xa052a285318065a854a882a581a5) = box36653_1_gram65_run0 :=
  box36653_1_gram65_run0_eq

private def box36653_1_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram65_run0 0 0 0 5 (65487321938682) false).map Grid.toRows)
private def box36653_1_gram65_left : Option (Grid 11) := box36653_1_gram65_leftRows.map Grid.ofRows
private theorem box36653_1_gram65_left_eq : splitChild? row36653Orientation.signs box36653_1_gram65_run0 0 0 0 5 (65487321938682) false = box36653_1_gram65_left := by decide +kernel

private def box36653_1_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram65_run0 0 0 0 5 (65487321938682) true).map Grid.toRows)
private def box36653_1_gram65_right : Option (Grid 11) := box36653_1_gram65_rightRows.map Grid.ofRows
private theorem box36653_1_gram65_right_eq : splitChild? row36653Orientation.signs box36653_1_gram65_run0 0 0 0 5 (65487321938682) true = box36653_1_gram65_right := by decide +kernel

private def box36653_1_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram65_left.bind (run row36653Orientation.signs 8 0xa2858210421032106152a052536021505310))).map Grid.toRows)
private def box36653_1_gram66_run0 : Option (Grid 11) := box36653_1_gram66_run0Rows.map Grid.ofRows
private theorem box36653_1_gram66_run0_eq : (box36653_1_gram65_left.bind (run row36653Orientation.signs 8 0xa2858210421032106152a052536021505310)) = box36653_1_gram66_run0 := by decide +kernel

private def box36653_1_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram66_run0.bind (run row36653Orientation.signs 1 0xa285))).map Grid.toRows)
private def box36653_1_gram66_run8 : Option (Grid 11) := box36653_1_gram66_run8Rows.map Grid.ofRows
private theorem box36653_1_gram66_run8_eq : (box36653_1_gram66_run0.bind (run row36653Orientation.signs 1 0xa285)) = box36653_1_gram66_run8 := by decide +kernel

private theorem box36653_1_gram66_run : box36653_1_gram65_left.bind (run row36653Orientation.signs 9 0xa2858210421032106152a052536021505310) = box36653_1_gram66_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa2858210421032106152a052536021505310 box36653_1_gram66_run0_eq (box36653_1_gram66_run8_eq)

private def box36653_1_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram66_run8 0 0 0 8 (169159435637610) false).map Grid.toRows)
private def box36653_1_gram66_left : Option (Grid 11) := box36653_1_gram66_leftRows.map Grid.ofRows
private theorem box36653_1_gram66_left_eq : splitChild? row36653Orientation.signs box36653_1_gram66_run8 0 0 0 8 (169159435637610) false = box36653_1_gram66_left := by decide +kernel

private def box36653_1_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram66_run8 0 0 0 8 (169159435637610) true).map Grid.toRows)
private def box36653_1_gram66_right : Option (Grid 11) := box36653_1_gram66_rightRows.map Grid.ofRows
private theorem box36653_1_gram66_right_eq : splitChild? row36653Orientation.signs box36653_1_gram66_run8 0 0 0 8 (169159435637610) true = box36653_1_gram66_right := by decide +kernel

private def box36653_1_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram66_left.bind (run row36653Orientation.signs 8 0x6350653053a8a3424380421032104286a285408364314380318081508210))).map Grid.toRows)
private def box36653_1_gram67_run0 : Option (Grid 11) := box36653_1_gram67_run0Rows.map Grid.ofRows
private theorem box36653_1_gram67_run0_eq : (box36653_1_gram66_left.bind (run row36653Orientation.signs 8 0x6350653053a8a3424380421032104286a285408364314380318081508210)) = box36653_1_gram67_run0 := by decide +kernel

private def box36653_1_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram67_run0.bind (run row36653Orientation.signs 7 0x6350653053a8a342438042103210))).map Grid.toRows)
private def box36653_1_gram67_run8 : Option (Grid 11) := box36653_1_gram67_run8Rows.map Grid.ofRows
private theorem box36653_1_gram67_run8_eq : (box36653_1_gram67_run0.bind (run row36653Orientation.signs 7 0x6350653053a8a342438042103210)) = box36653_1_gram67_run8 := by decide +kernel

private theorem box36653_1_gram67_run : box36653_1_gram66_left.bind (run row36653Orientation.signs 15 0x6350653053a8a3424380421032104286a285408364314380318081508210) = box36653_1_gram67_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x6350653053a8a3424380421032104286a285408364314380318081508210 box36653_1_gram67_run0_eq (box36653_1_gram67_run8_eq)

def box36653_1_gram67 : Tree 11 := .close 15 0x6350653053a8a3424380421032104286a285408364314380318081508210
private theorem box36653_1_gram67_checked : box36653_1_gram67.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram66_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram67_run (by decide +kernel)

private def box36653_1_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram66_right.bind (run row36653Orientation.signs 8 0x53a4a35454314380536031606350653053a860a8a68540856184a083a34243816431423165804380318081508130))).map Grid.toRows)
private def box36653_1_gram68_run0 : Option (Grid 11) := box36653_1_gram68_run0Rows.map Grid.ofRows
private theorem box36653_1_gram68_run0_eq : (box36653_1_gram66_right.bind (run row36653Orientation.signs 8 0x53a4a35454314380536031606350653053a860a8a68540856184a083a34243816431423165804380318081508130)) = box36653_1_gram68_run0 := by decide +kernel

private def box36653_1_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram68_run0.bind (run row36653Orientation.signs 8 0x53a4a35454314380536031606350653053a860a8a68540856184a083a342))).map Grid.toRows)
private def box36653_1_gram68_run8 : Option (Grid 11) := box36653_1_gram68_run8Rows.map Grid.ofRows
private theorem box36653_1_gram68_run8_eq : (box36653_1_gram68_run0.bind (run row36653Orientation.signs 8 0x53a4a35454314380536031606350653053a860a8a68540856184a083a342)) = box36653_1_gram68_run8 := by decide +kernel

private def box36653_1_gram68_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram68_run8.bind (run row36653Orientation.signs 7 0x53a4a35454314380536031606350))).map Grid.toRows)
private def box36653_1_gram68_run16 : Option (Grid 11) := box36653_1_gram68_run16Rows.map Grid.ofRows
private theorem box36653_1_gram68_run16_eq : (box36653_1_gram68_run8.bind (run row36653Orientation.signs 7 0x53a4a35454314380536031606350)) = box36653_1_gram68_run16 := by decide +kernel

private theorem box36653_1_gram68_run : box36653_1_gram66_right.bind (run row36653Orientation.signs 23 0x53a4a35454314380536031606350653053a860a8a68540856184a083a34243816431423165804380318081508130) = box36653_1_gram68_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x53a4a35454314380536031606350653053a860a8a68540856184a083a34243816431423165804380318081508130 box36653_1_gram68_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x53a4a35454314380536031606350653053a860a8a68540856184a083a342 box36653_1_gram68_run8_eq (box36653_1_gram68_run16_eq))

def box36653_1_gram68 : Tree 11 := .close 23 0x53a4a35454314380536031606350653053a860a8a68540856184a083a34243816431423165804380318081508130
private theorem box36653_1_gram68_checked : box36653_1_gram68.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram66_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram68_run (by decide +kernel)

def box36653_1_gram66 : Tree 11 := .split 9 0xa2858210421032106152a052536021505310 0 8 (169159435637610) box36653_1_gram67 box36653_1_gram68
private theorem box36653_1_gram66_checked : box36653_1_gram66.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram65_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram66_run box36653_1_gram66_left_eq box36653_1_gram66_right_eq box36653_1_gram67_checked box36653_1_gram68_checked

private def box36653_1_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram65_right.bind (run row36653Orientation.signs 8 0x326053106184a0546152605281502150))).map Grid.toRows)
private def box36653_1_gram69_run0 : Option (Grid 11) := box36653_1_gram69_run0Rows.map Grid.ofRows
private theorem box36653_1_gram69_run0_eq : (box36653_1_gram65_right.bind (run row36653Orientation.signs 8 0x326053106184a0546152605281502150)) = box36653_1_gram69_run0 := by decide +kernel

private theorem box36653_1_gram69_run : box36653_1_gram65_right.bind (run row36653Orientation.signs 8 0x326053106184a0546152605281502150) = box36653_1_gram69_run0 :=
  box36653_1_gram69_run0_eq

private def box36653_1_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram69_run0 0 0 0 8 (169159435637610) false).map Grid.toRows)
private def box36653_1_gram69_left : Option (Grid 11) := box36653_1_gram69_leftRows.map Grid.ofRows
private theorem box36653_1_gram69_left_eq : splitChild? row36653Orientation.signs box36653_1_gram69_run0 0 0 0 8 (169159435637610) false = box36653_1_gram69_left := by decide +kernel

private def box36653_1_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram69_run0 0 0 0 8 (169159435637610) true).map Grid.toRows)
private def box36653_1_gram69_right : Option (Grid 11) := box36653_1_gram69_rightRows.map Grid.ofRows
private theorem box36653_1_gram69_right_eq : splitChild? row36653Orientation.signs box36653_1_gram69_run0 0 0 0 8 (169159435637610) true = box36653_1_gram69_right := by decide +kernel

private def box36653_1_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram69_left.bind (run row36653Orientation.signs 8 0xa643a65043506530541053a840a5a083a342438042104286a685a285408364314380318081508210))).map Grid.toRows)
private def box36653_1_gram70_run0 : Option (Grid 11) := box36653_1_gram70_run0Rows.map Grid.ofRows
private theorem box36653_1_gram70_run0_eq : (box36653_1_gram69_left.bind (run row36653Orientation.signs 8 0xa643a65043506530541053a840a5a083a342438042104286a685a285408364314380318081508210)) = box36653_1_gram70_run0 := by decide +kernel

private def box36653_1_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram70_run0.bind (run row36653Orientation.signs 8 0xa643a65043506530541053a840a5a083a342438042104286))).map Grid.toRows)
private def box36653_1_gram70_run8 : Option (Grid 11) := box36653_1_gram70_run8Rows.map Grid.ofRows
private theorem box36653_1_gram70_run8_eq : (box36653_1_gram70_run0.bind (run row36653Orientation.signs 8 0xa643a65043506530541053a840a5a083a342438042104286)) = box36653_1_gram70_run8 := by decide +kernel

private def box36653_1_gram70_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram70_run8.bind (run row36653Orientation.signs 4 0xa643a65043506530))).map Grid.toRows)
private def box36653_1_gram70_run16 : Option (Grid 11) := box36653_1_gram70_run16Rows.map Grid.ofRows
private theorem box36653_1_gram70_run16_eq : (box36653_1_gram70_run8.bind (run row36653Orientation.signs 4 0xa643a65043506530)) = box36653_1_gram70_run16 := by decide +kernel

private theorem box36653_1_gram70_run : box36653_1_gram69_left.bind (run row36653Orientation.signs 20 0xa643a65043506530541053a840a5a083a342438042104286a685a285408364314380318081508210) = box36653_1_gram70_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0xa643a65043506530541053a840a5a083a342438042104286a685a285408364314380318081508210 box36653_1_gram70_run0_eq (run_from_eq row36653Orientation.signs 8 4 0xa643a65043506530541053a840a5a083a342438042104286 box36653_1_gram70_run8_eq (box36653_1_gram70_run16_eq))

def box36653_1_gram70 : Tree 11 := .close 20 0xa643a65043506530541053a840a5a083a342438042104286a685a285408364314380318081508210
private theorem box36653_1_gram70_checked : box36653_1_gram70.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram69_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram70_run (by decide +kernel)

private def box36653_1_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram69_right.bind (run row36653Orientation.signs 8 0x53a4a3544381543143805360316053a8a384618460524081643165804380318081508130))).map Grid.toRows)
private def box36653_1_gram71_run0 : Option (Grid 11) := box36653_1_gram71_run0Rows.map Grid.ofRows
private theorem box36653_1_gram71_run0_eq : (box36653_1_gram69_right.bind (run row36653Orientation.signs 8 0x53a4a3544381543143805360316053a8a384618460524081643165804380318081508130)) = box36653_1_gram71_run0 := by decide +kernel

private def box36653_1_gram71_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram71_run0.bind (run row36653Orientation.signs 8 0x53a4a3544381543143805360316053a8a3846184))).map Grid.toRows)
private def box36653_1_gram71_run8 : Option (Grid 11) := box36653_1_gram71_run8Rows.map Grid.ofRows
private theorem box36653_1_gram71_run8_eq : (box36653_1_gram71_run0.bind (run row36653Orientation.signs 8 0x53a4a3544381543143805360316053a8a3846184)) = box36653_1_gram71_run8 := by decide +kernel

private def box36653_1_gram71_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram71_run8.bind (run row36653Orientation.signs 2 0x53a4a354))).map Grid.toRows)
private def box36653_1_gram71_run16 : Option (Grid 11) := box36653_1_gram71_run16Rows.map Grid.ofRows
private theorem box36653_1_gram71_run16_eq : (box36653_1_gram71_run8.bind (run row36653Orientation.signs 2 0x53a4a354)) = box36653_1_gram71_run16 := by decide +kernel

private theorem box36653_1_gram71_run : box36653_1_gram69_right.bind (run row36653Orientation.signs 18 0x53a4a3544381543143805360316053a8a384618460524081643165804380318081508130) = box36653_1_gram71_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x53a4a3544381543143805360316053a8a384618460524081643165804380318081508130 box36653_1_gram71_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x53a4a3544381543143805360316053a8a3846184 box36653_1_gram71_run8_eq (box36653_1_gram71_run16_eq))

def box36653_1_gram71 : Tree 11 := .close 18 0x53a4a3544381543143805360316053a8a384618460524081643165804380318081508130
private theorem box36653_1_gram71_checked : box36653_1_gram71.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram69_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram71_run (by decide +kernel)

def box36653_1_gram69 : Tree 11 := .split 8 0x326053106184a0546152605281502150 0 8 (169159435637610) box36653_1_gram70 box36653_1_gram71
private theorem box36653_1_gram69_checked : box36653_1_gram69.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram65_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram69_run box36653_1_gram69_left_eq box36653_1_gram69_right_eq box36653_1_gram70_checked box36653_1_gram71_checked

def box36653_1_gram65 : Tree 11 := .split 7 0xa052a285318065a854a882a581a5 0 5 (65487321938682) box36653_1_gram66 box36653_1_gram69
private theorem box36653_1_gram65_checked : box36653_1_gram65.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram64_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram65_run box36653_1_gram65_left_eq box36653_1_gram65_right_eq box36653_1_gram66_checked box36653_1_gram69_checked

private theorem box36653_1_gram72_run : box36653_1_gram64_right.bind (run row36653Orientation.signs 0 0x0) = box36653_1_gram64_right :=
  run_from_zero row36653Orientation.signs 0 box36653_1_gram64_right

private def box36653_1_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram64_right 0 0 0 5 (65487321938682) false).map Grid.toRows)
private def box36653_1_gram72_left : Option (Grid 11) := box36653_1_gram72_leftRows.map Grid.ofRows
private theorem box36653_1_gram72_left_eq : splitChild? row36653Orientation.signs box36653_1_gram64_right 0 0 0 5 (65487321938682) false = box36653_1_gram72_left := by decide +kernel

private def box36653_1_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram64_right 0 0 0 5 (65487321938682) true).map Grid.toRows)
private def box36653_1_gram72_right : Option (Grid 11) := box36653_1_gram72_rightRows.map Grid.ofRows
private theorem box36653_1_gram72_right_eq : splitChild? row36653Orientation.signs box36653_1_gram64_right 0 0 0 5 (65487321938682) true = box36653_1_gram72_right := by decide +kernel

private def box36653_1_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram72_left.bind (run row36653Orientation.signs 8 0x321031203210312042103210a28531802150))).map Grid.toRows)
private def box36653_1_gram73_run0 : Option (Grid 11) := box36653_1_gram73_run0Rows.map Grid.ofRows
private theorem box36653_1_gram73_run0_eq : (box36653_1_gram72_left.bind (run row36653Orientation.signs 8 0x321031203210312042103210a28531802150)) = box36653_1_gram73_run0 := by decide +kernel

private def box36653_1_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram73_run0.bind (run row36653Orientation.signs 1 0x3210))).map Grid.toRows)
private def box36653_1_gram73_run8 : Option (Grid 11) := box36653_1_gram73_run8Rows.map Grid.ofRows
private theorem box36653_1_gram73_run8_eq : (box36653_1_gram73_run0.bind (run row36653Orientation.signs 1 0x3210)) = box36653_1_gram73_run8 := by decide +kernel

private theorem box36653_1_gram73_run : box36653_1_gram72_left.bind (run row36653Orientation.signs 9 0x321031203210312042103210a28531802150) = box36653_1_gram73_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x321031203210312042103210a28531802150 box36653_1_gram73_run0_eq (box36653_1_gram73_run8_eq)

private def box36653_1_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram73_run8 0 0 0 8 (169159435637610) false).map Grid.toRows)
private def box36653_1_gram73_left : Option (Grid 11) := box36653_1_gram73_leftRows.map Grid.ofRows
private theorem box36653_1_gram73_left_eq : splitChild? row36653Orientation.signs box36653_1_gram73_run8 0 0 0 8 (169159435637610) false = box36653_1_gram73_left := by decide +kernel

private def box36653_1_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram73_run8 0 0 0 8 (169159435637610) true).map Grid.toRows)
private def box36653_1_gram73_right : Option (Grid 11) := box36653_1_gram73_rightRows.map Grid.ofRows
private theorem box36653_1_gram73_right_eq : splitChild? row36653Orientation.signs box36653_1_gram73_run8 0 0 0 8 (169159435637610) true = box36653_1_gram73_right := by decide +kernel

private def box36653_1_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram73_left.bind (run row36653Orientation.signs 8 0x805353805360531053a8a34243803180))).map Grid.toRows)
private def box36653_1_gram74_run0 : Option (Grid 11) := box36653_1_gram74_run0Rows.map Grid.ofRows
private theorem box36653_1_gram74_run0_eq : (box36653_1_gram73_left.bind (run row36653Orientation.signs 8 0x805353805360531053a8a34243803180)) = box36653_1_gram74_run0 := by decide +kernel

private theorem box36653_1_gram74_run : box36653_1_gram73_left.bind (run row36653Orientation.signs 8 0x805353805360531053a8a34243803180) = box36653_1_gram74_run0 :=
  box36653_1_gram74_run0_eq

def box36653_1_gram74 : Tree 11 := .close 8 0x805353805360531053a8a34243803180
private theorem box36653_1_gram74_checked : box36653_1_gram74.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram73_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram74_run (by decide +kernel)

private def box36653_1_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram73_right.bind (run row36653Orientation.signs 8 0x83a5a38553a4a354a34254314380536031505410531053a860834083a3424380318081508130))).map Grid.toRows)
private def box36653_1_gram75_run0 : Option (Grid 11) := box36653_1_gram75_run0Rows.map Grid.ofRows
private theorem box36653_1_gram75_run0_eq : (box36653_1_gram73_right.bind (run row36653Orientation.signs 8 0x83a5a38553a4a354a34254314380536031505410531053a860834083a3424380318081508130)) = box36653_1_gram75_run0 := by decide +kernel

private def box36653_1_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram75_run0.bind (run row36653Orientation.signs 8 0x83a5a38553a4a354a342543143805360315054105310))).map Grid.toRows)
private def box36653_1_gram75_run8 : Option (Grid 11) := box36653_1_gram75_run8Rows.map Grid.ofRows
private theorem box36653_1_gram75_run8_eq : (box36653_1_gram75_run0.bind (run row36653Orientation.signs 8 0x83a5a38553a4a354a342543143805360315054105310)) = box36653_1_gram75_run8 := by decide +kernel

private def box36653_1_gram75_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram75_run8.bind (run row36653Orientation.signs 3 0x83a5a38553a4))).map Grid.toRows)
private def box36653_1_gram75_run16 : Option (Grid 11) := box36653_1_gram75_run16Rows.map Grid.ofRows
private theorem box36653_1_gram75_run16_eq : (box36653_1_gram75_run8.bind (run row36653Orientation.signs 3 0x83a5a38553a4)) = box36653_1_gram75_run16 := by decide +kernel

private theorem box36653_1_gram75_run : box36653_1_gram73_right.bind (run row36653Orientation.signs 19 0x83a5a38553a4a354a34254314380536031505410531053a860834083a3424380318081508130) = box36653_1_gram75_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x83a5a38553a4a354a34254314380536031505410531053a860834083a3424380318081508130 box36653_1_gram75_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x83a5a38553a4a354a342543143805360315054105310 box36653_1_gram75_run8_eq (box36653_1_gram75_run16_eq))

def box36653_1_gram75 : Tree 11 := .close 19 0x83a5a38553a4a354a34254314380536031505410531053a860834083a3424380318081508130
private theorem box36653_1_gram75_checked : box36653_1_gram75.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram73_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram75_run (by decide +kernel)

def box36653_1_gram73 : Tree 11 := .split 9 0x321031203210312042103210a28531802150 0 8 (169159435637610) box36653_1_gram74 box36653_1_gram75
private theorem box36653_1_gram73_checked : box36653_1_gram73.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram72_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram73_run box36653_1_gram73_left_eq box36653_1_gram73_right_eq box36653_1_gram74_checked box36653_1_gram75_checked

private def box36653_1_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram72_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_1_gram76_run0 : Option (Grid 11) := box36653_1_gram76_run0Rows.map Grid.ofRows
private theorem box36653_1_gram76_run0_eq : (box36653_1_gram72_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_1_gram76_run0 := by decide +kernel

private theorem box36653_1_gram76_run : box36653_1_gram72_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_1_gram76_run0 :=
  box36653_1_gram76_run0_eq

private def box36653_1_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram76_run0 0 0 0 8 (169159435637610) false).map Grid.toRows)
private def box36653_1_gram76_left : Option (Grid 11) := box36653_1_gram76_leftRows.map Grid.ofRows
private theorem box36653_1_gram76_left_eq : splitChild? row36653Orientation.signs box36653_1_gram76_run0 0 0 0 8 (169159435637610) false = box36653_1_gram76_left := by decide +kernel

private def box36653_1_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram76_run0 0 0 0 8 (169159435637610) true).map Grid.toRows)
private def box36653_1_gram76_right : Option (Grid 11) := box36653_1_gram76_rightRows.map Grid.ofRows
private theorem box36653_1_gram76_right_eq : splitChild? row36653Orientation.signs box36653_1_gram76_run0 0 0 0 8 (169159435637610) true = box36653_1_gram76_right := by decide +kernel

private def box36653_1_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram76_left.bind (run row36653Orientation.signs 8 0x53605410531053a8a3846582438031808210))).map Grid.toRows)
private def box36653_1_gram77_run0 : Option (Grid 11) := box36653_1_gram77_run0Rows.map Grid.ofRows
private theorem box36653_1_gram77_run0_eq : (box36653_1_gram76_left.bind (run row36653Orientation.signs 8 0x53605410531053a8a3846582438031808210)) = box36653_1_gram77_run0 := by decide +kernel

private def box36653_1_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram77_run0.bind (run row36653Orientation.signs 1 0x5360))).map Grid.toRows)
private def box36653_1_gram77_run8 : Option (Grid 11) := box36653_1_gram77_run8Rows.map Grid.ofRows
private theorem box36653_1_gram77_run8_eq : (box36653_1_gram77_run0.bind (run row36653Orientation.signs 1 0x5360)) = box36653_1_gram77_run8 := by decide +kernel

private theorem box36653_1_gram77_run : box36653_1_gram76_left.bind (run row36653Orientation.signs 9 0x53605410531053a8a3846582438031808210) = box36653_1_gram77_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x53605410531053a8a3846582438031808210 box36653_1_gram77_run0_eq (box36653_1_gram77_run8_eq)

private def box36653_1_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram77_run8 0 0 5 8 (-117323378788146) false).map Grid.toRows)
private def box36653_1_gram77_left : Option (Grid 11) := box36653_1_gram77_leftRows.map Grid.ofRows
private theorem box36653_1_gram77_left_eq : splitChild? row36653Orientation.signs box36653_1_gram77_run8 0 0 5 8 (-117323378788146) false = box36653_1_gram77_left := by decide +kernel

private def box36653_1_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram77_run8 0 0 5 8 (-117323378788146) true).map Grid.toRows)
private def box36653_1_gram77_right : Option (Grid 11) := box36653_1_gram77_rightRows.map Grid.ofRows
private theorem box36653_1_gram77_right_eq : splitChild? row36653Orientation.signs box36653_1_gram77_run8 0 0 5 8 (-117323378788146) true = box36653_1_gram77_right := by decide +kernel

private def box36653_1_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram77_left.bind (run row36653Orientation.signs 8 0x83a5a385a3545431315053a8538031808150))).map Grid.toRows)
private def box36653_1_gram78_run0 : Option (Grid 11) := box36653_1_gram78_run0Rows.map Grid.ofRows
private theorem box36653_1_gram78_run0_eq : (box36653_1_gram77_left.bind (run row36653Orientation.signs 8 0x83a5a385a3545431315053a8538031808150)) = box36653_1_gram78_run0 := by decide +kernel

private def box36653_1_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram78_run0.bind (run row36653Orientation.signs 1 0x83a5))).map Grid.toRows)
private def box36653_1_gram78_run8 : Option (Grid 11) := box36653_1_gram78_run8Rows.map Grid.ofRows
private theorem box36653_1_gram78_run8_eq : (box36653_1_gram78_run0.bind (run row36653Orientation.signs 1 0x83a5)) = box36653_1_gram78_run8 := by decide +kernel

private theorem box36653_1_gram78_run : box36653_1_gram77_left.bind (run row36653Orientation.signs 9 0x83a5a385a3545431315053a8538031808150) = box36653_1_gram78_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x83a5a385a3545431315053a8538031808150 box36653_1_gram78_run0_eq (box36653_1_gram78_run8_eq)

def box36653_1_gram78 : Tree 11 := .close 9 0x83a5a385a3545431315053a8538031808150
private theorem box36653_1_gram78_checked : box36653_1_gram78.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram77_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram78_run (by decide +kernel)

private def box36653_1_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram77_right.bind (run row36653Orientation.signs 3 0x53a8a3855380))).map Grid.toRows)
private def box36653_1_gram79_run0 : Option (Grid 11) := box36653_1_gram79_run0Rows.map Grid.ofRows
private theorem box36653_1_gram79_run0_eq : (box36653_1_gram77_right.bind (run row36653Orientation.signs 3 0x53a8a3855380)) = box36653_1_gram79_run0 := by decide +kernel

private theorem box36653_1_gram79_run : box36653_1_gram77_right.bind (run row36653Orientation.signs 3 0x53a8a3855380) = box36653_1_gram79_run0 :=
  box36653_1_gram79_run0_eq

def box36653_1_gram79 : Tree 11 := .close 3 0x53a8a3855380
private theorem box36653_1_gram79_checked : box36653_1_gram79.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram77_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram79_run (by decide +kernel)

def box36653_1_gram77 : Tree 11 := .split 9 0x53605410531053a8a3846582438031808210 5 8 (-117323378788146) box36653_1_gram78 box36653_1_gram79
private theorem box36653_1_gram77_checked : box36653_1_gram77.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram76_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram77_run box36653_1_gram77_left_eq box36653_1_gram77_right_eq box36653_1_gram78_checked box36653_1_gram79_checked

private def box36653_1_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram76_right.bind (run row36653Orientation.signs 8 0x5032325053a832a8a3424380536032605310821042104286a285608340834380318081308210))).map Grid.toRows)
private def box36653_1_gram80_run0 : Option (Grid 11) := box36653_1_gram80_run0Rows.map Grid.ofRows
private theorem box36653_1_gram80_run0_eq : (box36653_1_gram76_right.bind (run row36653Orientation.signs 8 0x5032325053a832a8a3424380536032605310821042104286a285608340834380318081308210)) = box36653_1_gram80_run0 := by decide +kernel

private def box36653_1_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram80_run0.bind (run row36653Orientation.signs 8 0x5032325053a832a8a342438053603260531082104210))).map Grid.toRows)
private def box36653_1_gram80_run8 : Option (Grid 11) := box36653_1_gram80_run8Rows.map Grid.ofRows
private theorem box36653_1_gram80_run8_eq : (box36653_1_gram80_run0.bind (run row36653Orientation.signs 8 0x5032325053a832a8a342438053603260531082104210)) = box36653_1_gram80_run8 := by decide +kernel

private def box36653_1_gram80_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram80_run8.bind (run row36653Orientation.signs 3 0x5032325053a8))).map Grid.toRows)
private def box36653_1_gram80_run16 : Option (Grid 11) := box36653_1_gram80_run16Rows.map Grid.ofRows
private theorem box36653_1_gram80_run16_eq : (box36653_1_gram80_run8.bind (run row36653Orientation.signs 3 0x5032325053a8)) = box36653_1_gram80_run16 := by decide +kernel

private theorem box36653_1_gram80_run : box36653_1_gram76_right.bind (run row36653Orientation.signs 19 0x5032325053a832a8a3424380536032605310821042104286a285608340834380318081308210) = box36653_1_gram80_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x5032325053a832a8a3424380536032605310821042104286a285608340834380318081308210 box36653_1_gram80_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x5032325053a832a8a342438053603260531082104210 box36653_1_gram80_run8_eq (box36653_1_gram80_run16_eq))

def box36653_1_gram80 : Tree 11 := .close 19 0x5032325053a832a8a3424380536032605310821042104286a285608340834380318081308210
private theorem box36653_1_gram80_checked : box36653_1_gram80.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram76_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram80_run (by decide +kernel)

def box36653_1_gram76 : Tree 11 := .split 1 0x2150 0 8 (169159435637610) box36653_1_gram77 box36653_1_gram80
private theorem box36653_1_gram76_checked : box36653_1_gram76.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram72_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram76_run box36653_1_gram76_left_eq box36653_1_gram76_right_eq box36653_1_gram77_checked box36653_1_gram80_checked

def box36653_1_gram72 : Tree 11 := .split 0 0x0 0 5 (65487321938682) box36653_1_gram73 box36653_1_gram76
private theorem box36653_1_gram72_checked : box36653_1_gram72.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram64_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram72_run box36653_1_gram72_left_eq box36653_1_gram72_right_eq box36653_1_gram73_checked box36653_1_gram76_checked

def box36653_1_gram64 : Tree 11 := .split 4 0x8210608340838130 5 8 (-143241407212878) box36653_1_gram65 box36653_1_gram72
private theorem box36653_1_gram64_checked : box36653_1_gram64.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram42_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram64_run box36653_1_gram64_left_eq box36653_1_gram64_right_eq box36653_1_gram65_checked box36653_1_gram72_checked

def box36653_1_gram42 : Tree 11 := .split 1 0x2150 0 8 (143241407212878) box36653_1_gram43 box36653_1_gram64
private theorem box36653_1_gram42_checked : box36653_1_gram42.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram34_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram42_run box36653_1_gram42_left_eq box36653_1_gram42_right_eq box36653_1_gram43_checked box36653_1_gram64_checked

def box36653_1_gram34 : Tree 11 := .split 0 0x0 0 5 (39569293513950) box36653_1_gram35 box36653_1_gram42
private theorem box36653_1_gram34_checked : box36653_1_gram34.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram33_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram34_run box36653_1_gram34_left_eq box36653_1_gram34_right_eq box36653_1_gram35_checked box36653_1_gram42_checked

private def box36653_1_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram33_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_1_gram81_run0 : Option (Grid 11) := box36653_1_gram81_run0Rows.map Grid.ofRows
private theorem box36653_1_gram81_run0_eq : (box36653_1_gram33_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_1_gram81_run0 := by decide +kernel

private theorem box36653_1_gram81_run : box36653_1_gram33_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_1_gram81_run0 :=
  box36653_1_gram81_run0_eq

private def box36653_1_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram81_run0 0 0 0 5 (39569293513950) false).map Grid.toRows)
private def box36653_1_gram81_left : Option (Grid 11) := box36653_1_gram81_leftRows.map Grid.ofRows
private theorem box36653_1_gram81_left_eq : splitChild? row36653Orientation.signs box36653_1_gram81_run0 0 0 0 5 (39569293513950) false = box36653_1_gram81_left := by decide +kernel

private def box36653_1_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram81_run0 0 0 0 5 (39569293513950) true).map Grid.toRows)
private def box36653_1_gram81_right : Option (Grid 11) := box36653_1_gram81_rightRows.map Grid.ofRows
private theorem box36653_1_gram81_right_eq : splitChild? row36653Orientation.signs box36653_1_gram81_run0 0 0 0 5 (39569293513950) true = box36653_1_gram81_right := by decide +kernel

private def box36653_1_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram81_left.bind (run row36653Orientation.signs 7 0x5320321050212150312050212150))).map Grid.toRows)
private def box36653_1_gram82_run0 : Option (Grid 11) := box36653_1_gram82_run0Rows.map Grid.ofRows
private theorem box36653_1_gram82_run0_eq : (box36653_1_gram81_left.bind (run row36653Orientation.signs 7 0x5320321050212150312050212150)) = box36653_1_gram82_run0 := by decide +kernel

private theorem box36653_1_gram82_run : box36653_1_gram81_left.bind (run row36653Orientation.signs 7 0x5320321050212150312050212150) = box36653_1_gram82_run0 :=
  box36653_1_gram82_run0_eq

private def box36653_1_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram82_run0 0 0 0 8 (143241407212878) false).map Grid.toRows)
private def box36653_1_gram82_left : Option (Grid 11) := box36653_1_gram82_leftRows.map Grid.ofRows
private theorem box36653_1_gram82_left_eq : splitChild? row36653Orientation.signs box36653_1_gram82_run0 0 0 0 8 (143241407212878) false = box36653_1_gram82_left := by decide +kernel

private def box36653_1_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram82_run0 0 0 0 8 (143241407212878) true).map Grid.toRows)
private def box36653_1_gram82_right : Option (Grid 11) := box36653_1_gram82_rightRows.map Grid.ofRows
private theorem box36653_1_gram82_right_eq : splitChild? row36653Orientation.signs box36653_1_gram82_run0 0 0 0 8 (143241407212878) true = box36653_1_gram82_right := by decide +kernel

private def box36653_1_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram82_left.bind (run row36653Orientation.signs 8 0x805440838053405154804350853053a840515480853040515380))).map Grid.toRows)
private def box36653_1_gram83_run0 : Option (Grid 11) := box36653_1_gram83_run0Rows.map Grid.ofRows
private theorem box36653_1_gram83_run0_eq : (box36653_1_gram82_left.bind (run row36653Orientation.signs 8 0x805440838053405154804350853053a840515480853040515380)) = box36653_1_gram83_run0 := by decide +kernel

private def box36653_1_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram83_run0.bind (run row36653Orientation.signs 5 0x80544083805340515480))).map Grid.toRows)
private def box36653_1_gram83_run8 : Option (Grid 11) := box36653_1_gram83_run8Rows.map Grid.ofRows
private theorem box36653_1_gram83_run8_eq : (box36653_1_gram83_run0.bind (run row36653Orientation.signs 5 0x80544083805340515480)) = box36653_1_gram83_run8 := by decide +kernel

private theorem box36653_1_gram83_run : box36653_1_gram82_left.bind (run row36653Orientation.signs 13 0x805440838053405154804350853053a840515480853040515380) = box36653_1_gram83_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x805440838053405154804350853053a840515480853040515380 box36653_1_gram83_run0_eq (box36653_1_gram83_run8_eq)

def box36653_1_gram83 : Tree 11 := .close 13 0x805440838053405154804350853053a840515480853040515380
private theorem box36653_1_gram83_checked : box36653_1_gram83.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram82_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram83_run (by decide +kernel)

private def box36653_1_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram82_right.bind (run row36653Orientation.signs 8 0x40854083805354824382805242515480438082508530541040835380))).map Grid.toRows)
private def box36653_1_gram84_run0 : Option (Grid 11) := box36653_1_gram84_run0Rows.map Grid.ofRows
private theorem box36653_1_gram84_run0_eq : (box36653_1_gram82_right.bind (run row36653Orientation.signs 8 0x40854083805354824382805242515480438082508530541040835380)) = box36653_1_gram84_run0 := by decide +kernel

private def box36653_1_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram84_run0.bind (run row36653Orientation.signs 6 0x408540838053548243828052))).map Grid.toRows)
private def box36653_1_gram84_run8 : Option (Grid 11) := box36653_1_gram84_run8Rows.map Grid.ofRows
private theorem box36653_1_gram84_run8_eq : (box36653_1_gram84_run0.bind (run row36653Orientation.signs 6 0x408540838053548243828052)) = box36653_1_gram84_run8 := by decide +kernel

private theorem box36653_1_gram84_run : box36653_1_gram82_right.bind (run row36653Orientation.signs 14 0x40854083805354824382805242515480438082508530541040835380) = box36653_1_gram84_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x40854083805354824382805242515480438082508530541040835380 box36653_1_gram84_run0_eq (box36653_1_gram84_run8_eq)

def box36653_1_gram84 : Tree 11 := .close 14 0x40854083805354824382805242515480438082508530541040835380
private theorem box36653_1_gram84_checked : box36653_1_gram84.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram82_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram84_run (by decide +kernel)

def box36653_1_gram82 : Tree 11 := .split 7 0x5320321050212150312050212150 0 8 (143241407212878) box36653_1_gram83 box36653_1_gram84
private theorem box36653_1_gram82_checked : box36653_1_gram82.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram81_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram82_run box36653_1_gram82_left_eq box36653_1_gram82_right_eq box36653_1_gram83_checked box36653_1_gram84_checked

private def box36653_1_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram81_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_1_gram85_run0 : Option (Grid 11) := box36653_1_gram85_run0Rows.map Grid.ofRows
private theorem box36653_1_gram85_run0_eq : (box36653_1_gram81_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_1_gram85_run0 := by decide +kernel

private theorem box36653_1_gram85_run : box36653_1_gram81_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_1_gram85_run0 :=
  box36653_1_gram85_run0_eq

private def box36653_1_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram85_run0 0 0 0 8 (143241407212878) false).map Grid.toRows)
private def box36653_1_gram85_left : Option (Grid 11) := box36653_1_gram85_leftRows.map Grid.ofRows
private theorem box36653_1_gram85_left_eq : splitChild? row36653Orientation.signs box36653_1_gram85_run0 0 0 0 8 (143241407212878) false = box36653_1_gram85_left := by decide +kernel

private def box36653_1_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram85_run0 0 0 0 8 (143241407212878) true).map Grid.toRows)
private def box36653_1_gram85_right : Option (Grid 11) := box36653_1_gram85_rightRows.map Grid.ofRows
private theorem box36653_1_gram85_right_eq : splitChild? row36653Orientation.signs box36653_1_gram85_run0 0 0 0 8 (143241407212878) true = box36653_1_gram85_right := by decide +kernel

private def box36653_1_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram85_left.bind (run row36653Orientation.signs 3 0x5310a0833180))).map Grid.toRows)
private def box36653_1_gram86_run0 : Option (Grid 11) := box36653_1_gram86_run0Rows.map Grid.ofRows
private theorem box36653_1_gram86_run0_eq : (box36653_1_gram85_left.bind (run row36653Orientation.signs 3 0x5310a0833180)) = box36653_1_gram86_run0 := by decide +kernel

private theorem box36653_1_gram86_run : box36653_1_gram85_left.bind (run row36653Orientation.signs 3 0x5310a0833180) = box36653_1_gram86_run0 :=
  box36653_1_gram86_run0_eq

private def box36653_1_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram86_run0 0 0 5 8 (-39569293513950) false).map Grid.toRows)
private def box36653_1_gram86_left : Option (Grid 11) := box36653_1_gram86_leftRows.map Grid.ofRows
private theorem box36653_1_gram86_left_eq : splitChild? row36653Orientation.signs box36653_1_gram86_run0 0 0 5 8 (-39569293513950) false = box36653_1_gram86_left := by decide +kernel

private def box36653_1_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram86_run0 0 0 5 8 (-39569293513950) true).map Grid.toRows)
private def box36653_1_gram86_right : Option (Grid 11) := box36653_1_gram86_rightRows.map Grid.ofRows
private theorem box36653_1_gram86_right_eq : splitChild? row36653Orientation.signs box36653_1_gram86_run0 0 0 5 8 (-39569293513950) true = box36653_1_gram86_right := by decide +kernel

private def box36653_1_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram86_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_1_gram87_run0 : Option (Grid 11) := box36653_1_gram87_run0Rows.map Grid.ofRows
private theorem box36653_1_gram87_run0_eq : (box36653_1_gram86_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_1_gram87_run0 := by decide +kernel

private theorem box36653_1_gram87_run : box36653_1_gram86_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_1_gram87_run0 :=
  box36653_1_gram87_run0_eq

private def box36653_1_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram87_run0 0 0 0 5 (65487321938682) false).map Grid.toRows)
private def box36653_1_gram87_left : Option (Grid 11) := box36653_1_gram87_leftRows.map Grid.ofRows
private theorem box36653_1_gram87_left_eq : splitChild? row36653Orientation.signs box36653_1_gram87_run0 0 0 0 5 (65487321938682) false = box36653_1_gram87_left := by decide +kernel

private def box36653_1_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram87_run0 0 0 0 5 (65487321938682) true).map Grid.toRows)
private def box36653_1_gram87_right : Option (Grid 11) := box36653_1_gram87_rightRows.map Grid.ofRows
private theorem box36653_1_gram87_right_eq : splitChild? row36653Orientation.signs box36653_1_gram87_run0 0 0 0 5 (65487321938682) true = box36653_1_gram87_right := by decide +kernel

private def box36653_1_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram87_left.bind (run row36653Orientation.signs 8 0x85305320321053a850838053215085305310))).map Grid.toRows)
private def box36653_1_gram88_run0 : Option (Grid 11) := box36653_1_gram88_run0Rows.map Grid.ofRows
private theorem box36653_1_gram88_run0_eq : (box36653_1_gram87_left.bind (run row36653Orientation.signs 8 0x85305320321053a850838053215085305310)) = box36653_1_gram88_run0 := by decide +kernel

private def box36653_1_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram88_run0.bind (run row36653Orientation.signs 1 0x8530))).map Grid.toRows)
private def box36653_1_gram88_run8 : Option (Grid 11) := box36653_1_gram88_run8Rows.map Grid.ofRows
private theorem box36653_1_gram88_run8_eq : (box36653_1_gram88_run0.bind (run row36653Orientation.signs 1 0x8530)) = box36653_1_gram88_run8 := by decide +kernel

private theorem box36653_1_gram88_run : box36653_1_gram87_left.bind (run row36653Orientation.signs 9 0x85305320321053a850838053215085305310) = box36653_1_gram88_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x85305320321053a850838053215085305310 box36653_1_gram88_run0_eq (box36653_1_gram88_run8_eq)

def box36653_1_gram88 : Tree 11 := .close 9 0x85305320321053a850838053215085305310
private theorem box36653_1_gram88_checked : box36653_1_gram88.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram87_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram88_run (by decide +kernel)

private theorem box36653_1_gram89_run : box36653_1_gram87_right.bind (run row36653Orientation.signs 0 0x0) = box36653_1_gram87_right :=
  run_from_zero row36653Orientation.signs 0 box36653_1_gram87_right

private def box36653_1_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram87_right 0 0 0 8 (117323378788146) false).map Grid.toRows)
private def box36653_1_gram89_left : Option (Grid 11) := box36653_1_gram89_leftRows.map Grid.ofRows
private theorem box36653_1_gram89_left_eq : splitChild? row36653Orientation.signs box36653_1_gram87_right 0 0 0 8 (117323378788146) false = box36653_1_gram89_left := by decide +kernel

private def box36653_1_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram87_right 0 0 0 8 (117323378788146) true).map Grid.toRows)
private def box36653_1_gram89_right : Option (Grid 11) := box36653_1_gram89_rightRows.map Grid.ofRows
private theorem box36653_1_gram89_right_eq : splitChild? row36653Orientation.signs box36653_1_gram87_right 0 0 0 8 (117323378788146) true = box36653_1_gram89_right := by decide +kernel

private def box36653_1_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram89_left.bind (run row36653Orientation.signs 4 0x8053538053103180))).map Grid.toRows)
private def box36653_1_gram90_run0 : Option (Grid 11) := box36653_1_gram90_run0Rows.map Grid.ofRows
private theorem box36653_1_gram90_run0_eq : (box36653_1_gram89_left.bind (run row36653Orientation.signs 4 0x8053538053103180)) = box36653_1_gram90_run0 := by decide +kernel

private theorem box36653_1_gram90_run : box36653_1_gram89_left.bind (run row36653Orientation.signs 4 0x8053538053103180) = box36653_1_gram90_run0 :=
  box36653_1_gram90_run0_eq

def box36653_1_gram90 : Tree 11 := .close 4 0x8053538053103180
private theorem box36653_1_gram90_checked : box36653_1_gram90.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram89_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram90_run (by decide +kernel)

private def box36653_1_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram89_right.bind (run row36653Orientation.signs 4 0x8053538053103180))).map Grid.toRows)
private def box36653_1_gram91_run0 : Option (Grid 11) := box36653_1_gram91_run0Rows.map Grid.ofRows
private theorem box36653_1_gram91_run0_eq : (box36653_1_gram89_right.bind (run row36653Orientation.signs 4 0x8053538053103180)) = box36653_1_gram91_run0 := by decide +kernel

private theorem box36653_1_gram91_run : box36653_1_gram89_right.bind (run row36653Orientation.signs 4 0x8053538053103180) = box36653_1_gram91_run0 :=
  box36653_1_gram91_run0_eq

def box36653_1_gram91 : Tree 11 := .close 4 0x8053538053103180
private theorem box36653_1_gram91_checked : box36653_1_gram91.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram89_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram91_run (by decide +kernel)

def box36653_1_gram89 : Tree 11 := .split 0 0x0 0 8 (117323378788146) box36653_1_gram90 box36653_1_gram91
private theorem box36653_1_gram89_checked : box36653_1_gram89.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram87_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram89_run box36653_1_gram89_left_eq box36653_1_gram89_right_eq box36653_1_gram90_checked box36653_1_gram91_checked

def box36653_1_gram87 : Tree 11 := .split 1 0x53a8 0 5 (65487321938682) box36653_1_gram88 box36653_1_gram89
private theorem box36653_1_gram87_checked : box36653_1_gram87.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram86_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram87_run box36653_1_gram87_left_eq box36653_1_gram87_right_eq box36653_1_gram88_checked box36653_1_gram89_checked

private def box36653_1_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram86_right.bind (run row36653Orientation.signs 8 0xa05454a1a45154a0a450a083405154a0a340a083a340a384405143805083a0524051548053a8a28540515480))).map Grid.toRows)
private def box36653_1_gram92_run0 : Option (Grid 11) := box36653_1_gram92_run0Rows.map Grid.ofRows
private theorem box36653_1_gram92_run0_eq : (box36653_1_gram86_right.bind (run row36653Orientation.signs 8 0xa05454a1a45154a0a450a083405154a0a340a083a340a384405143805083a0524051548053a8a28540515480)) = box36653_1_gram92_run0 := by decide +kernel

private def box36653_1_gram92_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram92_run0.bind (run row36653Orientation.signs 8 0xa05454a1a45154a0a450a083405154a0a340a083a340a38440514380))).map Grid.toRows)
private def box36653_1_gram92_run8 : Option (Grid 11) := box36653_1_gram92_run8Rows.map Grid.ofRows
private theorem box36653_1_gram92_run8_eq : (box36653_1_gram92_run0.bind (run row36653Orientation.signs 8 0xa05454a1a45154a0a450a083405154a0a340a083a340a38440514380)) = box36653_1_gram92_run8 := by decide +kernel

private def box36653_1_gram92_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram92_run8.bind (run row36653Orientation.signs 6 0xa05454a1a45154a0a450a083))).map Grid.toRows)
private def box36653_1_gram92_run16 : Option (Grid 11) := box36653_1_gram92_run16Rows.map Grid.ofRows
private theorem box36653_1_gram92_run16_eq : (box36653_1_gram92_run8.bind (run row36653Orientation.signs 6 0xa05454a1a45154a0a450a083)) = box36653_1_gram92_run16 := by decide +kernel

private theorem box36653_1_gram92_run : box36653_1_gram86_right.bind (run row36653Orientation.signs 22 0xa05454a1a45154a0a450a083405154a0a340a083a340a384405143805083a0524051548053a8a28540515480) = box36653_1_gram92_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0xa05454a1a45154a0a450a083405154a0a340a083a340a384405143805083a0524051548053a8a28540515480 box36653_1_gram92_run0_eq (run_from_eq row36653Orientation.signs 8 6 0xa05454a1a45154a0a450a083405154a0a340a083a340a38440514380 box36653_1_gram92_run8_eq (box36653_1_gram92_run16_eq))

def box36653_1_gram92 : Tree 11 := .close 22 0xa05454a1a45154a0a450a083405154a0a340a083a340a384405143805083a0524051548053a8a28540515480
private theorem box36653_1_gram92_checked : box36653_1_gram92.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram86_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram92_run (by decide +kernel)

def box36653_1_gram86 : Tree 11 := .split 3 0x5310a0833180 5 8 (-39569293513950) box36653_1_gram87 box36653_1_gram92
private theorem box36653_1_gram86_checked : box36653_1_gram86.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram85_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram86_run box36653_1_gram86_left_eq box36653_1_gram86_right_eq box36653_1_gram87_checked box36653_1_gram92_checked

private def box36653_1_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram85_right.bind (run row36653Orientation.signs 3 0x408331808130))).map Grid.toRows)
private def box36653_1_gram93_run0 : Option (Grid 11) := box36653_1_gram93_run0Rows.map Grid.ofRows
private theorem box36653_1_gram93_run0_eq : (box36653_1_gram85_right.bind (run row36653Orientation.signs 3 0x408331808130)) = box36653_1_gram93_run0 := by decide +kernel

private theorem box36653_1_gram93_run : box36653_1_gram85_right.bind (run row36653Orientation.signs 3 0x408331808130) = box36653_1_gram93_run0 :=
  box36653_1_gram93_run0_eq

private def box36653_1_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram93_run0 0 0 5 8 (-39569293513950) false).map Grid.toRows)
private def box36653_1_gram93_left : Option (Grid 11) := box36653_1_gram93_leftRows.map Grid.ofRows
private theorem box36653_1_gram93_left_eq : splitChild? row36653Orientation.signs box36653_1_gram93_run0 0 0 5 8 (-39569293513950) false = box36653_1_gram93_left := by decide +kernel

private def box36653_1_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram93_run0 0 0 5 8 (-39569293513950) true).map Grid.toRows)
private def box36653_1_gram93_right : Option (Grid 11) := box36653_1_gram93_rightRows.map Grid.ofRows
private theorem box36653_1_gram93_right_eq : splitChild? row36653Orientation.signs box36653_1_gram93_run0 0 0 5 8 (-39569293513950) true = box36653_1_gram93_right := by decide +kernel

private def box36653_1_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram93_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_1_gram94_run0 : Option (Grid 11) := box36653_1_gram94_run0Rows.map Grid.ofRows
private theorem box36653_1_gram94_run0_eq : (box36653_1_gram93_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_1_gram94_run0 := by decide +kernel

private theorem box36653_1_gram94_run : box36653_1_gram93_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_1_gram94_run0 :=
  box36653_1_gram94_run0_eq

private def box36653_1_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram94_run0 0 0 0 5 (65487321938682) false).map Grid.toRows)
private def box36653_1_gram94_left : Option (Grid 11) := box36653_1_gram94_leftRows.map Grid.ofRows
private theorem box36653_1_gram94_left_eq : splitChild? row36653Orientation.signs box36653_1_gram94_run0 0 0 0 5 (65487321938682) false = box36653_1_gram94_left := by decide +kernel

private def box36653_1_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram94_run0 0 0 0 5 (65487321938682) true).map Grid.toRows)
private def box36653_1_gram94_right : Option (Grid 11) := box36653_1_gram94_rightRows.map Grid.ofRows
private theorem box36653_1_gram94_right_eq : splitChild? row36653Orientation.signs box36653_1_gram94_run0 0 0 0 5 (65487321938682) true = box36653_1_gram94_right := by decide +kernel

private def box36653_1_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram94_left.bind (run row36653Orientation.signs 8 0x8053538085305310318081528250215085305310))).map Grid.toRows)
private def box36653_1_gram95_run0 : Option (Grid 11) := box36653_1_gram95_run0Rows.map Grid.ofRows
private theorem box36653_1_gram95_run0_eq : (box36653_1_gram94_left.bind (run row36653Orientation.signs 8 0x8053538085305310318081528250215085305310)) = box36653_1_gram95_run0 := by decide +kernel

private def box36653_1_gram95_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram95_run0.bind (run row36653Orientation.signs 2 0x80535380))).map Grid.toRows)
private def box36653_1_gram95_run8 : Option (Grid 11) := box36653_1_gram95_run8Rows.map Grid.ofRows
private theorem box36653_1_gram95_run8_eq : (box36653_1_gram95_run0.bind (run row36653Orientation.signs 2 0x80535380)) = box36653_1_gram95_run8 := by decide +kernel

private theorem box36653_1_gram95_run : box36653_1_gram94_left.bind (run row36653Orientation.signs 10 0x8053538085305310318081528250215085305310) = box36653_1_gram95_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x8053538085305310318081528250215085305310 box36653_1_gram95_run0_eq (box36653_1_gram95_run8_eq)

def box36653_1_gram95 : Tree 11 := .close 10 0x8053538085305310318081528250215085305310
private theorem box36653_1_gram95_checked : box36653_1_gram95.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram94_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram95_run (by decide +kernel)

private def box36653_1_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram94_right.bind (run row36653Orientation.signs 5 0x53103180815282102150))).map Grid.toRows)
private def box36653_1_gram96_run0 : Option (Grid 11) := box36653_1_gram96_run0Rows.map Grid.ofRows
private theorem box36653_1_gram96_run0_eq : (box36653_1_gram94_right.bind (run row36653Orientation.signs 5 0x53103180815282102150)) = box36653_1_gram96_run0 := by decide +kernel

private theorem box36653_1_gram96_run : box36653_1_gram94_right.bind (run row36653Orientation.signs 5 0x53103180815282102150) = box36653_1_gram96_run0 :=
  box36653_1_gram96_run0_eq

private def box36653_1_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram96_run0 0 0 0 8 (169159435637610) false).map Grid.toRows)
private def box36653_1_gram96_left : Option (Grid 11) := box36653_1_gram96_leftRows.map Grid.ofRows
private theorem box36653_1_gram96_left_eq : splitChild? row36653Orientation.signs box36653_1_gram96_run0 0 0 0 8 (169159435637610) false = box36653_1_gram96_left := by decide +kernel

private def box36653_1_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram96_run0 0 0 0 8 (169159435637610) true).map Grid.toRows)
private def box36653_1_gram96_right : Option (Grid 11) := box36653_1_gram96_rightRows.map Grid.ofRows
private theorem box36653_1_gram96_right_eq : splitChild? row36653Orientation.signs box36653_1_gram96_run0 0 0 0 8 (169159435637610) true = box36653_1_gram96_right := by decide +kernel

private def box36653_1_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram96_left.bind (run row36653Orientation.signs 2 0x80535380))).map Grid.toRows)
private def box36653_1_gram97_run0 : Option (Grid 11) := box36653_1_gram97_run0Rows.map Grid.ofRows
private theorem box36653_1_gram97_run0_eq : (box36653_1_gram96_left.bind (run row36653Orientation.signs 2 0x80535380)) = box36653_1_gram97_run0 := by decide +kernel

private theorem box36653_1_gram97_run : box36653_1_gram96_left.bind (run row36653Orientation.signs 2 0x80535380) = box36653_1_gram97_run0 :=
  box36653_1_gram97_run0_eq

def box36653_1_gram97 : Tree 11 := .close 2 0x80535380
private theorem box36653_1_gram97_checked : box36653_1_gram97.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram96_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram97_run (by decide +kernel)

private def box36653_1_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram96_right.bind (run row36653Orientation.signs 6 0x8350853053a8a38453804380))).map Grid.toRows)
private def box36653_1_gram98_run0 : Option (Grid 11) := box36653_1_gram98_run0Rows.map Grid.ofRows
private theorem box36653_1_gram98_run0_eq : (box36653_1_gram96_right.bind (run row36653Orientation.signs 6 0x8350853053a8a38453804380)) = box36653_1_gram98_run0 := by decide +kernel

private theorem box36653_1_gram98_run : box36653_1_gram96_right.bind (run row36653Orientation.signs 6 0x8350853053a8a38453804380) = box36653_1_gram98_run0 :=
  box36653_1_gram98_run0_eq

def box36653_1_gram98 : Tree 11 := .close 6 0x8350853053a8a38453804380
private theorem box36653_1_gram98_checked : box36653_1_gram98.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram96_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram98_run (by decide +kernel)

def box36653_1_gram96 : Tree 11 := .split 5 0x53103180815282102150 0 8 (169159435637610) box36653_1_gram97 box36653_1_gram98
private theorem box36653_1_gram96_checked : box36653_1_gram96.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram94_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram96_run box36653_1_gram96_left_eq box36653_1_gram96_right_eq box36653_1_gram97_checked box36653_1_gram98_checked

def box36653_1_gram94 : Tree 11 := .split 1 0x53a8 0 5 (65487321938682) box36653_1_gram95 box36653_1_gram96
private theorem box36653_1_gram94_checked : box36653_1_gram94.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram93_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram94_run box36653_1_gram94_left_eq box36653_1_gram94_right_eq box36653_1_gram95_checked box36653_1_gram96_checked

private def box36653_1_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram93_right.bind (run row36653Orientation.signs 8 0xa043405154a0a450541043854085a054a0834380a34054104085a054a08350834083a0524051538043805410a3855083405154805380531040834380318053a8a2858152405154808250))).map Grid.toRows)
private def box36653_1_gram99_run0 : Option (Grid 11) := box36653_1_gram99_run0Rows.map Grid.ofRows
private theorem box36653_1_gram99_run0_eq : (box36653_1_gram93_right.bind (run row36653Orientation.signs 8 0xa043405154a0a450541043854085a054a0834380a34054104085a054a08350834083a0524051538043805410a3855083405154805380531040834380318053a8a2858152405154808250)) = box36653_1_gram99_run0 := by decide +kernel

private def box36653_1_gram99_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram99_run0.bind (run row36653Orientation.signs 8 0xa043405154a0a450541043854085a054a0834380a34054104085a054a08350834083a0524051538043805410a385508340515480538053104083))).map Grid.toRows)
private def box36653_1_gram99_run8 : Option (Grid 11) := box36653_1_gram99_run8Rows.map Grid.ofRows
private theorem box36653_1_gram99_run8_eq : (box36653_1_gram99_run0.bind (run row36653Orientation.signs 8 0xa043405154a0a450541043854085a054a0834380a34054104085a054a08350834083a0524051538043805410a385508340515480538053104083)) = box36653_1_gram99_run8 := by decide +kernel

private def box36653_1_gram99_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram99_run8.bind (run row36653Orientation.signs 8 0xa043405154a0a450541043854085a054a0834380a34054104085a054a08350834083a052405153804380))).map Grid.toRows)
private def box36653_1_gram99_run16 : Option (Grid 11) := box36653_1_gram99_run16Rows.map Grid.ofRows
private theorem box36653_1_gram99_run16_eq : (box36653_1_gram99_run8.bind (run row36653Orientation.signs 8 0xa043405154a0a450541043854085a054a0834380a34054104085a054a08350834083a052405153804380)) = box36653_1_gram99_run16 := by decide +kernel

private def box36653_1_gram99_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram99_run16.bind (run row36653Orientation.signs 8 0xa043405154a0a450541043854085a054a0834380a34054104085))).map Grid.toRows)
private def box36653_1_gram99_run24 : Option (Grid 11) := box36653_1_gram99_run24Rows.map Grid.ofRows
private theorem box36653_1_gram99_run24_eq : (box36653_1_gram99_run16.bind (run row36653Orientation.signs 8 0xa043405154a0a450541043854085a054a0834380a34054104085)) = box36653_1_gram99_run24 := by decide +kernel

private def box36653_1_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram99_run24.bind (run row36653Orientation.signs 5 0xa043405154a0a4505410))).map Grid.toRows)
private def box36653_1_gram99_run32 : Option (Grid 11) := box36653_1_gram99_run32Rows.map Grid.ofRows
private theorem box36653_1_gram99_run32_eq : (box36653_1_gram99_run24.bind (run row36653Orientation.signs 5 0xa043405154a0a4505410)) = box36653_1_gram99_run32 := by decide +kernel

private theorem box36653_1_gram99_run : box36653_1_gram93_right.bind (run row36653Orientation.signs 37 0xa043405154a0a450541043854085a054a0834380a34054104085a054a08350834083a0524051538043805410a3855083405154805380531040834380318053a8a2858152405154808250) = box36653_1_gram99_run32 :=
  run_from_eq row36653Orientation.signs 8 29 0xa043405154a0a450541043854085a054a0834380a34054104085a054a08350834083a0524051538043805410a3855083405154805380531040834380318053a8a2858152405154808250 box36653_1_gram99_run0_eq (run_from_eq row36653Orientation.signs 8 21 0xa043405154a0a450541043854085a054a0834380a34054104085a054a08350834083a0524051538043805410a385508340515480538053104083 box36653_1_gram99_run8_eq (run_from_eq row36653Orientation.signs 8 13 0xa043405154a0a450541043854085a054a0834380a34054104085a054a08350834083a052405153804380 box36653_1_gram99_run16_eq (run_from_eq row36653Orientation.signs 8 5 0xa043405154a0a450541043854085a054a0834380a34054104085 box36653_1_gram99_run24_eq (box36653_1_gram99_run32_eq))))

def box36653_1_gram99 : Tree 11 := .close 37 0xa043405154a0a450541043854085a054a0834380a34054104085a054a08350834083a0524051538043805410a3855083405154805380531040834380318053a8a2858152405154808250
private theorem box36653_1_gram99_checked : box36653_1_gram99.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram93_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram99_run (by decide +kernel)

def box36653_1_gram93 : Tree 11 := .split 3 0x408331808130 5 8 (-39569293513950) box36653_1_gram94 box36653_1_gram99
private theorem box36653_1_gram93_checked : box36653_1_gram93.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram85_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram93_run box36653_1_gram93_left_eq box36653_1_gram93_right_eq box36653_1_gram94_checked box36653_1_gram99_checked

def box36653_1_gram85 : Tree 11 := .split 1 0x2150 0 8 (143241407212878) box36653_1_gram86 box36653_1_gram93
private theorem box36653_1_gram85_checked : box36653_1_gram85.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram81_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram85_run box36653_1_gram85_left_eq box36653_1_gram85_right_eq box36653_1_gram86_checked box36653_1_gram93_checked

def box36653_1_gram81 : Tree 11 := .split 1 0x53a8 0 5 (39569293513950) box36653_1_gram82 box36653_1_gram85
private theorem box36653_1_gram81_checked : box36653_1_gram81.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram33_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram81_run box36653_1_gram81_left_eq box36653_1_gram81_right_eq box36653_1_gram82_checked box36653_1_gram85_checked

def box36653_1_gram33 : Tree 11 := .split 0 0x0 5 8 (-91405350363414) box36653_1_gram34 box36653_1_gram81
private theorem box36653_1_gram33_checked : box36653_1_gram33.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram33_run box36653_1_gram33_left_eq box36653_1_gram33_right_eq box36653_1_gram34_checked box36653_1_gram81_checked

def box36653_1_gram1 : Tree 11 := .split 0 0x0 0 8 (91405350363414) box36653_1_gram2 box36653_1_gram33
theorem box36653_1_gram1_checked : box36653_1_gram1.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram1_run box36653_1_gram1_left_eq box36653_1_gram1_right_eq box36653_1_gram2_checked box36653_1_gram33_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
