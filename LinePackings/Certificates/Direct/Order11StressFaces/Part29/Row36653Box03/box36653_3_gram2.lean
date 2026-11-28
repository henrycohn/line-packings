module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box03.Bounds

/-! # Gram checks for row 36653 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_3_gram2_run : box36653_3_gram1_left.bind (run row36653Orientation.signs 0 0x0) = box36653_3_gram1_left :=
  run_from_zero row36653Orientation.signs 0 box36653_3_gram1_left

private def box36653_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram1_left 0 0 5 8 (-93026894887999) false).map Grid.toRows)
private def box36653_3_gram2_left : Option (Grid 11) := box36653_3_gram2_leftRows.map Grid.ofRows
private theorem box36653_3_gram2_left_eq : splitChild? row36653Orientation.signs box36653_3_gram1_left 0 0 5 8 (-93026894887999) false = box36653_3_gram2_left := by decide +kernel

private def box36653_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram1_left 0 0 5 8 (-93026894887999) true).map Grid.toRows)
private def box36653_3_gram2_right : Option (Grid 11) := box36653_3_gram2_rightRows.map Grid.ofRows
private theorem box36653_3_gram2_right_eq : splitChild? row36653Orientation.signs box36653_3_gram1_left 0 0 5 8 (-93026894887999) true = box36653_3_gram2_right := by decide +kernel

private theorem box36653_3_gram3_run : box36653_3_gram2_left.bind (run row36653Orientation.signs 0 0x0) = box36653_3_gram2_left :=
  run_from_zero row36653Orientation.signs 0 box36653_3_gram2_left

private def box36653_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram2_left 0 0 0 5 (41571745234831) false).map Grid.toRows)
private def box36653_3_gram3_left : Option (Grid 11) := box36653_3_gram3_leftRows.map Grid.ofRows
private theorem box36653_3_gram3_left_eq : splitChild? row36653Orientation.signs box36653_3_gram2_left 0 0 0 5 (41571745234831) false = box36653_3_gram3_left := by decide +kernel

private def box36653_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram2_left 0 0 0 5 (41571745234831) true).map Grid.toRows)
private def box36653_3_gram3_right : Option (Grid 11) := box36653_3_gram3_rightRows.map Grid.ofRows
private theorem box36653_3_gram3_right_eq : splitChild? row36653Orientation.signs box36653_3_gram2_left 0 0 0 5 (41571745234831) true = box36653_3_gram3_right := by decide +kernel

private def box36653_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram3_left.bind (run row36653Orientation.signs 4 0x215050212150a051))).map Grid.toRows)
private def box36653_3_gram4_run0 : Option (Grid 11) := box36653_3_gram4_run0Rows.map Grid.ofRows
private theorem box36653_3_gram4_run0_eq : (box36653_3_gram3_left.bind (run row36653Orientation.signs 4 0x215050212150a051)) = box36653_3_gram4_run0 := by decide +kernel

private theorem box36653_3_gram4_run : box36653_3_gram3_left.bind (run row36653Orientation.signs 4 0x215050212150a051) = box36653_3_gram4_run0 :=
  box36653_3_gram4_run0_eq

private def box36653_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram4_run0 0 0 0 8 (41571745234831) false).map Grid.toRows)
private def box36653_3_gram4_left : Option (Grid 11) := box36653_3_gram4_leftRows.map Grid.ofRows
private theorem box36653_3_gram4_left_eq : splitChild? row36653Orientation.signs box36653_3_gram4_run0 0 0 0 8 (41571745234831) false = box36653_3_gram4_left := by decide +kernel

private def box36653_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram4_run0 0 0 0 8 (41571745234831) true).map Grid.toRows)
private def box36653_3_gram4_right : Option (Grid 11) := box36653_3_gram4_rightRows.map Grid.ofRows
private theorem box36653_3_gram4_right_eq : splitChild? row36653Orientation.signs box36653_3_gram4_run0 0 0 0 8 (41571745234831) true = box36653_3_gram4_right := by decide +kernel

private def box36653_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram4_left.bind (run row36653Orientation.signs 3 0x50a880a5a083))).map Grid.toRows)
private def box36653_3_gram5_run0 : Option (Grid 11) := box36653_3_gram5_run0Rows.map Grid.ofRows
private theorem box36653_3_gram5_run0_eq : (box36653_3_gram4_left.bind (run row36653Orientation.signs 3 0x50a880a5a083)) = box36653_3_gram5_run0 := by decide +kernel

private theorem box36653_3_gram5_run : box36653_3_gram4_left.bind (run row36653Orientation.signs 3 0x50a880a5a083) = box36653_3_gram5_run0 :=
  box36653_3_gram5_run0_eq

def box36653_3_gram5 : Tree 11 := .close 3 0x50a880a5a083
private theorem box36653_3_gram5_checked : box36653_3_gram5.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram5_run (by decide +kernel)

private def box36653_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram4_right.bind (run row36653Orientation.signs 5 0xa083821080a5a0838150))).map Grid.toRows)
private def box36653_3_gram6_run0 : Option (Grid 11) := box36653_3_gram6_run0Rows.map Grid.ofRows
private theorem box36653_3_gram6_run0_eq : (box36653_3_gram4_right.bind (run row36653Orientation.signs 5 0xa083821080a5a0838150)) = box36653_3_gram6_run0 := by decide +kernel

private theorem box36653_3_gram6_run : box36653_3_gram4_right.bind (run row36653Orientation.signs 5 0xa083821080a5a0838150) = box36653_3_gram6_run0 :=
  box36653_3_gram6_run0_eq

private def box36653_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram6_run0 0 0 5 8 (-144482044541166) false).map Grid.toRows)
private def box36653_3_gram6_left : Option (Grid 11) := box36653_3_gram6_leftRows.map Grid.ofRows
private theorem box36653_3_gram6_left_eq : splitChild? row36653Orientation.signs box36653_3_gram6_run0 0 0 5 8 (-144482044541166) false = box36653_3_gram6_left := by decide +kernel

private def box36653_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram6_run0 0 0 5 8 (-144482044541166) true).map Grid.toRows)
private def box36653_3_gram6_right : Option (Grid 11) := box36653_3_gram6_rightRows.map Grid.ofRows
private theorem box36653_3_gram6_right_eq : splitChild? row36653Orientation.signs box36653_3_gram6_run0 0 0 5 8 (-144482044541166) true = box36653_3_gram6_right := by decide +kernel

private def box36653_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram6_left.bind (run row36653Orientation.signs 8 0xa054a083a052a342425143804210321054a880a540a5a2855481408185a031808150))).map Grid.toRows)
private def box36653_3_gram7_run0 : Option (Grid 11) := box36653_3_gram7_run0Rows.map Grid.ofRows
private theorem box36653_3_gram7_run0_eq : (box36653_3_gram6_left.bind (run row36653Orientation.signs 8 0xa054a083a052a342425143804210321054a880a540a5a2855481408185a031808150)) = box36653_3_gram7_run0 := by decide +kernel

private def box36653_3_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram7_run0.bind (run row36653Orientation.signs 8 0xa054a083a052a342425143804210321054a8))).map Grid.toRows)
private def box36653_3_gram7_run8 : Option (Grid 11) := box36653_3_gram7_run8Rows.map Grid.ofRows
private theorem box36653_3_gram7_run8_eq : (box36653_3_gram7_run0.bind (run row36653Orientation.signs 8 0xa054a083a052a342425143804210321054a8)) = box36653_3_gram7_run8 := by decide +kernel

private def box36653_3_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram7_run8.bind (run row36653Orientation.signs 1 0xa054))).map Grid.toRows)
private def box36653_3_gram7_run16 : Option (Grid 11) := box36653_3_gram7_run16Rows.map Grid.ofRows
private theorem box36653_3_gram7_run16_eq : (box36653_3_gram7_run8.bind (run row36653Orientation.signs 1 0xa054)) = box36653_3_gram7_run16 := by decide +kernel

private theorem box36653_3_gram7_run : box36653_3_gram6_left.bind (run row36653Orientation.signs 17 0xa054a083a052a342425143804210321054a880a540a5a2855481408185a031808150) = box36653_3_gram7_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0xa054a083a052a342425143804210321054a880a540a5a2855481408185a031808150 box36653_3_gram7_run0_eq (run_from_eq row36653Orientation.signs 8 1 0xa054a083a052a342425143804210321054a8 box36653_3_gram7_run8_eq (box36653_3_gram7_run16_eq))

def box36653_3_gram7 : Tree 11 := .close 17 0xa054a083a052a342425143804210321054a880a540a5a2855481408185a031808150
private theorem box36653_3_gram7_checked : box36653_3_gram7.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram7_run (by decide +kernel)

private def box36653_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram6_right.bind (run row36653Orientation.signs 4 0x50a880a5a08585a0))).map Grid.toRows)
private def box36653_3_gram8_run0 : Option (Grid 11) := box36653_3_gram8_run0Rows.map Grid.ofRows
private theorem box36653_3_gram8_run0_eq : (box36653_3_gram6_right.bind (run row36653Orientation.signs 4 0x50a880a5a08585a0)) = box36653_3_gram8_run0 := by decide +kernel

private theorem box36653_3_gram8_run : box36653_3_gram6_right.bind (run row36653Orientation.signs 4 0x50a880a5a08585a0) = box36653_3_gram8_run0 :=
  box36653_3_gram8_run0_eq

def box36653_3_gram8 : Tree 11 := .close 4 0x50a880a5a08585a0
private theorem box36653_3_gram8_checked : box36653_3_gram8.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram8_run (by decide +kernel)

def box36653_3_gram6 : Tree 11 := .split 5 0xa083821080a5a0838150 5 8 (-144482044541166) box36653_3_gram7 box36653_3_gram8
private theorem box36653_3_gram6_checked : box36653_3_gram6.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram6_run box36653_3_gram6_left_eq box36653_3_gram6_right_eq box36653_3_gram7_checked box36653_3_gram8_checked

def box36653_3_gram4 : Tree 11 := .split 4 0x215050212150a051 0 8 (41571745234831) box36653_3_gram5 box36653_3_gram6
private theorem box36653_3_gram4_checked : box36653_3_gram4.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram4_run box36653_3_gram4_left_eq box36653_3_gram4_right_eq box36653_3_gram5_checked box36653_3_gram6_checked

private def box36653_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram3_right.bind (run row36653Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box36653_3_gram9_run0 : Option (Grid 11) := box36653_3_gram9_run0Rows.map Grid.ofRows
private theorem box36653_3_gram9_run0_eq : (box36653_3_gram3_right.bind (run row36653Orientation.signs 2 0x31202150)) = box36653_3_gram9_run0 := by decide +kernel

private theorem box36653_3_gram9_run : box36653_3_gram3_right.bind (run row36653Orientation.signs 2 0x31202150) = box36653_3_gram9_run0 :=
  box36653_3_gram9_run0_eq

private def box36653_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram9_run0 0 0 0 8 (41571745234831) false).map Grid.toRows)
private def box36653_3_gram9_left : Option (Grid 11) := box36653_3_gram9_leftRows.map Grid.ofRows
private theorem box36653_3_gram9_left_eq : splitChild? row36653Orientation.signs box36653_3_gram9_run0 0 0 0 8 (41571745234831) false = box36653_3_gram9_left := by decide +kernel

private def box36653_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram9_run0 0 0 0 8 (41571745234831) true).map Grid.toRows)
private def box36653_3_gram9_right : Option (Grid 11) := box36653_3_gram9_rightRows.map Grid.ofRows
private theorem box36653_3_gram9_right_eq : splitChild? row36653Orientation.signs box36653_3_gram9_run0 0 0 0 8 (41571745234831) true = box36653_3_gram9_right := by decide +kernel

private def box36653_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram9_left.bind (run row36653Orientation.signs 6 0x6032823053203210a0833180))).map Grid.toRows)
private def box36653_3_gram10_run0 : Option (Grid 11) := box36653_3_gram10_run0Rows.map Grid.ofRows
private theorem box36653_3_gram10_run0_eq : (box36653_3_gram9_left.bind (run row36653Orientation.signs 6 0x6032823053203210a0833180)) = box36653_3_gram10_run0 := by decide +kernel

private theorem box36653_3_gram10_run : box36653_3_gram9_left.bind (run row36653Orientation.signs 6 0x6032823053203210a0833180) = box36653_3_gram10_run0 :=
  box36653_3_gram10_run0_eq

private def box36653_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram10_run0 0 0 5 8 (-144482044541166) false).map Grid.toRows)
private def box36653_3_gram10_left : Option (Grid 11) := box36653_3_gram10_leftRows.map Grid.ofRows
private theorem box36653_3_gram10_left_eq : splitChild? row36653Orientation.signs box36653_3_gram10_run0 0 0 5 8 (-144482044541166) false = box36653_3_gram10_left := by decide +kernel

private def box36653_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram10_run0 0 0 5 8 (-144482044541166) true).map Grid.toRows)
private def box36653_3_gram10_right : Option (Grid 11) := box36653_3_gram10_rightRows.map Grid.ofRows
private theorem box36653_3_gram10_right_eq : splitChild? row36653Orientation.signs box36653_3_gram10_run0 0 0 5 8 (-144482044541166) true = box36653_3_gram10_right := by decide +kernel

private def box36653_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram10_left.bind (run row36653Orientation.signs 8 0x21808150215050a880a5a085a052a285))).map Grid.toRows)
private def box36653_3_gram11_run0 : Option (Grid 11) := box36653_3_gram11_run0Rows.map Grid.ofRows
private theorem box36653_3_gram11_run0_eq : (box36653_3_gram10_left.bind (run row36653Orientation.signs 8 0x21808150215050a880a5a085a052a285)) = box36653_3_gram11_run0 := by decide +kernel

private theorem box36653_3_gram11_run : box36653_3_gram10_left.bind (run row36653Orientation.signs 8 0x21808150215050a880a5a085a052a285) = box36653_3_gram11_run0 :=
  box36653_3_gram11_run0_eq

def box36653_3_gram11 : Tree 11 := .close 8 0x21808150215050a880a5a085a052a285
private theorem box36653_3_gram11_checked : box36653_3_gram11.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram10_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram11_run (by decide +kernel)

private def box36653_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram10_right.bind (run row36653Orientation.signs 8 0x5320321053a8a36531523250215053a850a8a38680a5a685a08585a065806085a052653253a8a28565828250))).map Grid.toRows)
private def box36653_3_gram12_run0 : Option (Grid 11) := box36653_3_gram12_run0Rows.map Grid.ofRows
private theorem box36653_3_gram12_run0_eq : (box36653_3_gram10_right.bind (run row36653Orientation.signs 8 0x5320321053a8a36531523250215053a850a8a38680a5a685a08585a065806085a052653253a8a28565828250)) = box36653_3_gram12_run0 := by decide +kernel

private def box36653_3_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram12_run0.bind (run row36653Orientation.signs 8 0x5320321053a8a36531523250215053a850a8a38680a5a685a08585a0))).map Grid.toRows)
private def box36653_3_gram12_run8 : Option (Grid 11) := box36653_3_gram12_run8Rows.map Grid.ofRows
private theorem box36653_3_gram12_run8_eq : (box36653_3_gram12_run0.bind (run row36653Orientation.signs 8 0x5320321053a8a36531523250215053a850a8a38680a5a685a08585a0)) = box36653_3_gram12_run8 := by decide +kernel

private def box36653_3_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram12_run8.bind (run row36653Orientation.signs 6 0x5320321053a8a36531523250))).map Grid.toRows)
private def box36653_3_gram12_run16 : Option (Grid 11) := box36653_3_gram12_run16Rows.map Grid.ofRows
private theorem box36653_3_gram12_run16_eq : (box36653_3_gram12_run8.bind (run row36653Orientation.signs 6 0x5320321053a8a36531523250)) = box36653_3_gram12_run16 := by decide +kernel

private theorem box36653_3_gram12_run : box36653_3_gram10_right.bind (run row36653Orientation.signs 22 0x5320321053a8a36531523250215053a850a8a38680a5a685a08585a065806085a052653253a8a28565828250) = box36653_3_gram12_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x5320321053a8a36531523250215053a850a8a38680a5a685a08585a065806085a052653253a8a28565828250 box36653_3_gram12_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x5320321053a8a36531523250215053a850a8a38680a5a685a08585a0 box36653_3_gram12_run8_eq (box36653_3_gram12_run16_eq))

def box36653_3_gram12 : Tree 11 := .close 22 0x5320321053a8a36531523250215053a850a8a38680a5a685a08585a065806085a052653253a8a28565828250
private theorem box36653_3_gram12_checked : box36653_3_gram12.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram10_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram12_run (by decide +kernel)

def box36653_3_gram10 : Tree 11 := .split 6 0x6032823053203210a0833180 5 8 (-144482044541166) box36653_3_gram11 box36653_3_gram12
private theorem box36653_3_gram10_checked : box36653_3_gram10.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram9_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram10_run box36653_3_gram10_left_eq box36653_3_gram10_right_eq box36653_3_gram11_checked box36653_3_gram12_checked

private def box36653_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram9_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_3_gram13_run0 : Option (Grid 11) := box36653_3_gram13_run0Rows.map Grid.ofRows
private theorem box36653_3_gram13_run0_eq : (box36653_3_gram9_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_3_gram13_run0 := by decide +kernel

private theorem box36653_3_gram13_run : box36653_3_gram9_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_3_gram13_run0 :=
  box36653_3_gram13_run0_eq

private def box36653_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram13_run0 0 0 5 8 (-144482044541166) false).map Grid.toRows)
private def box36653_3_gram13_left : Option (Grid 11) := box36653_3_gram13_leftRows.map Grid.ofRows
private theorem box36653_3_gram13_left_eq : splitChild? row36653Orientation.signs box36653_3_gram13_run0 0 0 5 8 (-144482044541166) false = box36653_3_gram13_left := by decide +kernel

private def box36653_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram13_run0 0 0 5 8 (-144482044541166) true).map Grid.toRows)
private def box36653_3_gram13_right : Option (Grid 11) := box36653_3_gram13_rightRows.map Grid.ofRows
private theorem box36653_3_gram13_right_eq : splitChild? row36653Orientation.signs box36653_3_gram13_run0 0 0 5 8 (-144482044541166) true = box36653_3_gram13_right := by decide +kernel

private def box36653_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram13_left.bind (run row36653Orientation.signs 6 0xa685a285821065a854a88150))).map Grid.toRows)
private def box36653_3_gram14_run0 : Option (Grid 11) := box36653_3_gram14_run0Rows.map Grid.ofRows
private theorem box36653_3_gram14_run0_eq : (box36653_3_gram13_left.bind (run row36653Orientation.signs 6 0xa685a285821065a854a88150)) = box36653_3_gram14_run0 := by decide +kernel

private theorem box36653_3_gram14_run : box36653_3_gram13_left.bind (run row36653Orientation.signs 6 0xa685a285821065a854a88150) = box36653_3_gram14_run0 :=
  box36653_3_gram14_run0_eq

private def box36653_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram14_run0 0 0 0 5 (67299320061414) false).map Grid.toRows)
private def box36653_3_gram14_left : Option (Grid 11) := box36653_3_gram14_leftRows.map Grid.ofRows
private theorem box36653_3_gram14_left_eq : splitChild? row36653Orientation.signs box36653_3_gram14_run0 0 0 0 5 (67299320061414) false = box36653_3_gram14_left := by decide +kernel

private def box36653_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram14_run0 0 0 0 5 (67299320061414) true).map Grid.toRows)
private def box36653_3_gram14_right : Option (Grid 11) := box36653_3_gram14_rightRows.map Grid.ofRows
private theorem box36653_3_gram14_right_eq : splitChild? row36653Orientation.signs box36653_3_gram14_run0 0 0 0 5 (67299320061414) true = box36653_3_gram14_right := by decide +kernel

private def box36653_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram14_left.bind (run row36653Orientation.signs 3 0x80a5a085a052))).map Grid.toRows)
private def box36653_3_gram15_run0 : Option (Grid 11) := box36653_3_gram15_run0Rows.map Grid.ofRows
private theorem box36653_3_gram15_run0_eq : (box36653_3_gram14_left.bind (run row36653Orientation.signs 3 0x80a5a085a052)) = box36653_3_gram15_run0 := by decide +kernel

private theorem box36653_3_gram15_run : box36653_3_gram14_left.bind (run row36653Orientation.signs 3 0x80a5a085a052) = box36653_3_gram15_run0 :=
  box36653_3_gram15_run0_eq

def box36653_3_gram15 : Tree 11 := .close 3 0x80a5a085a052
private theorem box36653_3_gram15_checked : box36653_3_gram15.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram14_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram15_run (by decide +kernel)

private def box36653_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram14_right.bind (run row36653Orientation.signs 8 0xa085a063605285a065a0a68080a5a085a054a052a285821060522150))).map Grid.toRows)
private def box36653_3_gram16_run0 : Option (Grid 11) := box36653_3_gram16_run0Rows.map Grid.ofRows
private theorem box36653_3_gram16_run0_eq : (box36653_3_gram14_right.bind (run row36653Orientation.signs 8 0xa085a063605285a065a0a68080a5a085a054a052a285821060522150)) = box36653_3_gram16_run0 := by decide +kernel

private def box36653_3_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram16_run0.bind (run row36653Orientation.signs 6 0xa085a063605285a065a0a680))).map Grid.toRows)
private def box36653_3_gram16_run8 : Option (Grid 11) := box36653_3_gram16_run8Rows.map Grid.ofRows
private theorem box36653_3_gram16_run8_eq : (box36653_3_gram16_run0.bind (run row36653Orientation.signs 6 0xa085a063605285a065a0a680)) = box36653_3_gram16_run8 := by decide +kernel

private theorem box36653_3_gram16_run : box36653_3_gram14_right.bind (run row36653Orientation.signs 14 0xa085a063605285a065a0a68080a5a085a054a052a285821060522150) = box36653_3_gram16_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0xa085a063605285a065a0a68080a5a085a054a052a285821060522150 box36653_3_gram16_run0_eq (box36653_3_gram16_run8_eq)

def box36653_3_gram16 : Tree 11 := .close 14 0xa085a063605285a065a0a68080a5a085a054a052a285821060522150
private theorem box36653_3_gram16_checked : box36653_3_gram16.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram14_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram16_run (by decide +kernel)

def box36653_3_gram14 : Tree 11 := .split 6 0xa685a285821065a854a88150 0 5 (67299320061414) box36653_3_gram15 box36653_3_gram16
private theorem box36653_3_gram14_checked : box36653_3_gram14.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram13_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram14_run box36653_3_gram14_left_eq box36653_3_gram14_right_eq box36653_3_gram15_checked box36653_3_gram16_checked

private def box36653_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram13_right.bind (run row36653Orientation.signs 1 0xa285))).map Grid.toRows)
private def box36653_3_gram17_run0 : Option (Grid 11) := box36653_3_gram17_run0Rows.map Grid.ofRows
private theorem box36653_3_gram17_run0_eq : (box36653_3_gram13_right.bind (run row36653Orientation.signs 1 0xa285)) = box36653_3_gram17_run0 := by decide +kernel

private theorem box36653_3_gram17_run : box36653_3_gram13_right.bind (run row36653Orientation.signs 1 0xa285) = box36653_3_gram17_run0 :=
  box36653_3_gram17_run0_eq

private def box36653_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram17_run0 0 0 0 5 (67299320061414) false).map Grid.toRows)
private def box36653_3_gram17_left : Option (Grid 11) := box36653_3_gram17_leftRows.map Grid.ofRows
private theorem box36653_3_gram17_left_eq : splitChild? row36653Orientation.signs box36653_3_gram17_run0 0 0 0 5 (67299320061414) false = box36653_3_gram17_left := by decide +kernel

private def box36653_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram17_run0 0 0 0 5 (67299320061414) true).map Grid.toRows)
private def box36653_3_gram17_right : Option (Grid 11) := box36653_3_gram17_rightRows.map Grid.ofRows
private theorem box36653_3_gram17_right_eq : splitChild? row36653Orientation.signs box36653_3_gram17_run0 0 0 0 5 (67299320061414) true = box36653_3_gram17_right := by decide +kernel

private def box36653_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram17_left.bind (run row36653Orientation.signs 3 0xa08585a0a052))).map Grid.toRows)
private def box36653_3_gram18_run0 : Option (Grid 11) := box36653_3_gram18_run0Rows.map Grid.ofRows
private theorem box36653_3_gram18_run0_eq : (box36653_3_gram17_left.bind (run row36653Orientation.signs 3 0xa08585a0a052)) = box36653_3_gram18_run0 := by decide +kernel

private theorem box36653_3_gram18_run : box36653_3_gram17_left.bind (run row36653Orientation.signs 3 0xa08585a0a052) = box36653_3_gram18_run0 :=
  box36653_3_gram18_run0_eq

def box36653_3_gram18 : Tree 11 := .close 3 0xa08585a0a052
private theorem box36653_3_gram18_checked : box36653_3_gram18.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram17_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram18_run (by decide +kernel)

private def box36653_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram17_right.bind (run row36653Orientation.signs 1 0xa052))).map Grid.toRows)
private def box36653_3_gram19_run0 : Option (Grid 11) := box36653_3_gram19_run0Rows.map Grid.ofRows
private theorem box36653_3_gram19_run0_eq : (box36653_3_gram17_right.bind (run row36653Orientation.signs 1 0xa052)) = box36653_3_gram19_run0 := by decide +kernel

private theorem box36653_3_gram19_run : box36653_3_gram17_right.bind (run row36653Orientation.signs 1 0xa052) = box36653_3_gram19_run0 :=
  box36653_3_gram19_run0_eq

private def box36653_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram19_run0 0 0 0 8 (67299320061414) false).map Grid.toRows)
private def box36653_3_gram19_left : Option (Grid 11) := box36653_3_gram19_leftRows.map Grid.ofRows
private theorem box36653_3_gram19_left_eq : splitChild? row36653Orientation.signs box36653_3_gram19_run0 0 0 0 8 (67299320061414) false = box36653_3_gram19_left := by decide +kernel

private def box36653_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram19_run0 0 0 0 8 (67299320061414) true).map Grid.toRows)
private def box36653_3_gram19_right : Option (Grid 11) := box36653_3_gram19_rightRows.map Grid.ofRows
private theorem box36653_3_gram19_right_eq : splitChild? row36653Orientation.signs box36653_3_gram19_run0 0 0 0 8 (67299320061414) true = box36653_3_gram19_right := by decide +kernel

private def box36653_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram19_left.bind (run row36653Orientation.signs 3 0xa08585a0a083))).map Grid.toRows)
private def box36653_3_gram20_run0 : Option (Grid 11) := box36653_3_gram20_run0Rows.map Grid.ofRows
private theorem box36653_3_gram20_run0_eq : (box36653_3_gram19_left.bind (run row36653Orientation.signs 3 0xa08585a0a083)) = box36653_3_gram20_run0 := by decide +kernel

private theorem box36653_3_gram20_run : box36653_3_gram19_left.bind (run row36653Orientation.signs 3 0xa08585a0a083) = box36653_3_gram20_run0 :=
  box36653_3_gram20_run0_eq

def box36653_3_gram20 : Tree 11 := .close 3 0xa08585a0a083
private theorem box36653_3_gram20_checked : box36653_3_gram20.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram19_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram20_run (by decide +kernel)

private def box36653_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram19_right.bind (run row36653Orientation.signs 5 0xa052a2858210a0838150))).map Grid.toRows)
private def box36653_3_gram21_run0 : Option (Grid 11) := box36653_3_gram21_run0Rows.map Grid.ofRows
private theorem box36653_3_gram21_run0_eq : (box36653_3_gram19_right.bind (run row36653Orientation.signs 5 0xa052a2858210a0838150)) = box36653_3_gram21_run0 := by decide +kernel

private theorem box36653_3_gram21_run : box36653_3_gram19_right.bind (run row36653Orientation.signs 5 0xa052a2858210a0838150) = box36653_3_gram21_run0 :=
  box36653_3_gram21_run0_eq

private def box36653_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram21_run0 0 0 5 8 (-118754469714583) false).map Grid.toRows)
private def box36653_3_gram21_left : Option (Grid 11) := box36653_3_gram21_leftRows.map Grid.ofRows
private theorem box36653_3_gram21_left_eq : splitChild? row36653Orientation.signs box36653_3_gram21_run0 0 0 5 8 (-118754469714583) false = box36653_3_gram21_left := by decide +kernel

private def box36653_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram21_run0 0 0 5 8 (-118754469714583) true).map Grid.toRows)
private def box36653_3_gram21_right : Option (Grid 11) := box36653_3_gram21_rightRows.map Grid.ofRows
private theorem box36653_3_gram21_right_eq : splitChild? row36653Orientation.signs box36653_3_gram21_run0 0 0 5 8 (-118754469714583) true = box36653_3_gram21_right := by decide +kernel

private def box36653_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram21_left.bind (run row36653Orientation.signs 2 0xa08585a0))).map Grid.toRows)
private def box36653_3_gram22_run0 : Option (Grid 11) := box36653_3_gram22_run0Rows.map Grid.ofRows
private theorem box36653_3_gram22_run0_eq : (box36653_3_gram21_left.bind (run row36653Orientation.signs 2 0xa08585a0)) = box36653_3_gram22_run0 := by decide +kernel

private theorem box36653_3_gram22_run : box36653_3_gram21_left.bind (run row36653Orientation.signs 2 0xa08585a0) = box36653_3_gram22_run0 :=
  box36653_3_gram22_run0_eq

def box36653_3_gram22 : Tree 11 := .close 2 0xa08585a0
private theorem box36653_3_gram22_checked : box36653_3_gram22.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram21_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram22_run (by decide +kernel)

private def box36653_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram21_right.bind (run row36653Orientation.signs 2 0xa08585a0))).map Grid.toRows)
private def box36653_3_gram23_run0 : Option (Grid 11) := box36653_3_gram23_run0Rows.map Grid.ofRows
private theorem box36653_3_gram23_run0_eq : (box36653_3_gram21_right.bind (run row36653Orientation.signs 2 0xa08585a0)) = box36653_3_gram23_run0 := by decide +kernel

private theorem box36653_3_gram23_run : box36653_3_gram21_right.bind (run row36653Orientation.signs 2 0xa08585a0) = box36653_3_gram23_run0 :=
  box36653_3_gram23_run0_eq

def box36653_3_gram23 : Tree 11 := .close 2 0xa08585a0
private theorem box36653_3_gram23_checked : box36653_3_gram23.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram21_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram23_run (by decide +kernel)

def box36653_3_gram21 : Tree 11 := .split 5 0xa052a2858210a0838150 5 8 (-118754469714583) box36653_3_gram22 box36653_3_gram23
private theorem box36653_3_gram21_checked : box36653_3_gram21.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram19_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram21_run box36653_3_gram21_left_eq box36653_3_gram21_right_eq box36653_3_gram22_checked box36653_3_gram23_checked

def box36653_3_gram19 : Tree 11 := .split 1 0xa052 0 8 (67299320061414) box36653_3_gram20 box36653_3_gram21
private theorem box36653_3_gram19_checked : box36653_3_gram19.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram17_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram19_run box36653_3_gram19_left_eq box36653_3_gram19_right_eq box36653_3_gram20_checked box36653_3_gram21_checked

def box36653_3_gram17 : Tree 11 := .split 1 0xa285 0 5 (67299320061414) box36653_3_gram18 box36653_3_gram19
private theorem box36653_3_gram17_checked : box36653_3_gram17.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram13_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram17_run box36653_3_gram17_left_eq box36653_3_gram17_right_eq box36653_3_gram18_checked box36653_3_gram19_checked

def box36653_3_gram13 : Tree 11 := .split 1 0xa083 5 8 (-144482044541166) box36653_3_gram14 box36653_3_gram17
private theorem box36653_3_gram13_checked : box36653_3_gram13.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram9_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram13_run box36653_3_gram13_left_eq box36653_3_gram13_right_eq box36653_3_gram14_checked box36653_3_gram17_checked

def box36653_3_gram9 : Tree 11 := .split 2 0x31202150 0 8 (41571745234831) box36653_3_gram10 box36653_3_gram13
private theorem box36653_3_gram9_checked : box36653_3_gram9.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram9_run box36653_3_gram9_left_eq box36653_3_gram9_right_eq box36653_3_gram10_checked box36653_3_gram13_checked

def box36653_3_gram3 : Tree 11 := .split 0 0x0 0 5 (41571745234831) box36653_3_gram4 box36653_3_gram9
private theorem box36653_3_gram3_checked : box36653_3_gram3.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram3_run box36653_3_gram3_left_eq box36653_3_gram3_right_eq box36653_3_gram4_checked box36653_3_gram9_checked

private theorem box36653_3_gram24_run : box36653_3_gram2_right.bind (run row36653Orientation.signs 0 0x0) = box36653_3_gram2_right :=
  run_from_zero row36653Orientation.signs 0 box36653_3_gram2_right

private def box36653_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram2_right 0 0 5 8 (-41571745234832) false).map Grid.toRows)
private def box36653_3_gram24_left : Option (Grid 11) := box36653_3_gram24_leftRows.map Grid.ofRows
private theorem box36653_3_gram24_left_eq : splitChild? row36653Orientation.signs box36653_3_gram2_right 0 0 5 8 (-41571745234832) false = box36653_3_gram24_left := by decide +kernel

private def box36653_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram2_right 0 0 5 8 (-41571745234832) true).map Grid.toRows)
private def box36653_3_gram24_right : Option (Grid 11) := box36653_3_gram24_rightRows.map Grid.ofRows
private theorem box36653_3_gram24_right_eq : splitChild? row36653Orientation.signs box36653_3_gram2_right 0 0 5 8 (-41571745234832) true = box36653_3_gram24_right := by decide +kernel

private def box36653_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram24_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_3_gram25_run0 : Option (Grid 11) := box36653_3_gram25_run0Rows.map Grid.ofRows
private theorem box36653_3_gram25_run0_eq : (box36653_3_gram24_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_3_gram25_run0 := by decide +kernel

private theorem box36653_3_gram25_run : box36653_3_gram24_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_3_gram25_run0 :=
  box36653_3_gram25_run0_eq

private def box36653_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram25_run0 0 0 0 5 (41571745234831) false).map Grid.toRows)
private def box36653_3_gram25_left : Option (Grid 11) := box36653_3_gram25_leftRows.map Grid.ofRows
private theorem box36653_3_gram25_left_eq : splitChild? row36653Orientation.signs box36653_3_gram25_run0 0 0 0 5 (41571745234831) false = box36653_3_gram25_left := by decide +kernel

private def box36653_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram25_run0 0 0 0 5 (41571745234831) true).map Grid.toRows)
private def box36653_3_gram25_right : Option (Grid 11) := box36653_3_gram25_rightRows.map Grid.ofRows
private theorem box36653_3_gram25_right_eq : splitChild? row36653Orientation.signs box36653_3_gram25_run0 0 0 0 5 (41571745234831) true = box36653_3_gram25_right := by decide +kernel

private def box36653_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram25_left.bind (run row36653Orientation.signs 8 0x80a5a0658065a083a6538053a05260325361635065306520532061203120a6856053603250213260215065206053603250216085805321505320))).map Grid.toRows)
private def box36653_3_gram26_run0 : Option (Grid 11) := box36653_3_gram26_run0Rows.map Grid.ofRows
private theorem box36653_3_gram26_run0_eq : (box36653_3_gram25_left.bind (run row36653Orientation.signs 8 0x80a5a0658065a083a6538053a05260325361635065306520532061203120a6856053603250213260215065206053603250216085805321505320)) = box36653_3_gram26_run0 := by decide +kernel

private def box36653_3_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram26_run0.bind (run row36653Orientation.signs 8 0x80a5a0658065a083a6538053a05260325361635065306520532061203120a68560536032502132602150))).map Grid.toRows)
private def box36653_3_gram26_run8 : Option (Grid 11) := box36653_3_gram26_run8Rows.map Grid.ofRows
private theorem box36653_3_gram26_run8_eq : (box36653_3_gram26_run0.bind (run row36653Orientation.signs 8 0x80a5a0658065a083a6538053a05260325361635065306520532061203120a68560536032502132602150)) = box36653_3_gram26_run8 := by decide +kernel

private def box36653_3_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram26_run8.bind (run row36653Orientation.signs 8 0x80a5a0658065a083a6538053a052603253616350653065205320))).map Grid.toRows)
private def box36653_3_gram26_run16 : Option (Grid 11) := box36653_3_gram26_run16Rows.map Grid.ofRows
private theorem box36653_3_gram26_run16_eq : (box36653_3_gram26_run8.bind (run row36653Orientation.signs 8 0x80a5a0658065a083a6538053a052603253616350653065205320)) = box36653_3_gram26_run16 := by decide +kernel

private def box36653_3_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram26_run16.bind (run row36653Orientation.signs 5 0x80a5a0658065a083a653))).map Grid.toRows)
private def box36653_3_gram26_run24 : Option (Grid 11) := box36653_3_gram26_run24Rows.map Grid.ofRows
private theorem box36653_3_gram26_run24_eq : (box36653_3_gram26_run16.bind (run row36653Orientation.signs 5 0x80a5a0658065a083a653)) = box36653_3_gram26_run24 := by decide +kernel

private theorem box36653_3_gram26_run : box36653_3_gram25_left.bind (run row36653Orientation.signs 29 0x80a5a0658065a083a6538053a05260325361635065306520532061203120a6856053603250213260215065206053603250216085805321505320) = box36653_3_gram26_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x80a5a0658065a083a6538053a05260325361635065306520532061203120a6856053603250213260215065206053603250216085805321505320 box36653_3_gram26_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x80a5a0658065a083a6538053a05260325361635065306520532061203120a68560536032502132602150 box36653_3_gram26_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x80a5a0658065a083a6538053a052603253616350653065205320 box36653_3_gram26_run16_eq (box36653_3_gram26_run24_eq)))

def box36653_3_gram26 : Tree 11 := .close 29 0x80a5a0658065a083a6538053a05260325361635065306520532061203120a6856053603250213260215065206053603250216085805321505320
private theorem box36653_3_gram26_checked : box36653_3_gram26.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram25_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram26_run (by decide +kernel)

private def box36653_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram25_right.bind (run row36653Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box36653_3_gram27_run0 : Option (Grid 11) := box36653_3_gram27_run0Rows.map Grid.ofRows
private theorem box36653_3_gram27_run0_eq : (box36653_3_gram25_right.bind (run row36653Orientation.signs 2 0x31202150)) = box36653_3_gram27_run0 := by decide +kernel

private theorem box36653_3_gram27_run : box36653_3_gram25_right.bind (run row36653Orientation.signs 2 0x31202150) = box36653_3_gram27_run0 :=
  box36653_3_gram27_run0_eq

private def box36653_3_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram27_run0 0 0 0 8 (41571745234831) false).map Grid.toRows)
private def box36653_3_gram27_left : Option (Grid 11) := box36653_3_gram27_leftRows.map Grid.ofRows
private theorem box36653_3_gram27_left_eq : splitChild? row36653Orientation.signs box36653_3_gram27_run0 0 0 0 8 (41571745234831) false = box36653_3_gram27_left := by decide +kernel

private def box36653_3_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram27_run0 0 0 0 8 (41571745234831) true).map Grid.toRows)
private def box36653_3_gram27_right : Option (Grid 11) := box36653_3_gram27_rightRows.map Grid.ofRows
private theorem box36653_3_gram27_right_eq : splitChild? row36653Orientation.signs box36653_3_gram27_run0 0 0 0 8 (41571745234831) true = box36653_3_gram27_right := by decide +kernel

private def box36653_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram27_left.bind (run row36653Orientation.signs 8 0xa165a164a65364536153653254a1a18063505320321053a8a685a085a3653165a0526580612053a8a386a685a28560856532603282305320321031808150))).map Grid.toRows)
private def box36653_3_gram28_run0 : Option (Grid 11) := box36653_3_gram28_run0Rows.map Grid.ofRows
private theorem box36653_3_gram28_run0_eq : (box36653_3_gram27_left.bind (run row36653Orientation.signs 8 0xa165a164a65364536153653254a1a18063505320321053a8a685a085a3653165a0526580612053a8a386a685a28560856532603282305320321031808150)) = box36653_3_gram28_run0 := by decide +kernel

private def box36653_3_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram28_run0.bind (run row36653Orientation.signs 8 0xa165a164a65364536153653254a1a18063505320321053a8a685a085a3653165a0526580612053a8a386a685a285))).map Grid.toRows)
private def box36653_3_gram28_run8 : Option (Grid 11) := box36653_3_gram28_run8Rows.map Grid.ofRows
private theorem box36653_3_gram28_run8_eq : (box36653_3_gram28_run0.bind (run row36653Orientation.signs 8 0xa165a164a65364536153653254a1a18063505320321053a8a685a085a3653165a0526580612053a8a386a685a285)) = box36653_3_gram28_run8 := by decide +kernel

private def box36653_3_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram28_run8.bind (run row36653Orientation.signs 8 0xa165a164a65364536153653254a1a18063505320321053a8a685a085a365))).map Grid.toRows)
private def box36653_3_gram28_run16 : Option (Grid 11) := box36653_3_gram28_run16Rows.map Grid.ofRows
private theorem box36653_3_gram28_run16_eq : (box36653_3_gram28_run8.bind (run row36653Orientation.signs 8 0xa165a164a65364536153653254a1a18063505320321053a8a685a085a365)) = box36653_3_gram28_run16 := by decide +kernel

private def box36653_3_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram28_run16.bind (run row36653Orientation.signs 7 0xa165a164a65364536153653254a1))).map Grid.toRows)
private def box36653_3_gram28_run24 : Option (Grid 11) := box36653_3_gram28_run24Rows.map Grid.ofRows
private theorem box36653_3_gram28_run24_eq : (box36653_3_gram28_run16.bind (run row36653Orientation.signs 7 0xa165a164a65364536153653254a1)) = box36653_3_gram28_run24 := by decide +kernel

private theorem box36653_3_gram28_run : box36653_3_gram27_left.bind (run row36653Orientation.signs 31 0xa165a164a65364536153653254a1a18063505320321053a8a685a085a3653165a0526580612053a8a386a685a28560856532603282305320321031808150) = box36653_3_gram28_run24 :=
  run_from_eq row36653Orientation.signs 8 23 0xa165a164a65364536153653254a1a18063505320321053a8a685a085a3653165a0526580612053a8a386a685a28560856532603282305320321031808150 box36653_3_gram28_run0_eq (run_from_eq row36653Orientation.signs 8 15 0xa165a164a65364536153653254a1a18063505320321053a8a685a085a3653165a0526580612053a8a386a685a285 box36653_3_gram28_run8_eq (run_from_eq row36653Orientation.signs 8 7 0xa165a164a65364536153653254a1a18063505320321053a8a685a085a365 box36653_3_gram28_run16_eq (box36653_3_gram28_run24_eq)))

def box36653_3_gram28 : Tree 11 := .close 31 0xa165a164a65364536153653254a1a18063505320321053a8a685a085a3653165a0526580612053a8a386a685a28560856532603282305320321031808150
private theorem box36653_3_gram28_checked : box36653_3_gram28.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram27_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram28_run (by decide +kernel)

private theorem box36653_3_gram29_run : box36653_3_gram27_right.bind (run row36653Orientation.signs 0 0x0) = box36653_3_gram27_right :=
  run_from_zero row36653Orientation.signs 0 box36653_3_gram27_right

private def box36653_3_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram27_right 0 0 0 5 (67299320061414) false).map Grid.toRows)
private def box36653_3_gram29_left : Option (Grid 11) := box36653_3_gram29_leftRows.map Grid.ofRows
private theorem box36653_3_gram29_left_eq : splitChild? row36653Orientation.signs box36653_3_gram27_right 0 0 0 5 (67299320061414) false = box36653_3_gram29_left := by decide +kernel

private def box36653_3_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram27_right 0 0 0 5 (67299320061414) true).map Grid.toRows)
private def box36653_3_gram29_right : Option (Grid 11) := box36653_3_gram29_rightRows.map Grid.ofRows
private theorem box36653_3_gram29_right_eq : splitChild? row36653Orientation.signs box36653_3_gram27_right 0 0 0 5 (67299320061414) true = box36653_3_gram29_right := by decide +kernel

private def box36653_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram29_left.bind (run row36653Orientation.signs 8 0xa054a0835083a34254a143814081425140515480a180318032508150853053a850a880a5a385a0838053a052538053203210a2853180825081502150))).map Grid.toRows)
private def box36653_3_gram30_run0 : Option (Grid 11) := box36653_3_gram30_run0Rows.map Grid.ofRows
private theorem box36653_3_gram30_run0_eq : (box36653_3_gram29_left.bind (run row36653Orientation.signs 8 0xa054a0835083a34254a143814081425140515480a180318032508150853053a850a880a5a385a0838053a052538053203210a2853180825081502150)) = box36653_3_gram30_run0 := by decide +kernel

private def box36653_3_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram30_run0.bind (run row36653Orientation.signs 8 0xa054a0835083a34254a143814081425140515480a180318032508150853053a850a880a5a385a0838053a052))).map Grid.toRows)
private def box36653_3_gram30_run8 : Option (Grid 11) := box36653_3_gram30_run8Rows.map Grid.ofRows
private theorem box36653_3_gram30_run8_eq : (box36653_3_gram30_run0.bind (run row36653Orientation.signs 8 0xa054a0835083a34254a143814081425140515480a180318032508150853053a850a880a5a385a0838053a052)) = box36653_3_gram30_run8 := by decide +kernel

private def box36653_3_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram30_run8.bind (run row36653Orientation.signs 8 0xa054a0835083a34254a143814081425140515480a180318032508150))).map Grid.toRows)
private def box36653_3_gram30_run16 : Option (Grid 11) := box36653_3_gram30_run16Rows.map Grid.ofRows
private theorem box36653_3_gram30_run16_eq : (box36653_3_gram30_run8.bind (run row36653Orientation.signs 8 0xa054a0835083a34254a143814081425140515480a180318032508150)) = box36653_3_gram30_run16 := by decide +kernel

private def box36653_3_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram30_run16.bind (run row36653Orientation.signs 6 0xa054a0835083a34254a14381))).map Grid.toRows)
private def box36653_3_gram30_run24 : Option (Grid 11) := box36653_3_gram30_run24Rows.map Grid.ofRows
private theorem box36653_3_gram30_run24_eq : (box36653_3_gram30_run16.bind (run row36653Orientation.signs 6 0xa054a0835083a34254a14381)) = box36653_3_gram30_run24 := by decide +kernel

private theorem box36653_3_gram30_run : box36653_3_gram29_left.bind (run row36653Orientation.signs 30 0xa054a0835083a34254a143814081425140515480a180318032508150853053a850a880a5a385a0838053a052538053203210a2853180825081502150) = box36653_3_gram30_run24 :=
  run_from_eq row36653Orientation.signs 8 22 0xa054a0835083a34254a143814081425140515480a180318032508150853053a850a880a5a385a0838053a052538053203210a2853180825081502150 box36653_3_gram30_run0_eq (run_from_eq row36653Orientation.signs 8 14 0xa054a0835083a34254a143814081425140515480a180318032508150853053a850a880a5a385a0838053a052 box36653_3_gram30_run8_eq (run_from_eq row36653Orientation.signs 8 6 0xa054a0835083a34254a143814081425140515480a180318032508150 box36653_3_gram30_run16_eq (box36653_3_gram30_run24_eq)))

def box36653_3_gram30 : Tree 11 := .close 30 0xa054a0835083a34254a143814081425140515480a180318032508150853053a850a880a5a385a0838053a052538053203210a2853180825081502150
private theorem box36653_3_gram30_checked : box36653_3_gram30.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram29_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram30_run (by decide +kernel)

private def box36653_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram29_right.bind (run row36653Orientation.signs 8 0xa052538053203210a285318082508150))).map Grid.toRows)
private def box36653_3_gram31_run0 : Option (Grid 11) := box36653_3_gram31_run0Rows.map Grid.ofRows
private theorem box36653_3_gram31_run0_eq : (box36653_3_gram29_right.bind (run row36653Orientation.signs 8 0xa052538053203210a285318082508150)) = box36653_3_gram31_run0 := by decide +kernel

private theorem box36653_3_gram31_run : box36653_3_gram29_right.bind (run row36653Orientation.signs 8 0xa052538053203210a285318082508150) = box36653_3_gram31_run0 :=
  box36653_3_gram31_run0_eq

private def box36653_3_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram31_run0 0 0 0 8 (67299320061414) false).map Grid.toRows)
private def box36653_3_gram31_left : Option (Grid 11) := box36653_3_gram31_leftRows.map Grid.ofRows
private theorem box36653_3_gram31_left_eq : splitChild? row36653Orientation.signs box36653_3_gram31_run0 0 0 0 8 (67299320061414) false = box36653_3_gram31_left := by decide +kernel

private def box36653_3_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram31_run0 0 0 0 8 (67299320061414) true).map Grid.toRows)
private def box36653_3_gram31_right : Option (Grid 11) := box36653_3_gram31_rightRows.map Grid.ofRows
private theorem box36653_3_gram31_right_eq : splitChild? row36653Orientation.signs box36653_3_gram31_run0 0 0 0 8 (67299320061414) true = box36653_3_gram31_right := by decide +kernel

private def box36653_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram31_left.bind (run row36653Orientation.signs 8 0xa43143a031a0a3804380a1803180815080a5a085a08340515480))).map Grid.toRows)
private def box36653_3_gram32_run0 : Option (Grid 11) := box36653_3_gram32_run0Rows.map Grid.ofRows
private theorem box36653_3_gram32_run0_eq : (box36653_3_gram31_left.bind (run row36653Orientation.signs 8 0xa43143a031a0a3804380a1803180815080a5a085a08340515480)) = box36653_3_gram32_run0 := by decide +kernel

private def box36653_3_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram32_run0.bind (run row36653Orientation.signs 5 0xa43143a031a0a3804380))).map Grid.toRows)
private def box36653_3_gram32_run8 : Option (Grid 11) := box36653_3_gram32_run8Rows.map Grid.ofRows
private theorem box36653_3_gram32_run8_eq : (box36653_3_gram32_run0.bind (run row36653Orientation.signs 5 0xa43143a031a0a3804380)) = box36653_3_gram32_run8 := by decide +kernel

private theorem box36653_3_gram32_run : box36653_3_gram31_left.bind (run row36653Orientation.signs 13 0xa43143a031a0a3804380a1803180815080a5a085a08340515480) = box36653_3_gram32_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0xa43143a031a0a3804380a1803180815080a5a085a08340515480 box36653_3_gram32_run0_eq (box36653_3_gram32_run8_eq)

def box36653_3_gram32 : Tree 11 := .close 13 0xa43143a031a0a3804380a1803180815080a5a085a08340515480
private theorem box36653_3_gram32_checked : box36653_3_gram32.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram31_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram32_run (by decide +kernel)

private def box36653_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram31_right.bind (run row36653Orientation.signs 4 0x53a8a38553808530))).map Grid.toRows)
private def box36653_3_gram33_run0 : Option (Grid 11) := box36653_3_gram33_run0Rows.map Grid.ofRows
private theorem box36653_3_gram33_run0_eq : (box36653_3_gram31_right.bind (run row36653Orientation.signs 4 0x53a8a38553808530)) = box36653_3_gram33_run0 := by decide +kernel

private theorem box36653_3_gram33_run : box36653_3_gram31_right.bind (run row36653Orientation.signs 4 0x53a8a38553808530) = box36653_3_gram33_run0 :=
  box36653_3_gram33_run0_eq

def box36653_3_gram33 : Tree 11 := .close 4 0x53a8a38553808530
private theorem box36653_3_gram33_checked : box36653_3_gram33.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram31_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram33_run (by decide +kernel)

def box36653_3_gram31 : Tree 11 := .split 8 0xa052538053203210a285318082508150 0 8 (67299320061414) box36653_3_gram32 box36653_3_gram33
private theorem box36653_3_gram31_checked : box36653_3_gram31.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram29_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram31_run box36653_3_gram31_left_eq box36653_3_gram31_right_eq box36653_3_gram32_checked box36653_3_gram33_checked

def box36653_3_gram29 : Tree 11 := .split 0 0x0 0 5 (67299320061414) box36653_3_gram30 box36653_3_gram31
private theorem box36653_3_gram29_checked : box36653_3_gram29.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram27_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram29_run box36653_3_gram29_left_eq box36653_3_gram29_right_eq box36653_3_gram30_checked box36653_3_gram31_checked

def box36653_3_gram27 : Tree 11 := .split 2 0x31202150 0 8 (41571745234831) box36653_3_gram28 box36653_3_gram29
private theorem box36653_3_gram27_checked : box36653_3_gram27.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram25_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram27_run box36653_3_gram27_left_eq box36653_3_gram27_right_eq box36653_3_gram28_checked box36653_3_gram29_checked

def box36653_3_gram25 : Tree 11 := .split 1 0x53a8 0 5 (41571745234831) box36653_3_gram26 box36653_3_gram27
private theorem box36653_3_gram25_checked : box36653_3_gram25.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram24_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram25_run box36653_3_gram25_left_eq box36653_3_gram25_right_eq box36653_3_gram26_checked box36653_3_gram27_checked

private def box36653_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram24_right.bind (run row36653Orientation.signs 2 0x53a8a285))).map Grid.toRows)
private def box36653_3_gram34_run0 : Option (Grid 11) := box36653_3_gram34_run0Rows.map Grid.ofRows
private theorem box36653_3_gram34_run0_eq : (box36653_3_gram24_right.bind (run row36653Orientation.signs 2 0x53a8a285)) = box36653_3_gram34_run0 := by decide +kernel

private theorem box36653_3_gram34_run : box36653_3_gram24_right.bind (run row36653Orientation.signs 2 0x53a8a285) = box36653_3_gram34_run0 :=
  box36653_3_gram34_run0_eq

private def box36653_3_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram34_run0 0 0 0 5 (41571745234831) false).map Grid.toRows)
private def box36653_3_gram34_left : Option (Grid 11) := box36653_3_gram34_leftRows.map Grid.ofRows
private theorem box36653_3_gram34_left_eq : splitChild? row36653Orientation.signs box36653_3_gram34_run0 0 0 0 5 (41571745234831) false = box36653_3_gram34_left := by decide +kernel

private def box36653_3_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram34_run0 0 0 0 5 (41571745234831) true).map Grid.toRows)
private def box36653_3_gram34_right : Option (Grid 11) := box36653_3_gram34_rightRows.map Grid.ofRows
private theorem box36653_3_gram34_right_eq : splitChild? row36653Orientation.signs box36653_3_gram34_run0 0 0 0 5 (41571745234831) true = box36653_3_gram34_right := by decide +kernel

private def box36653_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram34_left.bind (run row36653Orientation.signs 8 0xa0838053a3615361a0516350a1506530652061203120321031658065a08380536053a0526032a361a251536032606350215065206120a28580656053a1526032a251502153603260825021506520532031203210a28560536582a1526032a2515021318082508150215053203120a15250212150))).map Grid.toRows)
private def box36653_3_gram35_run0 : Option (Grid 11) := box36653_3_gram35_run0Rows.map Grid.ofRows
private theorem box36653_3_gram35_run0_eq : (box36653_3_gram34_left.bind (run row36653Orientation.signs 8 0xa0838053a3615361a0516350a1506530652061203120321031658065a08380536053a0526032a361a251536032606350215065206120a28580656053a1526032a251502153603260825021506520532031203210a28560536582a1526032a2515021318082508150215053203120a15250212150)) = box36653_3_gram35_run0 := by decide +kernel

private def box36653_3_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram35_run0.bind (run row36653Orientation.signs 8 0xa0838053a3615361a0516350a1506530652061203120321031658065a08380536053a0526032a361a251536032606350215065206120a28580656053a1526032a251502153603260825021506520532031203210a28560536582a1526032a25150213180))).map Grid.toRows)
private def box36653_3_gram35_run8 : Option (Grid 11) := box36653_3_gram35_run8Rows.map Grid.ofRows
private theorem box36653_3_gram35_run8_eq : (box36653_3_gram35_run0.bind (run row36653Orientation.signs 8 0xa0838053a3615361a0516350a1506530652061203120321031658065a08380536053a0526032a361a251536032606350215065206120a28580656053a1526032a251502153603260825021506520532031203210a28560536582a1526032a25150213180)) = box36653_3_gram35_run8 := by decide +kernel

private def box36653_3_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram35_run8.bind (run row36653Orientation.signs 8 0xa0838053a3615361a0516350a1506530652061203120321031658065a08380536053a0526032a361a251536032606350215065206120a28580656053a1526032a251502153603260825021506520532031203210))).map Grid.toRows)
private def box36653_3_gram35_run16 : Option (Grid 11) := box36653_3_gram35_run16Rows.map Grid.ofRows
private theorem box36653_3_gram35_run16_eq : (box36653_3_gram35_run8.bind (run row36653Orientation.signs 8 0xa0838053a3615361a0516350a1506530652061203120321031658065a08380536053a0526032a361a251536032606350215065206120a28580656053a1526032a251502153603260825021506520532031203210)) = box36653_3_gram35_run16 := by decide +kernel

private def box36653_3_gram35_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram35_run16.bind (run row36653Orientation.signs 8 0xa0838053a3615361a0516350a1506530652061203120321031658065a08380536053a0526032a361a251536032606350215065206120a28580656053a1526032a2515021))).map Grid.toRows)
private def box36653_3_gram35_run24 : Option (Grid 11) := box36653_3_gram35_run24Rows.map Grid.ofRows
private theorem box36653_3_gram35_run24_eq : (box36653_3_gram35_run16.bind (run row36653Orientation.signs 8 0xa0838053a3615361a0516350a1506530652061203120321031658065a08380536053a0526032a361a251536032606350215065206120a28580656053a1526032a2515021)) = box36653_3_gram35_run24 := by decide +kernel

private def box36653_3_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram35_run24.bind (run row36653Orientation.signs 8 0xa0838053a3615361a0516350a1506530652061203120321031658065a08380536053a0526032a361a25153603260635021506520))).map Grid.toRows)
private def box36653_3_gram35_run32 : Option (Grid 11) := box36653_3_gram35_run32Rows.map Grid.ofRows
private theorem box36653_3_gram35_run32_eq : (box36653_3_gram35_run24.bind (run row36653Orientation.signs 8 0xa0838053a3615361a0516350a1506530652061203120321031658065a08380536053a0526032a361a25153603260635021506520)) = box36653_3_gram35_run32 := by decide +kernel

private def box36653_3_gram35_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram35_run32.bind (run row36653Orientation.signs 8 0xa0838053a3615361a0516350a1506530652061203120321031658065a08380536053a052))).map Grid.toRows)
private def box36653_3_gram35_run40 : Option (Grid 11) := box36653_3_gram35_run40Rows.map Grid.ofRows
private theorem box36653_3_gram35_run40_eq : (box36653_3_gram35_run32.bind (run row36653Orientation.signs 8 0xa0838053a3615361a0516350a1506530652061203120321031658065a08380536053a052)) = box36653_3_gram35_run40 := by decide +kernel

private def box36653_3_gram35_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram35_run40.bind (run row36653Orientation.signs 8 0xa0838053a3615361a0516350a150653065206120))).map Grid.toRows)
private def box36653_3_gram35_run48 : Option (Grid 11) := box36653_3_gram35_run48Rows.map Grid.ofRows
private theorem box36653_3_gram35_run48_eq : (box36653_3_gram35_run40.bind (run row36653Orientation.signs 8 0xa0838053a3615361a0516350a150653065206120)) = box36653_3_gram35_run48 := by decide +kernel

private def box36653_3_gram35_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram35_run48.bind (run row36653Orientation.signs 2 0xa0838053))).map Grid.toRows)
private def box36653_3_gram35_run56 : Option (Grid 11) := box36653_3_gram35_run56Rows.map Grid.ofRows
private theorem box36653_3_gram35_run56_eq : (box36653_3_gram35_run48.bind (run row36653Orientation.signs 2 0xa0838053)) = box36653_3_gram35_run56 := by decide +kernel

private theorem box36653_3_gram35_run : box36653_3_gram34_left.bind (run row36653Orientation.signs 58 0xa0838053a3615361a0516350a1506530652061203120321031658065a08380536053a0526032a361a251536032606350215065206120a28580656053a1526032a251502153603260825021506520532031203210a28560536582a1526032a2515021318082508150215053203120a15250212150) = box36653_3_gram35_run56 :=
  run_from_eq row36653Orientation.signs 8 50 0xa0838053a3615361a0516350a1506530652061203120321031658065a08380536053a0526032a361a251536032606350215065206120a28580656053a1526032a251502153603260825021506520532031203210a28560536582a1526032a2515021318082508150215053203120a15250212150 box36653_3_gram35_run0_eq (run_from_eq row36653Orientation.signs 8 42 0xa0838053a3615361a0516350a1506530652061203120321031658065a08380536053a0526032a361a251536032606350215065206120a28580656053a1526032a251502153603260825021506520532031203210a28560536582a1526032a25150213180 box36653_3_gram35_run8_eq (run_from_eq row36653Orientation.signs 8 34 0xa0838053a3615361a0516350a1506530652061203120321031658065a08380536053a0526032a361a251536032606350215065206120a28580656053a1526032a251502153603260825021506520532031203210 box36653_3_gram35_run16_eq (run_from_eq row36653Orientation.signs 8 26 0xa0838053a3615361a0516350a1506530652061203120321031658065a08380536053a0526032a361a251536032606350215065206120a28580656053a1526032a2515021 box36653_3_gram35_run24_eq (run_from_eq row36653Orientation.signs 8 18 0xa0838053a3615361a0516350a1506530652061203120321031658065a08380536053a0526032a361a25153603260635021506520 box36653_3_gram35_run32_eq (run_from_eq row36653Orientation.signs 8 10 0xa0838053a3615361a0516350a1506530652061203120321031658065a08380536053a052 box36653_3_gram35_run40_eq (run_from_eq row36653Orientation.signs 8 2 0xa0838053a3615361a0516350a150653065206120 box36653_3_gram35_run48_eq (box36653_3_gram35_run56_eq)))))))

def box36653_3_gram35 : Tree 11 := .close 58 0xa0838053a3615361a0516350a1506530652061203120321031658065a08380536053a0526032a361a251536032606350215065206120a28580656053a1526032a251502153603260825021506520532031203210a28560536582a1526032a2515021318082508150215053203120a15250212150
private theorem box36653_3_gram35_checked : box36653_3_gram35.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram34_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram35_run (by decide +kernel)

private def box36653_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram34_right.bind (run row36653Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box36653_3_gram36_run0 : Option (Grid 11) := box36653_3_gram36_run0Rows.map Grid.ofRows
private theorem box36653_3_gram36_run0_eq : (box36653_3_gram34_right.bind (run row36653Orientation.signs 2 0x31202150)) = box36653_3_gram36_run0 := by decide +kernel

private theorem box36653_3_gram36_run : box36653_3_gram34_right.bind (run row36653Orientation.signs 2 0x31202150) = box36653_3_gram36_run0 :=
  box36653_3_gram36_run0_eq

private def box36653_3_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram36_run0 0 0 0 8 (41571745234831) false).map Grid.toRows)
private def box36653_3_gram36_left : Option (Grid 11) := box36653_3_gram36_leftRows.map Grid.ofRows
private theorem box36653_3_gram36_left_eq : splitChild? row36653Orientation.signs box36653_3_gram36_run0 0 0 0 8 (41571745234831) false = box36653_3_gram36_left := by decide +kernel

private def box36653_3_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram36_run0 0 0 0 8 (41571745234831) true).map Grid.toRows)
private def box36653_3_gram36_right : Option (Grid 11) := box36653_3_gram36_rightRows.map Grid.ofRows
private theorem box36653_3_gram36_right_eq : splitChild? row36653Orientation.signs box36653_3_gram36_run0 0 0 0 8 (41571745234831) true = box36653_3_gram36_right := by decide +kernel

private def box36653_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram36_left.bind (run row36653Orientation.signs 8 0xa054a083a052a34254a1a45142514051548043808065a15465326032405154803210408131808150))).map Grid.toRows)
private def box36653_3_gram37_run0 : Option (Grid 11) := box36653_3_gram37_run0Rows.map Grid.ofRows
private theorem box36653_3_gram37_run0_eq : (box36653_3_gram36_left.bind (run row36653Orientation.signs 8 0xa054a083a052a34254a1a45142514051548043808065a15465326032405154803210408131808150)) = box36653_3_gram37_run0 := by decide +kernel

private def box36653_3_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram37_run0.bind (run row36653Orientation.signs 8 0xa054a083a052a34254a1a45142514051548043808065a154))).map Grid.toRows)
private def box36653_3_gram37_run8 : Option (Grid 11) := box36653_3_gram37_run8Rows.map Grid.ofRows
private theorem box36653_3_gram37_run8_eq : (box36653_3_gram37_run0.bind (run row36653Orientation.signs 8 0xa054a083a052a34254a1a45142514051548043808065a154)) = box36653_3_gram37_run8 := by decide +kernel

private def box36653_3_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram37_run8.bind (run row36653Orientation.signs 4 0xa054a083a052a342))).map Grid.toRows)
private def box36653_3_gram37_run16 : Option (Grid 11) := box36653_3_gram37_run16Rows.map Grid.ofRows
private theorem box36653_3_gram37_run16_eq : (box36653_3_gram37_run8.bind (run row36653Orientation.signs 4 0xa054a083a052a342)) = box36653_3_gram37_run16 := by decide +kernel

private theorem box36653_3_gram37_run : box36653_3_gram36_left.bind (run row36653Orientation.signs 20 0xa054a083a052a34254a1a45142514051548043808065a15465326032405154803210408131808150) = box36653_3_gram37_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0xa054a083a052a34254a1a45142514051548043808065a15465326032405154803210408131808150 box36653_3_gram37_run0_eq (run_from_eq row36653Orientation.signs 8 4 0xa054a083a052a34254a1a45142514051548043808065a154 box36653_3_gram37_run8_eq (box36653_3_gram37_run16_eq))

def box36653_3_gram37 : Tree 11 := .close 20 0xa054a083a052a34254a1a45142514051548043808065a15465326032405154803210408131808150
private theorem box36653_3_gram37_checked : box36653_3_gram37.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram36_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram37_run (by decide +kernel)

private def box36653_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram36_right.bind (run row36653Orientation.signs 8 0x20a550a4a254a083426354a1a451425154a04380a450a340a2403240a054a0834263643254a142514051548043806450a3856085a154a0526532603240515480538053203210658240515480318082508150))).map Grid.toRows)
private def box36653_3_gram38_run0 : Option (Grid 11) := box36653_3_gram38_run0Rows.map Grid.ofRows
private theorem box36653_3_gram38_run0_eq : (box36653_3_gram36_right.bind (run row36653Orientation.signs 8 0x20a550a4a254a083426354a1a451425154a04380a450a340a2403240a054a0834263643254a142514051548043806450a3856085a154a0526532603240515480538053203210658240515480318082508150)) = box36653_3_gram38_run0 := by decide +kernel

private def box36653_3_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram38_run0.bind (run row36653Orientation.signs 8 0x20a550a4a254a083426354a1a451425154a04380a450a340a2403240a054a0834263643254a142514051548043806450a3856085a154a05265326032405154805380))).map Grid.toRows)
private def box36653_3_gram38_run8 : Option (Grid 11) := box36653_3_gram38_run8Rows.map Grid.ofRows
private theorem box36653_3_gram38_run8_eq : (box36653_3_gram38_run0.bind (run row36653Orientation.signs 8 0x20a550a4a254a083426354a1a451425154a04380a450a340a2403240a054a0834263643254a142514051548043806450a3856085a154a05265326032405154805380)) = box36653_3_gram38_run8 := by decide +kernel

private def box36653_3_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram38_run8.bind (run row36653Orientation.signs 8 0x20a550a4a254a083426354a1a451425154a04380a450a340a2403240a054a0834263643254a142514051548043806450a385))).map Grid.toRows)
private def box36653_3_gram38_run16 : Option (Grid 11) := box36653_3_gram38_run16Rows.map Grid.ofRows
private theorem box36653_3_gram38_run16_eq : (box36653_3_gram38_run8.bind (run row36653Orientation.signs 8 0x20a550a4a254a083426354a1a451425154a04380a450a340a2403240a054a0834263643254a142514051548043806450a385)) = box36653_3_gram38_run16 := by decide +kernel

private def box36653_3_gram38_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram38_run16.bind (run row36653Orientation.signs 8 0x20a550a4a254a083426354a1a451425154a04380a450a340a2403240a054a0834263))).map Grid.toRows)
private def box36653_3_gram38_run24 : Option (Grid 11) := box36653_3_gram38_run24Rows.map Grid.ofRows
private theorem box36653_3_gram38_run24_eq : (box36653_3_gram38_run16.bind (run row36653Orientation.signs 8 0x20a550a4a254a083426354a1a451425154a04380a450a340a2403240a054a0834263)) = box36653_3_gram38_run24 := by decide +kernel

private def box36653_3_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram38_run24.bind (run row36653Orientation.signs 8 0x20a550a4a254a083426354a1a451425154a0))).map Grid.toRows)
private def box36653_3_gram38_run32 : Option (Grid 11) := box36653_3_gram38_run32Rows.map Grid.ofRows
private theorem box36653_3_gram38_run32_eq : (box36653_3_gram38_run24.bind (run row36653Orientation.signs 8 0x20a550a4a254a083426354a1a451425154a0)) = box36653_3_gram38_run32 := by decide +kernel

private def box36653_3_gram38_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram38_run32.bind (run row36653Orientation.signs 1 0x20a5))).map Grid.toRows)
private def box36653_3_gram38_run40 : Option (Grid 11) := box36653_3_gram38_run40Rows.map Grid.ofRows
private theorem box36653_3_gram38_run40_eq : (box36653_3_gram38_run32.bind (run row36653Orientation.signs 1 0x20a5)) = box36653_3_gram38_run40 := by decide +kernel

private theorem box36653_3_gram38_run : box36653_3_gram36_right.bind (run row36653Orientation.signs 41 0x20a550a4a254a083426354a1a451425154a04380a450a340a2403240a054a0834263643254a142514051548043806450a3856085a154a0526532603240515480538053203210658240515480318082508150) = box36653_3_gram38_run40 :=
  run_from_eq row36653Orientation.signs 8 33 0x20a550a4a254a083426354a1a451425154a04380a450a340a2403240a054a0834263643254a142514051548043806450a3856085a154a0526532603240515480538053203210658240515480318082508150 box36653_3_gram38_run0_eq (run_from_eq row36653Orientation.signs 8 25 0x20a550a4a254a083426354a1a451425154a04380a450a340a2403240a054a0834263643254a142514051548043806450a3856085a154a05265326032405154805380 box36653_3_gram38_run8_eq (run_from_eq row36653Orientation.signs 8 17 0x20a550a4a254a083426354a1a451425154a04380a450a340a2403240a054a0834263643254a142514051548043806450a385 box36653_3_gram38_run16_eq (run_from_eq row36653Orientation.signs 8 9 0x20a550a4a254a083426354a1a451425154a04380a450a340a2403240a054a0834263 box36653_3_gram38_run24_eq (run_from_eq row36653Orientation.signs 8 1 0x20a550a4a254a083426354a1a451425154a0 box36653_3_gram38_run32_eq (box36653_3_gram38_run40_eq)))))

def box36653_3_gram38 : Tree 11 := .close 41 0x20a550a4a254a083426354a1a451425154a04380a450a340a2403240a054a0834263643254a142514051548043806450a3856085a154a0526532603240515480538053203210658240515480318082508150
private theorem box36653_3_gram38_checked : box36653_3_gram38.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram36_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram38_run (by decide +kernel)

def box36653_3_gram36 : Tree 11 := .split 2 0x31202150 0 8 (41571745234831) box36653_3_gram37 box36653_3_gram38
private theorem box36653_3_gram36_checked : box36653_3_gram36.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram34_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram36_run box36653_3_gram36_left_eq box36653_3_gram36_right_eq box36653_3_gram37_checked box36653_3_gram38_checked

def box36653_3_gram34 : Tree 11 := .split 2 0x53a8a285 0 5 (41571745234831) box36653_3_gram35 box36653_3_gram36
private theorem box36653_3_gram34_checked : box36653_3_gram34.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram24_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram34_run box36653_3_gram34_left_eq box36653_3_gram34_right_eq box36653_3_gram35_checked box36653_3_gram36_checked

def box36653_3_gram24 : Tree 11 := .split 0 0x0 5 8 (-41571745234832) box36653_3_gram25 box36653_3_gram34
private theorem box36653_3_gram24_checked : box36653_3_gram24.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram24_run box36653_3_gram24_left_eq box36653_3_gram24_right_eq box36653_3_gram25_checked box36653_3_gram34_checked

def box36653_3_gram2 : Tree 11 := .split 0 0x0 5 8 (-93026894887999) box36653_3_gram3 box36653_3_gram24
theorem box36653_3_gram2_checked : box36653_3_gram2.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram2_run box36653_3_gram2_left_eq box36653_3_gram2_right_eq box36653_3_gram3_checked box36653_3_gram24_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
