module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27014Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27014Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27014 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27014_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27014Pattern row27014Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box27014_9_start : Option (Grid 12) := box27014_9_startRows.map Grid.ofRows
private theorem box27014_9_start_eq : (some (angleStart row27014Pattern row27014Cuts (207112806300908, 207482242207841))) = box27014_9_start := by decide +kernel

private def box27014_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_9_start.bind (run row27014Orientation.signs 9 0x541092b7b287502121507182615260525021))).map Grid.toRows)
private def box27014_9_gram0_run0 : Option (Grid 12) := box27014_9_gram0_run0Rows.map Grid.ofRows
private theorem box27014_9_gram0_run0_eq : (box27014_9_start.bind (run row27014Orientation.signs 9 0x541092b7b287502121507182615260525021)) = box27014_9_gram0_run0 := by decide +kernel

private theorem box27014_9_gram0_run : box27014_9_start.bind (run row27014Orientation.signs 9 0x541092b7b287502121507182615260525021) = box27014_9_gram0_run0 :=
  box27014_9_gram0_run0_eq

private def box27014_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_9_gram0_run0 0 0 4 6 (-115399824534878) false).map Grid.toRows)
private def box27014_9_gram0_left : Option (Grid 12) := box27014_9_gram0_leftRows.map Grid.ofRows
private theorem box27014_9_gram0_left_eq : splitChild? row27014Orientation.signs box27014_9_gram0_run0 0 0 4 6 (-115399824534878) false = box27014_9_gram0_left := by decide +kernel

private def box27014_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_9_gram0_run0 0 0 4 6 (-115399824534878) true).map Grid.toRows)
private def box27014_9_gram0_right : Option (Grid 12) := box27014_9_gram0_rightRows.map Grid.ofRows
private theorem box27014_9_gram0_right_eq : splitChild? row27014Orientation.signs box27014_9_gram0_run0 0 0 4 6 (-115399824534878) true = box27014_9_gram0_right := by decide +kernel

private theorem box27014_9_gram1_run : box27014_9_gram0_left.bind (run row27014Orientation.signs 0 0x0) = box27014_9_gram0_left :=
  run_from_zero row27014Orientation.signs 0 box27014_9_gram0_left

private def box27014_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_9_gram0_left 0 0 0 6 (116428127277675) false).map Grid.toRows)
private def box27014_9_gram1_left : Option (Grid 12) := box27014_9_gram1_leftRows.map Grid.ofRows
private theorem box27014_9_gram1_left_eq : splitChild? row27014Orientation.signs box27014_9_gram0_left 0 0 0 6 (116428127277675) false = box27014_9_gram1_left := by decide +kernel

private def box27014_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_9_gram0_left 0 0 0 6 (116428127277675) true).map Grid.toRows)
private def box27014_9_gram1_right : Option (Grid 12) := box27014_9_gram1_rightRows.map Grid.ofRows
private theorem box27014_9_gram1_right_eq : splitChild? row27014Orientation.signs box27014_9_gram0_left 0 0 0 6 (116428127277675) true = box27014_9_gram1_right := by decide +kernel

private theorem box27014_9_gram2_run : box27014_9_gram1_left.bind (run row27014Orientation.signs 0 0x0) = box27014_9_gram1_left :=
  run_from_zero row27014Orientation.signs 0 box27014_9_gram1_left

private def box27014_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_9_gram1_left 0 0 4 6 (-161441033371360) false).map Grid.toRows)
private def box27014_9_gram2_left : Option (Grid 12) := box27014_9_gram2_leftRows.map Grid.ofRows
private theorem box27014_9_gram2_left_eq : splitChild? row27014Orientation.signs box27014_9_gram1_left 0 0 4 6 (-161441033371360) false = box27014_9_gram2_left := by decide +kernel

private def box27014_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_9_gram1_left 0 0 4 6 (-161441033371360) true).map Grid.toRows)
private def box27014_9_gram2_right : Option (Grid 12) := box27014_9_gram2_rightRows.map Grid.ofRows
private theorem box27014_9_gram2_right_eq : splitChild? row27014Orientation.signs box27014_9_gram1_left 0 0 4 6 (-161441033371360) true = box27014_9_gram2_right := by decide +kernel

private def box27014_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_9_gram2_left.bind (run row27014Orientation.signs 1 0x6394))).map Grid.toRows)
private def box27014_9_gram3_run0 : Option (Grid 12) := box27014_9_gram3_run0Rows.map Grid.ofRows
private theorem box27014_9_gram3_run0_eq : (box27014_9_gram2_left.bind (run row27014Orientation.signs 1 0x6394)) = box27014_9_gram3_run0 := by decide +kernel

private theorem box27014_9_gram3_run : box27014_9_gram2_left.bind (run row27014Orientation.signs 1 0x6394) = box27014_9_gram3_run0 :=
  box27014_9_gram3_run0_eq

private def box27014_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_9_gram3_run0 0 0 0 6 (72883719129266) false).map Grid.toRows)
private def box27014_9_gram3_left : Option (Grid 12) := box27014_9_gram3_leftRows.map Grid.ofRows
private theorem box27014_9_gram3_left_eq : splitChild? row27014Orientation.signs box27014_9_gram3_run0 0 0 0 6 (72883719129266) false = box27014_9_gram3_left := by decide +kernel

private def box27014_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_9_gram3_run0 0 0 0 6 (72883719129266) true).map Grid.toRows)
private def box27014_9_gram3_right : Option (Grid 12) := box27014_9_gram3_rightRows.map Grid.ofRows
private theorem box27014_9_gram3_right_eq : splitChild? row27014Orientation.signs box27014_9_gram3_run0 0 0 0 6 (72883719129266) true = box27014_9_gram3_right := by decide +kernel

private def box27014_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_9_gram3_left.bind (run row27014Orientation.signs 3 0x631090626140))).map Grid.toRows)
private def box27014_9_gram4_run0 : Option (Grid 12) := box27014_9_gram4_run0Rows.map Grid.ofRows
private theorem box27014_9_gram4_run0_eq : (box27014_9_gram3_left.bind (run row27014Orientation.signs 3 0x631090626140)) = box27014_9_gram4_run0 := by decide +kernel

private theorem box27014_9_gram4_run : box27014_9_gram3_left.bind (run row27014Orientation.signs 3 0x631090626140) = box27014_9_gram4_run0 :=
  box27014_9_gram4_run0_eq

private def box27014_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_9_gram4_run0 0 0 4 6 (-184461637789601) false).map Grid.toRows)
private def box27014_9_gram4_left : Option (Grid 12) := box27014_9_gram4_leftRows.map Grid.ofRows
private theorem box27014_9_gram4_left_eq : splitChild? row27014Orientation.signs box27014_9_gram4_run0 0 0 4 6 (-184461637789601) false = box27014_9_gram4_left := by decide +kernel

private def box27014_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_9_gram4_run0 0 0 4 6 (-184461637789601) true).map Grid.toRows)
private def box27014_9_gram4_right : Option (Grid 12) := box27014_9_gram4_rightRows.map Grid.ofRows
private theorem box27014_9_gram4_right_eq : splitChild? row27014Orientation.signs box27014_9_gram4_run0 0 0 4 6 (-184461637789601) true = box27014_9_gram4_right := by decide +kernel

private def box27014_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_9_gram4_left.bind (run row27014Orientation.signs 5 0x60949064904393646340))).map Grid.toRows)
private def box27014_9_gram5_run0 : Option (Grid 12) := box27014_9_gram5_run0Rows.map Grid.ofRows
private theorem box27014_9_gram5_run0_eq : (box27014_9_gram4_left.bind (run row27014Orientation.signs 5 0x60949064904393646340)) = box27014_9_gram5_run0 := by decide +kernel

private theorem box27014_9_gram5_run : box27014_9_gram4_left.bind (run row27014Orientation.signs 5 0x60949064904393646340) = box27014_9_gram5_run0 :=
  box27014_9_gram5_run0_eq

def box27014_9_gram5 : Tree 12 := .close 5 0x60949064904393646340
private theorem box27014_9_gram5_checked : box27014_9_gram5.checkToFrom row27014Orientation.signs (fun _ => false) box27014_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box27014_9_gram5_run (by decide +kernel)

private def box27014_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_9_gram4_right.bind (run row27014Orientation.signs 5 0x60949064904393646340))).map Grid.toRows)
private def box27014_9_gram6_run0 : Option (Grid 12) := box27014_9_gram6_run0Rows.map Grid.ofRows
private theorem box27014_9_gram6_run0_eq : (box27014_9_gram4_right.bind (run row27014Orientation.signs 5 0x60949064904393646340)) = box27014_9_gram6_run0 := by decide +kernel

private theorem box27014_9_gram6_run : box27014_9_gram4_right.bind (run row27014Orientation.signs 5 0x60949064904393646340) = box27014_9_gram6_run0 :=
  box27014_9_gram6_run0_eq

def box27014_9_gram6 : Tree 12 := .close 5 0x60949064904393646340
private theorem box27014_9_gram6_checked : box27014_9_gram6.checkToFrom row27014Orientation.signs (fun _ => false) box27014_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box27014_9_gram6_run (by decide +kernel)

def box27014_9_gram4 : Tree 12 := .split 3 0x631090626140 4 6 (-184461637789601) box27014_9_gram5 box27014_9_gram6
private theorem box27014_9_gram4_checked : box27014_9_gram4.checkToFrom row27014Orientation.signs (fun _ => false) box27014_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box27014_9_gram4_run box27014_9_gram4_left_eq box27014_9_gram4_right_eq box27014_9_gram5_checked box27014_9_gram6_checked

private def box27014_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_9_gram3_right.bind (run row27014Orientation.signs 2 0x80616140))).map Grid.toRows)
private def box27014_9_gram7_run0 : Option (Grid 12) := box27014_9_gram7_run0Rows.map Grid.ofRows
private theorem box27014_9_gram7_run0_eq : (box27014_9_gram3_right.bind (run row27014Orientation.signs 2 0x80616140)) = box27014_9_gram7_run0 := by decide +kernel

private theorem box27014_9_gram7_run : box27014_9_gram3_right.bind (run row27014Orientation.signs 2 0x80616140) = box27014_9_gram7_run0 :=
  box27014_9_gram7_run0_eq

private def box27014_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_9_gram7_run0 0 0 4 6 (-184461637789601) false).map Grid.toRows)
private def box27014_9_gram7_left : Option (Grid 12) := box27014_9_gram7_leftRows.map Grid.ofRows
private theorem box27014_9_gram7_left_eq : splitChild? row27014Orientation.signs box27014_9_gram7_run0 0 0 4 6 (-184461637789601) false = box27014_9_gram7_left := by decide +kernel

private def box27014_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_9_gram7_run0 0 0 4 6 (-184461637789601) true).map Grid.toRows)
private def box27014_9_gram7_right : Option (Grid 12) := box27014_9_gram7_rightRows.map Grid.ofRows
private theorem box27014_9_gram7_right_eq : splitChild? row27014Orientation.signs box27014_9_gram7_run0 0 0 4 6 (-184461637789601) true = box27014_9_gram7_right := by decide +kernel

private def box27014_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_9_gram7_left.bind (run row27014Orientation.signs 14 0x60949064903191306094906290319253914390433280936463946340))).map Grid.toRows)
private def box27014_9_gram8_run0 : Option (Grid 12) := box27014_9_gram8_run0Rows.map Grid.ofRows
private theorem box27014_9_gram8_run0_eq : (box27014_9_gram7_left.bind (run row27014Orientation.signs 14 0x60949064903191306094906290319253914390433280936463946340)) = box27014_9_gram8_run0 := by decide +kernel

private theorem box27014_9_gram8_run : box27014_9_gram7_left.bind (run row27014Orientation.signs 14 0x60949064903191306094906290319253914390433280936463946340) = box27014_9_gram8_run0 :=
  box27014_9_gram8_run0_eq

def box27014_9_gram8 : Tree 12 := .close 14 0x60949064903191306094906290319253914390433280936463946340
private theorem box27014_9_gram8_checked : box27014_9_gram8.checkToFrom row27014Orientation.signs (fun _ => false) box27014_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box27014_9_gram8_run (by decide +kernel)

private def box27014_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_9_gram7_right.bind (run row27014Orientation.signs 13 0x9064906292819031986491439043216061408496936461436340))).map Grid.toRows)
private def box27014_9_gram9_run0 : Option (Grid 12) := box27014_9_gram9_run0Rows.map Grid.ofRows
private theorem box27014_9_gram9_run0_eq : (box27014_9_gram7_right.bind (run row27014Orientation.signs 13 0x9064906292819031986491439043216061408496936461436340)) = box27014_9_gram9_run0 := by decide +kernel

private theorem box27014_9_gram9_run : box27014_9_gram7_right.bind (run row27014Orientation.signs 13 0x9064906292819031986491439043216061408496936461436340) = box27014_9_gram9_run0 :=
  box27014_9_gram9_run0_eq

def box27014_9_gram9 : Tree 12 := .close 13 0x9064906292819031986491439043216061408496936461436340
private theorem box27014_9_gram9_checked : box27014_9_gram9.checkToFrom row27014Orientation.signs (fun _ => false) box27014_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box27014_9_gram9_run (by decide +kernel)

def box27014_9_gram7 : Tree 12 := .split 2 0x80616140 4 6 (-184461637789601) box27014_9_gram8 box27014_9_gram9
private theorem box27014_9_gram7_checked : box27014_9_gram7.checkToFrom row27014Orientation.signs (fun _ => false) box27014_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box27014_9_gram7_run box27014_9_gram7_left_eq box27014_9_gram7_right_eq box27014_9_gram8_checked box27014_9_gram9_checked

def box27014_9_gram3 : Tree 12 := .split 1 0x6394 0 6 (72883719129266) box27014_9_gram4 box27014_9_gram7
private theorem box27014_9_gram3_checked : box27014_9_gram3.checkToFrom row27014Orientation.signs (fun _ => false) box27014_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box27014_9_gram3_run box27014_9_gram3_left_eq box27014_9_gram3_right_eq box27014_9_gram4_checked box27014_9_gram7_checked

private theorem box27014_9_gram10_run : box27014_9_gram2_right.bind (run row27014Orientation.signs 0 0x0) = box27014_9_gram2_right :=
  run_from_zero row27014Orientation.signs 0 box27014_9_gram2_right

private def box27014_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_9_gram2_right 0 0 0 6 (72883719129266) false).map Grid.toRows)
private def box27014_9_gram10_left : Option (Grid 12) := box27014_9_gram10_leftRows.map Grid.ofRows
private theorem box27014_9_gram10_left_eq : splitChild? row27014Orientation.signs box27014_9_gram2_right 0 0 0 6 (72883719129266) false = box27014_9_gram10_left := by decide +kernel

private def box27014_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_9_gram2_right 0 0 0 6 (72883719129266) true).map Grid.toRows)
private def box27014_9_gram10_right : Option (Grid 12) := box27014_9_gram10_rightRows.map Grid.ofRows
private theorem box27014_9_gram10_right_eq : splitChild? row27014Orientation.signs box27014_9_gram2_right 0 0 0 6 (72883719129266) true = box27014_9_gram10_right := by decide +kernel

private def box27014_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_9_gram10_left.bind (run row27014Orientation.signs 14 0x92b7b287876142315460325021506520326550624260634061406520))).map Grid.toRows)
private def box27014_9_gram11_run0 : Option (Grid 12) := box27014_9_gram11_run0Rows.map Grid.ofRows
private theorem box27014_9_gram11_run0_eq : (box27014_9_gram10_left.bind (run row27014Orientation.signs 14 0x92b7b287876142315460325021506520326550624260634061406520)) = box27014_9_gram11_run0 := by decide +kernel

private theorem box27014_9_gram11_run : box27014_9_gram10_left.bind (run row27014Orientation.signs 14 0x92b7b287876142315460325021506520326550624260634061406520) = box27014_9_gram11_run0 :=
  box27014_9_gram11_run0_eq

private def box27014_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_9_gram11_run0 0 0 4 6 (-138420428953119) false).map Grid.toRows)
private def box27014_9_gram11_left : Option (Grid 12) := box27014_9_gram11_leftRows.map Grid.ofRows
private theorem box27014_9_gram11_left_eq : splitChild? row27014Orientation.signs box27014_9_gram11_run0 0 0 4 6 (-138420428953119) false = box27014_9_gram11_left := by decide +kernel

private def box27014_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_9_gram11_run0 0 0 4 6 (-138420428953119) true).map Grid.toRows)
private def box27014_9_gram11_right : Option (Grid 12) := box27014_9_gram11_rightRows.map Grid.ofRows
private theorem box27014_9_gram11_right_eq : splitChild? row27014Orientation.signs box27014_9_gram11_run0 0 0 4 6 (-138420428953119) true = box27014_9_gram11_right := by decide +kernel

private def box27014_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_9_gram11_left.bind (run row27014Orientation.signs 12 0x906490539043906260525042423132405420429693646340))).map Grid.toRows)
private def box27014_9_gram12_run0 : Option (Grid 12) := box27014_9_gram12_run0Rows.map Grid.ofRows
private theorem box27014_9_gram12_run0_eq : (box27014_9_gram11_left.bind (run row27014Orientation.signs 12 0x906490539043906260525042423132405420429693646340)) = box27014_9_gram12_run0 := by decide +kernel

private theorem box27014_9_gram12_run : box27014_9_gram11_left.bind (run row27014Orientation.signs 12 0x906490539043906260525042423132405420429693646340) = box27014_9_gram12_run0 :=
  box27014_9_gram12_run0_eq

def box27014_9_gram12 : Tree 12 := .close 12 0x906490539043906260525042423132405420429693646340
private theorem box27014_9_gram12_checked : box27014_9_gram12.checkToFrom row27014Orientation.signs (fun _ => false) box27014_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box27014_9_gram12_run (by decide +kernel)

private def box27014_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_9_gram11_right.bind (run row27014Orientation.signs 9 0x432132402140213032104296423121606140))).map Grid.toRows)
private def box27014_9_gram13_run0 : Option (Grid 12) := box27014_9_gram13_run0Rows.map Grid.ofRows
private theorem box27014_9_gram13_run0_eq : (box27014_9_gram11_right.bind (run row27014Orientation.signs 9 0x432132402140213032104296423121606140)) = box27014_9_gram13_run0 := by decide +kernel

private theorem box27014_9_gram13_run : box27014_9_gram11_right.bind (run row27014Orientation.signs 9 0x432132402140213032104296423121606140) = box27014_9_gram13_run0 :=
  box27014_9_gram13_run0_eq

def box27014_9_gram13 : Tree 12 := .close 9 0x432132402140213032104296423121606140
private theorem box27014_9_gram13_checked : box27014_9_gram13.checkToFrom row27014Orientation.signs (fun _ => false) box27014_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box27014_9_gram13_run (by decide +kernel)

def box27014_9_gram11 : Tree 12 := .split 14 0x92b7b287876142315460325021506520326550624260634061406520 4 6 (-138420428953119) box27014_9_gram12 box27014_9_gram13
private theorem box27014_9_gram11_checked : box27014_9_gram11.checkToFrom row27014Orientation.signs (fun _ => false) box27014_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box27014_9_gram11_run box27014_9_gram11_left_eq box27014_9_gram11_right_eq box27014_9_gram12_checked box27014_9_gram13_checked

private def box27014_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_9_gram10_right.bind (run row27014Orientation.signs 5 0x91439043936490626340))).map Grid.toRows)
private def box27014_9_gram14_run0 : Option (Grid 12) := box27014_9_gram14_run0Rows.map Grid.ofRows
private theorem box27014_9_gram14_run0_eq : (box27014_9_gram10_right.bind (run row27014Orientation.signs 5 0x91439043936490626340)) = box27014_9_gram14_run0 := by decide +kernel

private theorem box27014_9_gram14_run : box27014_9_gram10_right.bind (run row27014Orientation.signs 5 0x91439043936490626340) = box27014_9_gram14_run0 :=
  box27014_9_gram14_run0_eq

private def box27014_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_9_gram14_run0 0 0 4 6 (-138420428953119) false).map Grid.toRows)
private def box27014_9_gram14_left : Option (Grid 12) := box27014_9_gram14_leftRows.map Grid.ofRows
private theorem box27014_9_gram14_left_eq : splitChild? row27014Orientation.signs box27014_9_gram14_run0 0 0 4 6 (-138420428953119) false = box27014_9_gram14_left := by decide +kernel

private def box27014_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_9_gram14_run0 0 0 4 6 (-138420428953119) true).map Grid.toRows)
private def box27014_9_gram14_right : Option (Grid 12) := box27014_9_gram14_rightRows.map Grid.ofRows
private theorem box27014_9_gram14_right_eq : splitChild? row27014Orientation.signs box27014_9_gram14_run0 0 0 4 6 (-138420428953119) true = box27014_9_gram14_right := by decide +kernel

private def box27014_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_9_gram14_left.bind (run row27014Orientation.signs 4 0x9430931093649064))).map Grid.toRows)
private def box27014_9_gram15_run0 : Option (Grid 12) := box27014_9_gram15_run0Rows.map Grid.ofRows
private theorem box27014_9_gram15_run0_eq : (box27014_9_gram14_left.bind (run row27014Orientation.signs 4 0x9430931093649064)) = box27014_9_gram15_run0 := by decide +kernel

private theorem box27014_9_gram15_run : box27014_9_gram14_left.bind (run row27014Orientation.signs 4 0x9430931093649064) = box27014_9_gram15_run0 :=
  box27014_9_gram15_run0_eq

def box27014_9_gram15 : Tree 12 := .close 4 0x9430931093649064
private theorem box27014_9_gram15_checked : box27014_9_gram15.checkToFrom row27014Orientation.signs (fun _ => false) box27014_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box27014_9_gram15_run (by decide +kernel)

private def box27014_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_9_gram14_right.bind (run row27014Orientation.signs 4 0x9430931093649064))).map Grid.toRows)
private def box27014_9_gram16_run0 : Option (Grid 12) := box27014_9_gram16_run0Rows.map Grid.ofRows
private theorem box27014_9_gram16_run0_eq : (box27014_9_gram14_right.bind (run row27014Orientation.signs 4 0x9430931093649064)) = box27014_9_gram16_run0 := by decide +kernel

private theorem box27014_9_gram16_run : box27014_9_gram14_right.bind (run row27014Orientation.signs 4 0x9430931093649064) = box27014_9_gram16_run0 :=
  box27014_9_gram16_run0_eq

def box27014_9_gram16 : Tree 12 := .close 4 0x9430931093649064
private theorem box27014_9_gram16_checked : box27014_9_gram16.checkToFrom row27014Orientation.signs (fun _ => false) box27014_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box27014_9_gram16_run (by decide +kernel)

def box27014_9_gram14 : Tree 12 := .split 5 0x91439043936490626340 4 6 (-138420428953119) box27014_9_gram15 box27014_9_gram16
private theorem box27014_9_gram14_checked : box27014_9_gram14.checkToFrom row27014Orientation.signs (fun _ => false) box27014_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box27014_9_gram14_run box27014_9_gram14_left_eq box27014_9_gram14_right_eq box27014_9_gram15_checked box27014_9_gram16_checked

def box27014_9_gram10 : Tree 12 := .split 0 0x0 0 6 (72883719129266) box27014_9_gram11 box27014_9_gram14
private theorem box27014_9_gram10_checked : box27014_9_gram10.checkToFrom row27014Orientation.signs (fun _ => false) box27014_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box27014_9_gram10_run box27014_9_gram10_left_eq box27014_9_gram10_right_eq box27014_9_gram11_checked box27014_9_gram14_checked

def box27014_9_gram2 : Tree 12 := .split 0 0x0 4 6 (-161441033371360) box27014_9_gram3 box27014_9_gram10
private theorem box27014_9_gram2_checked : box27014_9_gram2.checkToFrom row27014Orientation.signs (fun _ => false) box27014_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box27014_9_gram2_run box27014_9_gram2_left_eq box27014_9_gram2_right_eq box27014_9_gram3_checked box27014_9_gram10_checked

private def box27014_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_9_gram1_right.bind (run row27014Orientation.signs 3 0x328080626120))).map Grid.toRows)
private def box27014_9_gram17_run0 : Option (Grid 12) := box27014_9_gram17_run0Rows.map Grid.ofRows
private theorem box27014_9_gram17_run0_eq : (box27014_9_gram1_right.bind (run row27014Orientation.signs 3 0x328080626120)) = box27014_9_gram17_run0 := by decide +kernel

private theorem box27014_9_gram17_run : box27014_9_gram1_right.bind (run row27014Orientation.signs 3 0x328080626120) = box27014_9_gram17_run0 :=
  box27014_9_gram17_run0_eq

private def box27014_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_9_gram17_run0 0 0 4 6 (-161441033371360) false).map Grid.toRows)
private def box27014_9_gram17_left : Option (Grid 12) := box27014_9_gram17_leftRows.map Grid.ofRows
private theorem box27014_9_gram17_left_eq : splitChild? row27014Orientation.signs box27014_9_gram17_run0 0 0 4 6 (-161441033371360) false = box27014_9_gram17_left := by decide +kernel

private def box27014_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_9_gram17_run0 0 0 4 6 (-161441033371360) true).map Grid.toRows)
private def box27014_9_gram17_right : Option (Grid 12) := box27014_9_gram17_rightRows.map Grid.ofRows
private theorem box27014_9_gram17_right_eq : splitChild? row27014Orientation.signs box27014_9_gram17_run0 0 0 4 6 (-161441033371360) true = box27014_9_gram17_right := by decide +kernel

private def box27014_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_9_gram17_left.bind (run row27014Orientation.signs 7 0x4231328021804265639480438460))).map Grid.toRows)
private def box27014_9_gram18_run0 : Option (Grid 12) := box27014_9_gram18_run0Rows.map Grid.ofRows
private theorem box27014_9_gram18_run0_eq : (box27014_9_gram17_left.bind (run row27014Orientation.signs 7 0x4231328021804265639480438460)) = box27014_9_gram18_run0 := by decide +kernel

private theorem box27014_9_gram18_run : box27014_9_gram17_left.bind (run row27014Orientation.signs 7 0x4231328021804265639480438460) = box27014_9_gram18_run0 :=
  box27014_9_gram18_run0_eq

private def box27014_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_9_gram18_run0 0 0 0 6 (159972535426084) false).map Grid.toRows)
private def box27014_9_gram18_left : Option (Grid 12) := box27014_9_gram18_leftRows.map Grid.ofRows
private theorem box27014_9_gram18_left_eq : splitChild? row27014Orientation.signs box27014_9_gram18_run0 0 0 0 6 (159972535426084) false = box27014_9_gram18_left := by decide +kernel

private def box27014_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_9_gram18_run0 0 0 0 6 (159972535426084) true).map Grid.toRows)
private def box27014_9_gram18_right : Option (Grid 12) := box27014_9_gram18_rightRows.map Grid.ofRows
private theorem box27014_9_gram18_right_eq : splitChild? row27014Orientation.signs box27014_9_gram18_run0 0 0 0 6 (159972535426084) true = box27014_9_gram18_right := by decide +kernel

private def box27014_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_9_gram18_left.bind (run row27014Orientation.signs 5 0x906292b7b28787616140))).map Grid.toRows)
private def box27014_9_gram19_run0 : Option (Grid 12) := box27014_9_gram19_run0Rows.map Grid.ofRows
private theorem box27014_9_gram19_run0_eq : (box27014_9_gram18_left.bind (run row27014Orientation.signs 5 0x906292b7b28787616140)) = box27014_9_gram19_run0 := by decide +kernel

private theorem box27014_9_gram19_run : box27014_9_gram18_left.bind (run row27014Orientation.signs 5 0x906292b7b28787616140) = box27014_9_gram19_run0 :=
  box27014_9_gram19_run0_eq

private def box27014_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_9_gram19_run0 0 0 4 6 (-184461637789601) false).map Grid.toRows)
private def box27014_9_gram19_left : Option (Grid 12) := box27014_9_gram19_leftRows.map Grid.ofRows
private theorem box27014_9_gram19_left_eq : splitChild? row27014Orientation.signs box27014_9_gram19_run0 0 0 4 6 (-184461637789601) false = box27014_9_gram19_left := by decide +kernel

private def box27014_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_9_gram19_run0 0 0 4 6 (-184461637789601) true).map Grid.toRows)
private def box27014_9_gram19_right : Option (Grid 12) := box27014_9_gram19_rightRows.map Grid.ofRows
private theorem box27014_9_gram19_right_eq : splitChild? row27014Orientation.signs box27014_9_gram19_run0 0 0 4 6 (-184461637789601) true = box27014_9_gram19_right := by decide +kernel

private def box27014_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_9_gram19_left.bind (run row27014Orientation.signs 9 0x824084204296928042809086986480438460))).map Grid.toRows)
private def box27014_9_gram20_run0 : Option (Grid 12) := box27014_9_gram20_run0Rows.map Grid.ofRows
private theorem box27014_9_gram20_run0_eq : (box27014_9_gram19_left.bind (run row27014Orientation.signs 9 0x824084204296928042809086986480438460)) = box27014_9_gram20_run0 := by decide +kernel

private theorem box27014_9_gram20_run : box27014_9_gram19_left.bind (run row27014Orientation.signs 9 0x824084204296928042809086986480438460) = box27014_9_gram20_run0 :=
  box27014_9_gram20_run0_eq

def box27014_9_gram20 : Tree 12 := .close 9 0x824084204296928042809086986480438460
private theorem box27014_9_gram20_checked : box27014_9_gram20.checkToFrom row27014Orientation.signs (fun _ => false) box27014_9_gram19_left = true :=
  Tree.checkToFrom_close_eq box27014_9_gram20_run (by decide +kernel)

private def box27014_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_9_gram19_right.bind (run row27014Orientation.signs 19 0x4280824084308420429692538043804242313280218084204296809690869864936484636340))).map Grid.toRows)
private def box27014_9_gram21_run0 : Option (Grid 12) := box27014_9_gram21_run0Rows.map Grid.ofRows
private theorem box27014_9_gram21_run0_eq : (box27014_9_gram19_right.bind (run row27014Orientation.signs 19 0x4280824084308420429692538043804242313280218084204296809690869864936484636340)) = box27014_9_gram21_run0 := by decide +kernel

private theorem box27014_9_gram21_run : box27014_9_gram19_right.bind (run row27014Orientation.signs 19 0x4280824084308420429692538043804242313280218084204296809690869864936484636340) = box27014_9_gram21_run0 :=
  box27014_9_gram21_run0_eq

def box27014_9_gram21 : Tree 12 := .close 19 0x4280824084308420429692538043804242313280218084204296809690869864936484636340
private theorem box27014_9_gram21_checked : box27014_9_gram21.checkToFrom row27014Orientation.signs (fun _ => false) box27014_9_gram19_right = true :=
  Tree.checkToFrom_close_eq box27014_9_gram21_run (by decide +kernel)

def box27014_9_gram19 : Tree 12 := .split 5 0x906292b7b28787616140 4 6 (-184461637789601) box27014_9_gram20 box27014_9_gram21
private theorem box27014_9_gram19_checked : box27014_9_gram19.checkToFrom row27014Orientation.signs (fun _ => false) box27014_9_gram18_left = true :=
  Tree.checkToFrom_split_eq box27014_9_gram19_run box27014_9_gram19_left_eq box27014_9_gram19_right_eq box27014_9_gram20_checked box27014_9_gram21_checked

private def box27014_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_9_gram18_right.bind (run row27014Orientation.signs 1 0x8460))).map Grid.toRows)
private def box27014_9_gram22_run0 : Option (Grid 12) := box27014_9_gram22_run0Rows.map Grid.ofRows
private theorem box27014_9_gram22_run0_eq : (box27014_9_gram18_right.bind (run row27014Orientation.signs 1 0x8460)) = box27014_9_gram22_run0 := by decide +kernel

private theorem box27014_9_gram22_run : box27014_9_gram18_right.bind (run row27014Orientation.signs 1 0x8460) = box27014_9_gram22_run0 :=
  box27014_9_gram22_run0_eq

def box27014_9_gram22 : Tree 12 := .close 1 0x8460
private theorem box27014_9_gram22_checked : box27014_9_gram22.checkToFrom row27014Orientation.signs (fun _ => false) box27014_9_gram18_right = true :=
  Tree.checkToFrom_close_eq box27014_9_gram22_run (by decide +kernel)

def box27014_9_gram18 : Tree 12 := .split 7 0x4231328021804265639480438460 0 6 (159972535426084) box27014_9_gram19 box27014_9_gram22
private theorem box27014_9_gram18_checked : box27014_9_gram18.checkToFrom row27014Orientation.signs (fun _ => false) box27014_9_gram17_left = true :=
  Tree.checkToFrom_split_eq box27014_9_gram18_run box27014_9_gram18_left_eq box27014_9_gram18_right_eq box27014_9_gram19_checked box27014_9_gram22_checked

private def box27014_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_9_gram17_right.bind (run row27014Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27014_9_gram23_run0 : Option (Grid 12) := box27014_9_gram23_run0Rows.map Grid.ofRows
private theorem box27014_9_gram23_run0_eq : (box27014_9_gram17_right.bind (run row27014Orientation.signs 1 0x4296)) = box27014_9_gram23_run0 := by decide +kernel

private theorem box27014_9_gram23_run : box27014_9_gram17_right.bind (run row27014Orientation.signs 1 0x4296) = box27014_9_gram23_run0 :=
  box27014_9_gram23_run0_eq

private def box27014_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_9_gram23_run0 0 0 0 6 (159972535426084) false).map Grid.toRows)
private def box27014_9_gram23_left : Option (Grid 12) := box27014_9_gram23_leftRows.map Grid.ofRows
private theorem box27014_9_gram23_left_eq : splitChild? row27014Orientation.signs box27014_9_gram23_run0 0 0 0 6 (159972535426084) false = box27014_9_gram23_left := by decide +kernel

private def box27014_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_9_gram23_run0 0 0 0 6 (159972535426084) true).map Grid.toRows)
private def box27014_9_gram23_right : Option (Grid 12) := box27014_9_gram23_rightRows.map Grid.ofRows
private theorem box27014_9_gram23_right_eq : splitChild? row27014Orientation.signs box27014_9_gram23_run0 0 0 0 6 (159972535426084) true = box27014_9_gram23_right := by decide +kernel

private def box27014_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_9_gram23_left.bind (run row27014Orientation.signs 1 0x9062))).map Grid.toRows)
private def box27014_9_gram24_run0 : Option (Grid 12) := box27014_9_gram24_run0Rows.map Grid.ofRows
private theorem box27014_9_gram24_run0_eq : (box27014_9_gram23_left.bind (run row27014Orientation.signs 1 0x9062)) = box27014_9_gram24_run0 := by decide +kernel

private theorem box27014_9_gram24_run : box27014_9_gram23_left.bind (run row27014Orientation.signs 1 0x9062) = box27014_9_gram24_run0 :=
  box27014_9_gram24_run0_eq

private def box27014_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_9_gram24_run0 0 0 4 6 (-138420428953119) false).map Grid.toRows)
private def box27014_9_gram24_left : Option (Grid 12) := box27014_9_gram24_leftRows.map Grid.ofRows
private theorem box27014_9_gram24_left_eq : splitChild? row27014Orientation.signs box27014_9_gram24_run0 0 0 4 6 (-138420428953119) false = box27014_9_gram24_left := by decide +kernel

private def box27014_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_9_gram24_run0 0 0 4 6 (-138420428953119) true).map Grid.toRows)
private def box27014_9_gram24_right : Option (Grid 12) := box27014_9_gram24_rightRows.map Grid.ofRows
private theorem box27014_9_gram24_right_eq : splitChild? row27014Orientation.signs box27014_9_gram24_run0 0 0 4 6 (-138420428953119) true = box27014_9_gram24_right := by decide +kernel

private def box27014_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_9_gram24_left.bind (run row27014Orientation.signs 20 0x40323241423132402140429692534231328021608096426598649364846361436542426063406140))).map Grid.toRows)
private def box27014_9_gram25_run0 : Option (Grid 12) := box27014_9_gram25_run0Rows.map Grid.ofRows
private theorem box27014_9_gram25_run0_eq : (box27014_9_gram24_left.bind (run row27014Orientation.signs 20 0x40323241423132402140429692534231328021608096426598649364846361436542426063406140)) = box27014_9_gram25_run0 := by decide +kernel

private theorem box27014_9_gram25_run : box27014_9_gram24_left.bind (run row27014Orientation.signs 20 0x40323241423132402140429692534231328021608096426598649364846361436542426063406140) = box27014_9_gram25_run0 :=
  box27014_9_gram25_run0_eq

def box27014_9_gram25 : Tree 12 := .close 20 0x40323241423132402140429692534231328021608096426598649364846361436542426063406140
private theorem box27014_9_gram25_checked : box27014_9_gram25.checkToFrom row27014Orientation.signs (fun _ => false) box27014_9_gram24_left = true :=
  Tree.checkToFrom_close_eq box27014_9_gram25_run (by decide +kernel)

private def box27014_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_9_gram24_right.bind (run row27014Orientation.signs 8 0x42314260213042963296925393646340))).map Grid.toRows)
private def box27014_9_gram26_run0 : Option (Grid 12) := box27014_9_gram26_run0Rows.map Grid.ofRows
private theorem box27014_9_gram26_run0_eq : (box27014_9_gram24_right.bind (run row27014Orientation.signs 8 0x42314260213042963296925393646340)) = box27014_9_gram26_run0 := by decide +kernel

private theorem box27014_9_gram26_run : box27014_9_gram24_right.bind (run row27014Orientation.signs 8 0x42314260213042963296925393646340) = box27014_9_gram26_run0 :=
  box27014_9_gram26_run0_eq

def box27014_9_gram26 : Tree 12 := .close 8 0x42314260213042963296925393646340
private theorem box27014_9_gram26_checked : box27014_9_gram26.checkToFrom row27014Orientation.signs (fun _ => false) box27014_9_gram24_right = true :=
  Tree.checkToFrom_close_eq box27014_9_gram26_run (by decide +kernel)

def box27014_9_gram24 : Tree 12 := .split 1 0x9062 4 6 (-138420428953119) box27014_9_gram25 box27014_9_gram26
private theorem box27014_9_gram24_checked : box27014_9_gram24.checkToFrom row27014Orientation.signs (fun _ => false) box27014_9_gram23_left = true :=
  Tree.checkToFrom_split_eq box27014_9_gram24_run box27014_9_gram24_left_eq box27014_9_gram24_right_eq box27014_9_gram25_checked box27014_9_gram26_checked

private def box27014_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_9_gram23_right.bind (run row27014Orientation.signs 7 0x1086804242313280218080628460))).map Grid.toRows)
private def box27014_9_gram27_run0 : Option (Grid 12) := box27014_9_gram27_run0Rows.map Grid.ofRows
private theorem box27014_9_gram27_run0_eq : (box27014_9_gram23_right.bind (run row27014Orientation.signs 7 0x1086804242313280218080628460)) = box27014_9_gram27_run0 := by decide +kernel

private theorem box27014_9_gram27_run : box27014_9_gram23_right.bind (run row27014Orientation.signs 7 0x1086804242313280218080628460) = box27014_9_gram27_run0 :=
  box27014_9_gram27_run0_eq

def box27014_9_gram27 : Tree 12 := .close 7 0x1086804242313280218080628460
private theorem box27014_9_gram27_checked : box27014_9_gram27.checkToFrom row27014Orientation.signs (fun _ => false) box27014_9_gram23_right = true :=
  Tree.checkToFrom_close_eq box27014_9_gram27_run (by decide +kernel)

def box27014_9_gram23 : Tree 12 := .split 1 0x4296 0 6 (159972535426084) box27014_9_gram24 box27014_9_gram27
private theorem box27014_9_gram23_checked : box27014_9_gram23.checkToFrom row27014Orientation.signs (fun _ => false) box27014_9_gram17_right = true :=
  Tree.checkToFrom_split_eq box27014_9_gram23_run box27014_9_gram23_left_eq box27014_9_gram23_right_eq box27014_9_gram24_checked box27014_9_gram27_checked

def box27014_9_gram17 : Tree 12 := .split 3 0x328080626120 4 6 (-161441033371360) box27014_9_gram18 box27014_9_gram23
private theorem box27014_9_gram17_checked : box27014_9_gram17.checkToFrom row27014Orientation.signs (fun _ => false) box27014_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box27014_9_gram17_run box27014_9_gram17_left_eq box27014_9_gram17_right_eq box27014_9_gram18_checked box27014_9_gram23_checked

def box27014_9_gram1 : Tree 12 := .split 0 0x0 0 6 (116428127277675) box27014_9_gram2 box27014_9_gram17
private theorem box27014_9_gram1_checked : box27014_9_gram1.checkToFrom row27014Orientation.signs (fun _ => false) box27014_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box27014_9_gram1_run box27014_9_gram1_left_eq box27014_9_gram1_right_eq box27014_9_gram2_checked box27014_9_gram17_checked

private theorem box27014_9_gram28_run : box27014_9_gram0_right.bind (run row27014Orientation.signs 0 0x0) = box27014_9_gram0_right :=
  run_from_zero row27014Orientation.signs 0 box27014_9_gram0_right

private def box27014_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_9_gram0_right 0 0 0 6 (111741379629840) false).map Grid.toRows)
private def box27014_9_gram28_left : Option (Grid 12) := box27014_9_gram28_leftRows.map Grid.ofRows
private theorem box27014_9_gram28_left_eq : splitChild? row27014Orientation.signs box27014_9_gram0_right 0 0 0 6 (111741379629840) false = box27014_9_gram28_left := by decide +kernel

private def box27014_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_9_gram0_right 0 0 0 6 (111741379629840) true).map Grid.toRows)
private def box27014_9_gram28_right : Option (Grid 12) := box27014_9_gram28_rightRows.map Grid.ofRows
private theorem box27014_9_gram28_right_eq : splitChild? row27014Orientation.signs box27014_9_gram0_right 0 0 0 6 (111741379629840) true = box27014_9_gram28_right := by decide +kernel

private def box27014_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_9_gram28_left.bind (run row27014Orientation.signs 1 0x6520))).map Grid.toRows)
private def box27014_9_gram29_run0 : Option (Grid 12) := box27014_9_gram29_run0Rows.map Grid.ofRows
private theorem box27014_9_gram29_run0_eq : (box27014_9_gram28_left.bind (run row27014Orientation.signs 1 0x6520)) = box27014_9_gram29_run0 := by decide +kernel

private theorem box27014_9_gram29_run : box27014_9_gram28_left.bind (run row27014Orientation.signs 1 0x6520) = box27014_9_gram29_run0 :=
  box27014_9_gram29_run0_eq

private def box27014_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_9_gram29_run0 0 0 4 6 (-69358615698396) false).map Grid.toRows)
private def box27014_9_gram29_left : Option (Grid 12) := box27014_9_gram29_leftRows.map Grid.ofRows
private theorem box27014_9_gram29_left_eq : splitChild? row27014Orientation.signs box27014_9_gram29_run0 0 0 4 6 (-69358615698396) false = box27014_9_gram29_left := by decide +kernel

private def box27014_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_9_gram29_run0 0 0 4 6 (-69358615698396) true).map Grid.toRows)
private def box27014_9_gram29_right : Option (Grid 12) := box27014_9_gram29_rightRows.map Grid.ofRows
private theorem box27014_9_gram29_right_eq : splitChild? row27014Orientation.signs box27014_9_gram29_run0 0 0 4 6 (-69358615698396) true = box27014_9_gram29_right := by decide +kernel

private def box27014_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_9_gram29_left.bind (run row27014Orientation.signs 3 0x429661436340))).map Grid.toRows)
private def box27014_9_gram30_run0 : Option (Grid 12) := box27014_9_gram30_run0Rows.map Grid.ofRows
private theorem box27014_9_gram30_run0_eq : (box27014_9_gram29_left.bind (run row27014Orientation.signs 3 0x429661436340)) = box27014_9_gram30_run0 := by decide +kernel

private theorem box27014_9_gram30_run : box27014_9_gram29_left.bind (run row27014Orientation.signs 3 0x429661436340) = box27014_9_gram30_run0 :=
  box27014_9_gram30_run0_eq

private def box27014_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_9_gram30_run0 0 0 0 6 (70540345305348) false).map Grid.toRows)
private def box27014_9_gram30_left : Option (Grid 12) := box27014_9_gram30_leftRows.map Grid.ofRows
private theorem box27014_9_gram30_left_eq : splitChild? row27014Orientation.signs box27014_9_gram30_run0 0 0 0 6 (70540345305348) false = box27014_9_gram30_left := by decide +kernel

private def box27014_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_9_gram30_run0 0 0 0 6 (70540345305348) true).map Grid.toRows)
private def box27014_9_gram30_right : Option (Grid 12) := box27014_9_gram30_rightRows.map Grid.ofRows
private theorem box27014_9_gram30_right_eq : splitChild? row27014Orientation.signs box27014_9_gram30_run0 0 0 0 6 (70540345305348) true = box27014_9_gram30_right := by decide +kernel

private def box27014_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_9_gram30_left.bind (run row27014Orientation.signs 12 0x504250414231546021306520321050614260216061406520))).map Grid.toRows)
private def box27014_9_gram31_run0 : Option (Grid 12) := box27014_9_gram31_run0Rows.map Grid.ofRows
private theorem box27014_9_gram31_run0_eq : (box27014_9_gram30_left.bind (run row27014Orientation.signs 12 0x504250414231546021306520321050614260216061406520)) = box27014_9_gram31_run0 := by decide +kernel

private theorem box27014_9_gram31_run : box27014_9_gram30_left.bind (run row27014Orientation.signs 12 0x504250414231546021306520321050614260216061406520) = box27014_9_gram31_run0 :=
  box27014_9_gram31_run0_eq

def box27014_9_gram31 : Tree 12 := .close 12 0x504250414231546021306520321050614260216061406520
private theorem box27014_9_gram31_checked : box27014_9_gram31.checkToFrom row27014Orientation.signs (fun _ => false) box27014_9_gram30_left = true :=
  Tree.checkToFrom_close_eq box27014_9_gram31_run (by decide +kernel)

private def box27014_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_9_gram30_right.bind (run row27014Orientation.signs 5 0x906292b7b28787616140))).map Grid.toRows)
private def box27014_9_gram32_run0 : Option (Grid 12) := box27014_9_gram32_run0Rows.map Grid.ofRows
private theorem box27014_9_gram32_run0_eq : (box27014_9_gram30_right.bind (run row27014Orientation.signs 5 0x906292b7b28787616140)) = box27014_9_gram32_run0 := by decide +kernel

private theorem box27014_9_gram32_run : box27014_9_gram30_right.bind (run row27014Orientation.signs 5 0x906292b7b28787616140) = box27014_9_gram32_run0 :=
  box27014_9_gram32_run0_eq

private def box27014_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_9_gram32_run0 0 0 4 6 (-92379220116637) false).map Grid.toRows)
private def box27014_9_gram32_left : Option (Grid 12) := box27014_9_gram32_leftRows.map Grid.ofRows
private theorem box27014_9_gram32_left_eq : splitChild? row27014Orientation.signs box27014_9_gram32_run0 0 0 4 6 (-92379220116637) false = box27014_9_gram32_left := by decide +kernel

private def box27014_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_9_gram32_run0 0 0 4 6 (-92379220116637) true).map Grid.toRows)
private def box27014_9_gram32_right : Option (Grid 12) := box27014_9_gram32_rightRows.map Grid.ofRows
private theorem box27014_9_gram32_right_eq : splitChild? row27014Orientation.signs box27014_9_gram32_run0 0 0 4 6 (-92379220116637) true = box27014_9_gram32_right := by decide +kernel

private def box27014_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_9_gram32_left.bind (run row27014Orientation.signs 6 0x903193409140936491649064))).map Grid.toRows)
private def box27014_9_gram33_run0 : Option (Grid 12) := box27014_9_gram33_run0Rows.map Grid.ofRows
private theorem box27014_9_gram33_run0_eq : (box27014_9_gram32_left.bind (run row27014Orientation.signs 6 0x903193409140936491649064)) = box27014_9_gram33_run0 := by decide +kernel

private theorem box27014_9_gram33_run : box27014_9_gram32_left.bind (run row27014Orientation.signs 6 0x903193409140936491649064) = box27014_9_gram33_run0 :=
  box27014_9_gram33_run0_eq

def box27014_9_gram33 : Tree 12 := .close 6 0x903193409140936491649064
private theorem box27014_9_gram33_checked : box27014_9_gram33.checkToFrom row27014Orientation.signs (fun _ => false) box27014_9_gram32_left = true :=
  Tree.checkToFrom_close_eq box27014_9_gram33_run (by decide +kernel)

private def box27014_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_9_gram32_right.bind (run row27014Orientation.signs 8 0x60424231423021303210429621606140))).map Grid.toRows)
private def box27014_9_gram34_run0 : Option (Grid 12) := box27014_9_gram34_run0Rows.map Grid.ofRows
private theorem box27014_9_gram34_run0_eq : (box27014_9_gram32_right.bind (run row27014Orientation.signs 8 0x60424231423021303210429621606140)) = box27014_9_gram34_run0 := by decide +kernel

private theorem box27014_9_gram34_run : box27014_9_gram32_right.bind (run row27014Orientation.signs 8 0x60424231423021303210429621606140) = box27014_9_gram34_run0 :=
  box27014_9_gram34_run0_eq

def box27014_9_gram34 : Tree 12 := .close 8 0x60424231423021303210429621606140
private theorem box27014_9_gram34_checked : box27014_9_gram34.checkToFrom row27014Orientation.signs (fun _ => false) box27014_9_gram32_right = true :=
  Tree.checkToFrom_close_eq box27014_9_gram34_run (by decide +kernel)

def box27014_9_gram32 : Tree 12 := .split 5 0x906292b7b28787616140 4 6 (-92379220116637) box27014_9_gram33 box27014_9_gram34
private theorem box27014_9_gram32_checked : box27014_9_gram32.checkToFrom row27014Orientation.signs (fun _ => false) box27014_9_gram30_right = true :=
  Tree.checkToFrom_split_eq box27014_9_gram32_run box27014_9_gram32_left_eq box27014_9_gram32_right_eq box27014_9_gram33_checked box27014_9_gram34_checked

def box27014_9_gram30 : Tree 12 := .split 3 0x429661436340 0 6 (70540345305348) box27014_9_gram31 box27014_9_gram32
private theorem box27014_9_gram30_checked : box27014_9_gram30.checkToFrom row27014Orientation.signs (fun _ => false) box27014_9_gram29_left = true :=
  Tree.checkToFrom_split_eq box27014_9_gram30_run box27014_9_gram30_left_eq box27014_9_gram30_right_eq box27014_9_gram31_checked box27014_9_gram32_checked

private def box27014_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_9_gram29_right.bind (run row27014Orientation.signs 32 0x92655041546065406520a8b991436052986193415041546065406140652091436052504154606540652093415041546065406520914360529341504154606540652050415460504154606540652091435062605254606540506260525460654065205062605254606540506260525460654065209364614350626052546065406340))).map Grid.toRows)
private def box27014_9_gram35_run0 : Option (Grid 12) := box27014_9_gram35_run0Rows.map Grid.ofRows
private theorem box27014_9_gram35_run0_eq : (box27014_9_gram29_right.bind (run row27014Orientation.signs 32 0x92655041546065406520a8b991436052986193415041546065406140652091436052504154606540652093415041546065406520914360529341504154606540652050415460504154606540652091435062605254606540506260525460654065205062605254606540506260525460654065209364614350626052546065406340)) = box27014_9_gram35_run0 := by decide +kernel

private def box27014_9_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_9_gram35_run0.bind (run row27014Orientation.signs 32 0x92655041546065406520a8b9914360529861934150415460654061406520914360525041546065406520934150415460654065209143605293415041546065406520))).map Grid.toRows)
private def box27014_9_gram35_run32 : Option (Grid 12) := box27014_9_gram35_run32Rows.map Grid.ofRows
private theorem box27014_9_gram35_run32_eq : (box27014_9_gram35_run0.bind (run row27014Orientation.signs 32 0x92655041546065406520a8b9914360529861934150415460654061406520914360525041546065406520934150415460654065209143605293415041546065406520)) = box27014_9_gram35_run32 := by decide +kernel

private def box27014_9_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_9_gram35_run32.bind (run row27014Orientation.signs 1 0x9265))).map Grid.toRows)
private def box27014_9_gram35_run64 : Option (Grid 12) := box27014_9_gram35_run64Rows.map Grid.ofRows
private theorem box27014_9_gram35_run64_eq : (box27014_9_gram35_run32.bind (run row27014Orientation.signs 1 0x9265)) = box27014_9_gram35_run64 := by decide +kernel

private theorem box27014_9_gram35_run : box27014_9_gram29_right.bind (run row27014Orientation.signs 65 0x92655041546065406520a8b991436052986193415041546065406140652091436052504154606540652093415041546065406520914360529341504154606540652050415460504154606540652091435062605254606540506260525460654065205062605254606540506260525460654065209364614350626052546065406340) = box27014_9_gram35_run64 :=
  run_from_eq row27014Orientation.signs 32 33 0x92655041546065406520a8b991436052986193415041546065406140652091436052504154606540652093415041546065406520914360529341504154606540652050415460504154606540652091435062605254606540506260525460654065205062605254606540506260525460654065209364614350626052546065406340 box27014_9_gram35_run0_eq (run_from_eq row27014Orientation.signs 32 1 0x92655041546065406520a8b9914360529861934150415460654061406520914360525041546065406520934150415460654065209143605293415041546065406520 box27014_9_gram35_run32_eq (box27014_9_gram35_run64_eq))

private def box27014_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_9_gram35_run64 0 0 0 6 (82002807426576) false).map Grid.toRows)
private def box27014_9_gram35_left : Option (Grid 12) := box27014_9_gram35_leftRows.map Grid.ofRows
private theorem box27014_9_gram35_left_eq : splitChild? row27014Orientation.signs box27014_9_gram35_run64 0 0 0 6 (82002807426576) false = box27014_9_gram35_left := by decide +kernel

private def box27014_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_9_gram35_run64 0 0 0 6 (82002807426576) true).map Grid.toRows)
private def box27014_9_gram35_right : Option (Grid 12) := box27014_9_gram35_rightRows.map Grid.ofRows
private theorem box27014_9_gram35_right_eq : splitChild? row27014Orientation.signs box27014_9_gram35_run64 0 0 0 6 (82002807426576) true = box27014_9_gram35_right := by decide +kernel

private def box27014_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_9_gram35_left.bind (run row27014Orientation.signs 23 0x90439062935260529341526092503250954065409140905395629062506260529341534190415460526065406520))).map Grid.toRows)
private def box27014_9_gram36_run0 : Option (Grid 12) := box27014_9_gram36_run0Rows.map Grid.ofRows
private theorem box27014_9_gram36_run0_eq : (box27014_9_gram35_left.bind (run row27014Orientation.signs 23 0x90439062935260529341526092503250954065409140905395629062506260529341534190415460526065406520)) = box27014_9_gram36_run0 := by decide +kernel

private theorem box27014_9_gram36_run : box27014_9_gram35_left.bind (run row27014Orientation.signs 23 0x90439062935260529341526092503250954065409140905395629062506260529341534190415460526065406520) = box27014_9_gram36_run0 :=
  box27014_9_gram36_run0_eq

def box27014_9_gram36 : Tree 12 := .close 23 0x90439062935260529341526092503250954065409140905395629062506260529341534190415460526065406520
private theorem box27014_9_gram36_checked : box27014_9_gram36.checkToFrom row27014Orientation.signs (fun _ => false) box27014_9_gram35_left = true :=
  Tree.checkToFrom_close_eq box27014_9_gram36_run (by decide +kernel)

private def box27014_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_9_gram35_right.bind (run row27014Orientation.signs 30 0x3194935095409586905395629062853293415041546065406520321085a652a692769064914385627681986193415041546021602150654061406520))).map Grid.toRows)
private def box27014_9_gram37_run0 : Option (Grid 12) := box27014_9_gram37_run0Rows.map Grid.ofRows
private theorem box27014_9_gram37_run0_eq : (box27014_9_gram35_right.bind (run row27014Orientation.signs 30 0x3194935095409586905395629062853293415041546065406520321085a652a692769064914385627681986193415041546021602150654061406520)) = box27014_9_gram37_run0 := by decide +kernel

private theorem box27014_9_gram37_run : box27014_9_gram35_right.bind (run row27014Orientation.signs 30 0x3194935095409586905395629062853293415041546065406520321085a652a692769064914385627681986193415041546021602150654061406520) = box27014_9_gram37_run0 :=
  box27014_9_gram37_run0_eq

def box27014_9_gram37 : Tree 12 := .close 30 0x3194935095409586905395629062853293415041546065406520321085a652a692769064914385627681986193415041546021602150654061406520
private theorem box27014_9_gram37_checked : box27014_9_gram37.checkToFrom row27014Orientation.signs (fun _ => false) box27014_9_gram35_right = true :=
  Tree.checkToFrom_close_eq box27014_9_gram37_run (by decide +kernel)

def box27014_9_gram35 : Tree 12 := .split 65 0x92655041546065406520a8b991436052986193415041546065406140652091436052504154606540652093415041546065406520914360529341504154606540652050415460504154606540652091435062605254606540506260525460654065205062605254606540506260525460654065209364614350626052546065406340 0 6 (82002807426576) box27014_9_gram36 box27014_9_gram37
private theorem box27014_9_gram35_checked : box27014_9_gram35.checkToFrom row27014Orientation.signs (fun _ => false) box27014_9_gram29_right = true :=
  Tree.checkToFrom_split_eq box27014_9_gram35_run box27014_9_gram35_left_eq box27014_9_gram35_right_eq box27014_9_gram36_checked box27014_9_gram37_checked

def box27014_9_gram29 : Tree 12 := .split 1 0x6520 4 6 (-69358615698396) box27014_9_gram30 box27014_9_gram35
private theorem box27014_9_gram29_checked : box27014_9_gram29.checkToFrom row27014Orientation.signs (fun _ => false) box27014_9_gram28_left = true :=
  Tree.checkToFrom_split_eq box27014_9_gram29_run box27014_9_gram29_left_eq box27014_9_gram29_right_eq box27014_9_gram30_checked box27014_9_gram35_checked

private theorem box27014_9_gram38_run : box27014_9_gram28_right.bind (run row27014Orientation.signs 0 0x0) = box27014_9_gram28_right :=
  run_from_zero row27014Orientation.signs 0 box27014_9_gram28_right

private def box27014_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_9_gram28_right 0 0 4 6 (-69358615698396) false).map Grid.toRows)
private def box27014_9_gram38_left : Option (Grid 12) := box27014_9_gram38_leftRows.map Grid.ofRows
private theorem box27014_9_gram38_left_eq : splitChild? row27014Orientation.signs box27014_9_gram28_right 0 0 4 6 (-69358615698396) false = box27014_9_gram38_left := by decide +kernel

private def box27014_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_9_gram28_right 0 0 4 6 (-69358615698396) true).map Grid.toRows)
private def box27014_9_gram38_right : Option (Grid 12) := box27014_9_gram38_rightRows.map Grid.ofRows
private theorem box27014_9_gram38_right_eq : splitChild? row27014Orientation.signs box27014_9_gram28_right 0 0 4 6 (-69358615698396) true = box27014_9_gram38_right := by decide +kernel

private def box27014_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_9_gram38_left.bind (run row27014Orientation.signs 4 0x4296614360436340))).map Grid.toRows)
private def box27014_9_gram39_run0 : Option (Grid 12) := box27014_9_gram39_run0Rows.map Grid.ofRows
private theorem box27014_9_gram39_run0_eq : (box27014_9_gram38_left.bind (run row27014Orientation.signs 4 0x4296614360436340)) = box27014_9_gram39_run0 := by decide +kernel

private theorem box27014_9_gram39_run : box27014_9_gram38_left.bind (run row27014Orientation.signs 4 0x4296614360436340) = box27014_9_gram39_run0 :=
  box27014_9_gram39_run0_eq

private def box27014_9_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_9_gram39_run0 0 0 0 6 (150912369411814) false).map Grid.toRows)
private def box27014_9_gram39_left : Option (Grid 12) := box27014_9_gram39_leftRows.map Grid.ofRows
private theorem box27014_9_gram39_left_eq : splitChild? row27014Orientation.signs box27014_9_gram39_run0 0 0 0 6 (150912369411814) false = box27014_9_gram39_left := by decide +kernel

private def box27014_9_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_9_gram39_run0 0 0 0 6 (150912369411814) true).map Grid.toRows)
private def box27014_9_gram39_right : Option (Grid 12) := box27014_9_gram39_rightRows.map Grid.ofRows
private theorem box27014_9_gram39_right_eq : splitChild? row27014Orientation.signs box27014_9_gram39_run0 0 0 0 6 (150912369411814) true = box27014_9_gram39_right := by decide +kernel

private def box27014_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_9_gram39_left.bind (run row27014Orientation.signs 6 0x906232804210806221606140))).map Grid.toRows)
private def box27014_9_gram40_run0 : Option (Grid 12) := box27014_9_gram40_run0Rows.map Grid.ofRows
private theorem box27014_9_gram40_run0_eq : (box27014_9_gram39_left.bind (run row27014Orientation.signs 6 0x906232804210806221606140)) = box27014_9_gram40_run0 := by decide +kernel

private theorem box27014_9_gram40_run : box27014_9_gram39_left.bind (run row27014Orientation.signs 6 0x906232804210806221606140) = box27014_9_gram40_run0 :=
  box27014_9_gram40_run0_eq

private def box27014_9_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_9_gram40_run0 0 0 4 6 (-92379220116637) false).map Grid.toRows)
private def box27014_9_gram40_left : Option (Grid 12) := box27014_9_gram40_leftRows.map Grid.ofRows
private theorem box27014_9_gram40_left_eq : splitChild? row27014Orientation.signs box27014_9_gram40_run0 0 0 4 6 (-92379220116637) false = box27014_9_gram40_left := by decide +kernel

private def box27014_9_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_9_gram40_run0 0 0 4 6 (-92379220116637) true).map Grid.toRows)
private def box27014_9_gram40_right : Option (Grid 12) := box27014_9_gram40_rightRows.map Grid.ofRows
private theorem box27014_9_gram40_right_eq : splitChild? row27014Orientation.signs box27014_9_gram40_run0 0 0 4 6 (-92379220116637) true = box27014_9_gram40_right := by decide +kernel

private def box27014_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_9_gram40_left.bind (run row27014Orientation.signs 4 0x4062423121606140))).map Grid.toRows)
private def box27014_9_gram41_run0 : Option (Grid 12) := box27014_9_gram41_run0Rows.map Grid.ofRows
private theorem box27014_9_gram41_run0_eq : (box27014_9_gram40_left.bind (run row27014Orientation.signs 4 0x4062423121606140)) = box27014_9_gram41_run0 := by decide +kernel

private theorem box27014_9_gram41_run : box27014_9_gram40_left.bind (run row27014Orientation.signs 4 0x4062423121606140) = box27014_9_gram41_run0 :=
  box27014_9_gram41_run0_eq

def box27014_9_gram41 : Tree 12 := .close 4 0x4062423121606140
private theorem box27014_9_gram41_checked : box27014_9_gram41.checkToFrom row27014Orientation.signs (fun _ => false) box27014_9_gram40_left = true :=
  Tree.checkToFrom_close_eq box27014_9_gram41_run (by decide +kernel)

private def box27014_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_9_gram40_right.bind (run row27014Orientation.signs 6 0x913093109364916490646140))).map Grid.toRows)
private def box27014_9_gram42_run0 : Option (Grid 12) := box27014_9_gram42_run0Rows.map Grid.ofRows
private theorem box27014_9_gram42_run0_eq : (box27014_9_gram40_right.bind (run row27014Orientation.signs 6 0x913093109364916490646140)) = box27014_9_gram42_run0 := by decide +kernel

private theorem box27014_9_gram42_run : box27014_9_gram40_right.bind (run row27014Orientation.signs 6 0x913093109364916490646140) = box27014_9_gram42_run0 :=
  box27014_9_gram42_run0_eq

def box27014_9_gram42 : Tree 12 := .close 6 0x913093109364916490646140
private theorem box27014_9_gram42_checked : box27014_9_gram42.checkToFrom row27014Orientation.signs (fun _ => false) box27014_9_gram40_right = true :=
  Tree.checkToFrom_close_eq box27014_9_gram42_run (by decide +kernel)

def box27014_9_gram40 : Tree 12 := .split 6 0x906232804210806221606140 4 6 (-92379220116637) box27014_9_gram41 box27014_9_gram42
private theorem box27014_9_gram40_checked : box27014_9_gram40.checkToFrom row27014Orientation.signs (fun _ => false) box27014_9_gram39_left = true :=
  Tree.checkToFrom_split_eq box27014_9_gram40_run box27014_9_gram40_left_eq box27014_9_gram40_right_eq box27014_9_gram41_checked box27014_9_gram42_checked

private def box27014_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_9_gram39_right.bind (run row27014Orientation.signs 11 0x10868042604242313280218042108463806221606340))).map Grid.toRows)
private def box27014_9_gram43_run0 : Option (Grid 12) := box27014_9_gram43_run0Rows.map Grid.ofRows
private theorem box27014_9_gram43_run0_eq : (box27014_9_gram39_right.bind (run row27014Orientation.signs 11 0x10868042604242313280218042108463806221606340)) = box27014_9_gram43_run0 := by decide +kernel

private theorem box27014_9_gram43_run : box27014_9_gram39_right.bind (run row27014Orientation.signs 11 0x10868042604242313280218042108463806221606340) = box27014_9_gram43_run0 :=
  box27014_9_gram43_run0_eq

def box27014_9_gram43 : Tree 12 := .close 11 0x10868042604242313280218042108463806221606340
private theorem box27014_9_gram43_checked : box27014_9_gram43.checkToFrom row27014Orientation.signs (fun _ => false) box27014_9_gram39_right = true :=
  Tree.checkToFrom_close_eq box27014_9_gram43_run (by decide +kernel)

def box27014_9_gram39 : Tree 12 := .split 4 0x4296614360436340 0 6 (150912369411814) box27014_9_gram40 box27014_9_gram43
private theorem box27014_9_gram39_checked : box27014_9_gram39.checkToFrom row27014Orientation.signs (fun _ => false) box27014_9_gram38_left = true :=
  Tree.checkToFrom_split_eq box27014_9_gram39_run box27014_9_gram39_left_eq box27014_9_gram39_right_eq box27014_9_gram40_checked box27014_9_gram43_checked

private def box27014_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_9_gram38_right.bind (run row27014Orientation.signs 20 0x93419143934191439341914393419143934191439341927691437681614093649064614360436340))).map Grid.toRows)
private def box27014_9_gram44_run0 : Option (Grid 12) := box27014_9_gram44_run0Rows.map Grid.ofRows
private theorem box27014_9_gram44_run0_eq : (box27014_9_gram38_right.bind (run row27014Orientation.signs 20 0x93419143934191439341914393419143934191439341927691437681614093649064614360436340)) = box27014_9_gram44_run0 := by decide +kernel

private theorem box27014_9_gram44_run : box27014_9_gram38_right.bind (run row27014Orientation.signs 20 0x93419143934191439341914393419143934191439341927691437681614093649064614360436340) = box27014_9_gram44_run0 :=
  box27014_9_gram44_run0_eq

private def box27014_9_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_9_gram44_run0 0 0 0 6 (138035153540992) false).map Grid.toRows)
private def box27014_9_gram44_left : Option (Grid 12) := box27014_9_gram44_leftRows.map Grid.ofRows
private theorem box27014_9_gram44_left_eq : splitChild? row27014Orientation.signs box27014_9_gram44_run0 0 0 0 6 (138035153540992) false = box27014_9_gram44_left := by decide +kernel

private def box27014_9_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_9_gram44_run0 0 0 0 6 (138035153540992) true).map Grid.toRows)
private def box27014_9_gram44_right : Option (Grid 12) := box27014_9_gram44_rightRows.map Grid.ofRows
private theorem box27014_9_gram44_right_eq : splitChild? row27014Orientation.signs box27014_9_gram44_run0 0 0 0 6 (138035153540992) true = box27014_9_gram44_right := by decide +kernel

private def box27014_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_9_gram44_left.bind (run row27014Orientation.signs 19 0x9130931091439043934190319310914393419140931090629031914092769062768190316140))).map Grid.toRows)
private def box27014_9_gram45_run0 : Option (Grid 12) := box27014_9_gram45_run0Rows.map Grid.ofRows
private theorem box27014_9_gram45_run0_eq : (box27014_9_gram44_left.bind (run row27014Orientation.signs 19 0x9130931091439043934190319310914393419140931090629031914092769062768190316140)) = box27014_9_gram45_run0 := by decide +kernel

private theorem box27014_9_gram45_run : box27014_9_gram44_left.bind (run row27014Orientation.signs 19 0x9130931091439043934190319310914393419140931090629031914092769062768190316140) = box27014_9_gram45_run0 :=
  box27014_9_gram45_run0_eq

def box27014_9_gram45 : Tree 12 := .close 19 0x9130931091439043934190319310914393419140931090629031914092769062768190316140
private theorem box27014_9_gram45_checked : box27014_9_gram45.checkToFrom row27014Orientation.signs (fun _ => false) box27014_9_gram44_left = true :=
  Tree.checkToFrom_close_eq box27014_9_gram45_run (by decide +kernel)

private def box27014_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_9_gram44_right.bind (run row27014Orientation.signs 22 0x9341934091409043903193109143934190319143936293419140321090622180218692768063768163406140))).map Grid.toRows)
private def box27014_9_gram46_run0 : Option (Grid 12) := box27014_9_gram46_run0Rows.map Grid.ofRows
private theorem box27014_9_gram46_run0_eq : (box27014_9_gram44_right.bind (run row27014Orientation.signs 22 0x9341934091409043903193109143934190319143936293419140321090622180218692768063768163406140)) = box27014_9_gram46_run0 := by decide +kernel

private theorem box27014_9_gram46_run : box27014_9_gram44_right.bind (run row27014Orientation.signs 22 0x9341934091409043903193109143934190319143936293419140321090622180218692768063768163406140) = box27014_9_gram46_run0 :=
  box27014_9_gram46_run0_eq

def box27014_9_gram46 : Tree 12 := .close 22 0x9341934091409043903193109143934190319143936293419140321090622180218692768063768163406140
private theorem box27014_9_gram46_checked : box27014_9_gram46.checkToFrom row27014Orientation.signs (fun _ => false) box27014_9_gram44_right = true :=
  Tree.checkToFrom_close_eq box27014_9_gram46_run (by decide +kernel)

def box27014_9_gram44 : Tree 12 := .split 20 0x93419143934191439341914393419143934191439341927691437681614093649064614360436340 0 6 (138035153540992) box27014_9_gram45 box27014_9_gram46
private theorem box27014_9_gram44_checked : box27014_9_gram44.checkToFrom row27014Orientation.signs (fun _ => false) box27014_9_gram38_right = true :=
  Tree.checkToFrom_split_eq box27014_9_gram44_run box27014_9_gram44_left_eq box27014_9_gram44_right_eq box27014_9_gram45_checked box27014_9_gram46_checked

def box27014_9_gram38 : Tree 12 := .split 0 0x0 4 6 (-69358615698396) box27014_9_gram39 box27014_9_gram44
private theorem box27014_9_gram38_checked : box27014_9_gram38.checkToFrom row27014Orientation.signs (fun _ => false) box27014_9_gram28_right = true :=
  Tree.checkToFrom_split_eq box27014_9_gram38_run box27014_9_gram38_left_eq box27014_9_gram38_right_eq box27014_9_gram39_checked box27014_9_gram44_checked

def box27014_9_gram28 : Tree 12 := .split 0 0x0 0 6 (111741379629840) box27014_9_gram29 box27014_9_gram38
private theorem box27014_9_gram28_checked : box27014_9_gram28.checkToFrom row27014Orientation.signs (fun _ => false) box27014_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27014_9_gram28_run box27014_9_gram28_left_eq box27014_9_gram28_right_eq box27014_9_gram29_checked box27014_9_gram38_checked

def box27014_9_gram0 : Tree 12 := .split 9 0x541092b7b287502121507182615260525021 4 6 (-115399824534878) box27014_9_gram1 box27014_9_gram28
private theorem box27014_9_gram0_checked : box27014_9_gram0.checkToFrom row27014Orientation.signs (fun _ => false) box27014_9_start = true :=
  Tree.checkToFrom_split_eq box27014_9_gram0_run box27014_9_gram0_left_eq box27014_9_gram0_right_eq box27014_9_gram1_checked box27014_9_gram28_checked

def box27014_9 : CoherenceTree 12 := .box box27014_9_gram0

theorem box27014_9_checked : box27014_9.withAngles row27014Pattern row27014Orientation.signs row27014Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27014Pattern) (s := row27014Orientation.signs) (cuts := row27014Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box27014_9_gram0)
    box27014_9_start_eq box27014_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
