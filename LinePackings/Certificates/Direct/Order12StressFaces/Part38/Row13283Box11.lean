module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part38.Row13283Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part38.Row13283Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13283 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13283_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13283Pattern row13283Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box13283_11_start : Option (Grid 12) := box13283_11_startRows.map Grid.ofRows
private theorem box13283_11_start_eq : (some (angleStart row13283Pattern row13283Cuts (207851678114774, 208221114021707))) = box13283_11_start := by decide +kernel

private def box13283_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_11_start.bind (run row13283Orientation.signs 9 0x2130321040312130321064b943a542852130))).map Grid.toRows)
private def box13283_11_gram0_run0 : Option (Grid 12) := box13283_11_gram0_run0Rows.map Grid.ofRows
private theorem box13283_11_gram0_run0_eq : (box13283_11_start.bind (run row13283Orientation.signs 9 0x2130321040312130321064b943a542852130)) = box13283_11_gram0_run0 := by decide +kernel

private theorem box13283_11_gram0_run : box13283_11_start.bind (run row13283Orientation.signs 9 0x2130321040312130321064b943a542852130) = box13283_11_gram0_run0 :=
  box13283_11_gram0_run0_eq

private def box13283_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_11_gram0_run0 0 0 4 5 (116858542213402) false).map Grid.toRows)
private def box13283_11_gram0_left : Option (Grid 12) := box13283_11_gram0_leftRows.map Grid.ofRows
private theorem box13283_11_gram0_left_eq : splitChild? row13283Orientation.signs box13283_11_gram0_run0 0 0 4 5 (116858542213402) false = box13283_11_gram0_left := by decide +kernel

private def box13283_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_11_gram0_run0 0 0 4 5 (116858542213402) true).map Grid.toRows)
private def box13283_11_gram0_right : Option (Grid 12) := box13283_11_gram0_rightRows.map Grid.ofRows
private theorem box13283_11_gram0_right_eq : splitChild? row13283Orientation.signs box13283_11_gram0_run0 0 0 4 5 (116858542213402) true = box13283_11_gram0_right := by decide +kernel

private theorem box13283_11_gram1_run : box13283_11_gram0_left.bind (run row13283Orientation.signs 0 0x0) = box13283_11_gram0_left :=
  run_from_zero row13283Orientation.signs 0 box13283_11_gram0_left

private def box13283_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_11_gram0_left 0 0 4 6 (-115052523533645) false).map Grid.toRows)
private def box13283_11_gram1_left : Option (Grid 12) := box13283_11_gram1_leftRows.map Grid.ofRows
private theorem box13283_11_gram1_left_eq : splitChild? row13283Orientation.signs box13283_11_gram0_left 0 0 4 6 (-115052523533645) false = box13283_11_gram1_left := by decide +kernel

private def box13283_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_11_gram0_left 0 0 4 6 (-115052523533645) true).map Grid.toRows)
private def box13283_11_gram1_right : Option (Grid 12) := box13283_11_gram1_rightRows.map Grid.ofRows
private theorem box13283_11_gram1_right_eq : splitChild? row13283Orientation.signs box13283_11_gram0_left 0 0 4 6 (-115052523533645) true = box13283_11_gram1_right := by decide +kernel

private def box13283_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_11_gram1_left.bind (run row13283Orientation.signs 4 0x4031437174b68654))).map Grid.toRows)
private def box13283_11_gram2_run0 : Option (Grid 12) := box13283_11_gram2_run0Rows.map Grid.ofRows
private theorem box13283_11_gram2_run0_eq : (box13283_11_gram1_left.bind (run row13283Orientation.signs 4 0x4031437174b68654)) = box13283_11_gram2_run0 := by decide +kernel

private theorem box13283_11_gram2_run : box13283_11_gram1_left.bind (run row13283Orientation.signs 4 0x4031437174b68654) = box13283_11_gram2_run0 :=
  box13283_11_gram2_run0_eq

private def box13283_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_11_gram2_run0 0 0 4 5 (71177256309250) false).map Grid.toRows)
private def box13283_11_gram2_left : Option (Grid 12) := box13283_11_gram2_leftRows.map Grid.ofRows
private theorem box13283_11_gram2_left_eq : splitChild? row13283Orientation.signs box13283_11_gram2_run0 0 0 4 5 (71177256309250) false = box13283_11_gram2_left := by decide +kernel

private def box13283_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_11_gram2_run0 0 0 4 5 (71177256309250) true).map Grid.toRows)
private def box13283_11_gram2_right : Option (Grid 12) := box13283_11_gram2_rightRows.map Grid.ofRows
private theorem box13283_11_gram2_right_eq : splitChild? row13283Orientation.signs box13283_11_gram2_run0 0 0 4 5 (71177256309250) true = box13283_11_gram2_right := by decide +kernel

private theorem box13283_11_gram3_run : box13283_11_gram2_left.bind (run row13283Orientation.signs 0 0x0) = box13283_11_gram2_left :=
  run_from_zero row13283Orientation.signs 0 box13283_11_gram2_left

private def box13283_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_11_gram2_left 0 0 4 6 (-159830800097918) false).map Grid.toRows)
private def box13283_11_gram3_left : Option (Grid 12) := box13283_11_gram3_leftRows.map Grid.ofRows
private theorem box13283_11_gram3_left_eq : splitChild? row13283Orientation.signs box13283_11_gram2_left 0 0 4 6 (-159830800097918) false = box13283_11_gram3_left := by decide +kernel

private def box13283_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_11_gram2_left 0 0 4 6 (-159830800097918) true).map Grid.toRows)
private def box13283_11_gram3_right : Option (Grid 12) := box13283_11_gram3_rightRows.map Grid.ofRows
private theorem box13283_11_gram3_right_eq : splitChild? row13283Orientation.signs box13283_11_gram2_left 0 0 4 6 (-159830800097918) true = box13283_11_gram3_right := by decide +kernel

private def box13283_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_11_gram3_left.bind (run row13283Orientation.signs 22 0x321021943284918484928142428021304285826586943284849243714031428043a774b68496826542658654))).map Grid.toRows)
private def box13283_11_gram4_run0 : Option (Grid 12) := box13283_11_gram4_run0Rows.map Grid.ofRows
private theorem box13283_11_gram4_run0_eq : (box13283_11_gram3_left.bind (run row13283Orientation.signs 22 0x321021943284918484928142428021304285826586943284849243714031428043a774b68496826542658654)) = box13283_11_gram4_run0 := by decide +kernel

private theorem box13283_11_gram4_run : box13283_11_gram3_left.bind (run row13283Orientation.signs 22 0x321021943284918484928142428021304285826586943284849243714031428043a774b68496826542658654) = box13283_11_gram4_run0 :=
  box13283_11_gram4_run0_eq

def box13283_11_gram4 : Tree 12 := .close 22 0x321021943284918484928142428021304285826586943284849243714031428043a774b68496826542658654
private theorem box13283_11_gram4_checked : box13283_11_gram4.checkToFrom row13283Orientation.signs (fun _ => false) box13283_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box13283_11_gram4_run (by decide +kernel)

private theorem box13283_11_gram5_run : box13283_11_gram3_right.bind (run row13283Orientation.signs 0 0x0) = box13283_11_gram3_right :=
  run_from_zero row13283Orientation.signs 0 box13283_11_gram3_right

private def box13283_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_11_gram3_right 0 0 4 5 (48336613357174) false).map Grid.toRows)
private def box13283_11_gram5_left : Option (Grid 12) := box13283_11_gram5_leftRows.map Grid.ofRows
private theorem box13283_11_gram5_left_eq : splitChild? row13283Orientation.signs box13283_11_gram3_right 0 0 4 5 (48336613357174) false = box13283_11_gram5_left := by decide +kernel

private def box13283_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_11_gram3_right 0 0 4 5 (48336613357174) true).map Grid.toRows)
private def box13283_11_gram5_right : Option (Grid 12) := box13283_11_gram5_rightRows.map Grid.ofRows
private theorem box13283_11_gram5_right_eq : splitChild? row13283Orientation.signs box13283_11_gram3_right 0 0 4 5 (48336613357174) true = box13283_11_gram5_right := by decide +kernel

private theorem box13283_11_gram6_run : box13283_11_gram5_left.bind (run row13283Orientation.signs 0 0x0) = box13283_11_gram5_left :=
  run_from_zero row13283Orientation.signs 0 box13283_11_gram5_left

private def box13283_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_11_gram5_left 0 0 4 6 (-137441661815782) false).map Grid.toRows)
private def box13283_11_gram6_left : Option (Grid 12) := box13283_11_gram6_leftRows.map Grid.ofRows
private theorem box13283_11_gram6_left_eq : splitChild? row13283Orientation.signs box13283_11_gram5_left 0 0 4 6 (-137441661815782) false = box13283_11_gram6_left := by decide +kernel

private def box13283_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_11_gram5_left 0 0 4 6 (-137441661815782) true).map Grid.toRows)
private def box13283_11_gram6_right : Option (Grid 12) := box13283_11_gram6_rightRows.map Grid.ofRows
private theorem box13283_11_gram6_right_eq : splitChild? row13283Orientation.signs box13283_11_gram5_left 0 0 4 6 (-137441661815782) true = box13283_11_gram6_right := by decide +kernel

private def box13283_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_11_gram6_left.bind (run row13283Orientation.signs 24 0x843243212130321042a621a6a294328484924280431061b461948492408291bab1a742a6ba968496a2964265a9648654))).map Grid.toRows)
private def box13283_11_gram7_run0 : Option (Grid 12) := box13283_11_gram7_run0Rows.map Grid.ofRows
private theorem box13283_11_gram7_run0_eq : (box13283_11_gram6_left.bind (run row13283Orientation.signs 24 0x843243212130321042a621a6a294328484924280431061b461948492408291bab1a742a6ba968496a2964265a9648654)) = box13283_11_gram7_run0 := by decide +kernel

private theorem box13283_11_gram7_run : box13283_11_gram6_left.bind (run row13283Orientation.signs 24 0x843243212130321042a621a6a294328484924280431061b461948492408291bab1a742a6ba968496a2964265a9648654) = box13283_11_gram7_run0 :=
  box13283_11_gram7_run0_eq

def box13283_11_gram7 : Tree 12 := .close 24 0x843243212130321042a621a6a294328484924280431061b461948492408291bab1a742a6ba968496a2964265a9648654
private theorem box13283_11_gram7_checked : box13283_11_gram7.checkToFrom row13283Orientation.signs (fun _ => false) box13283_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box13283_11_gram7_run (by decide +kernel)

private theorem box13283_11_gram8_run : box13283_11_gram6_right.bind (run row13283Orientation.signs 0 0x0) = box13283_11_gram6_right :=
  run_from_zero row13283Orientation.signs 0 box13283_11_gram6_right

private def box13283_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_11_gram6_right 0 0 4 5 (36916291881136) false).map Grid.toRows)
private def box13283_11_gram8_left : Option (Grid 12) := box13283_11_gram8_leftRows.map Grid.ofRows
private theorem box13283_11_gram8_left_eq : splitChild? row13283Orientation.signs box13283_11_gram6_right 0 0 4 5 (36916291881136) false = box13283_11_gram8_left := by decide +kernel

private def box13283_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_11_gram6_right 0 0 4 5 (36916291881136) true).map Grid.toRows)
private def box13283_11_gram8_right : Option (Grid 12) := box13283_11_gram8_rightRows.map Grid.ofRows
private theorem box13283_11_gram8_right_eq : splitChild? row13283Orientation.signs box13283_11_gram6_right 0 0 4 5 (36916291881136) true = box13283_11_gram8_right := by decide +kernel

private def box13283_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_11_gram8_left.bind (run row13283Orientation.signs 9 0x806586948654605250424280842084964265))).map Grid.toRows)
private def box13283_11_gram9_run0 : Option (Grid 12) := box13283_11_gram9_run0Rows.map Grid.ofRows
private theorem box13283_11_gram9_run0_eq : (box13283_11_gram8_left.bind (run row13283Orientation.signs 9 0x806586948654605250424280842084964265)) = box13283_11_gram9_run0 := by decide +kernel

private theorem box13283_11_gram9_run : box13283_11_gram8_left.bind (run row13283Orientation.signs 9 0x806586948654605250424280842084964265) = box13283_11_gram9_run0 :=
  box13283_11_gram9_run0_eq

def box13283_11_gram9 : Tree 12 := .close 9 0x806586948654605250424280842084964265
private theorem box13283_11_gram9_checked : box13283_11_gram9.checkToFrom row13283Orientation.signs (fun _ => false) box13283_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box13283_11_gram9_run (by decide +kernel)

private def box13283_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_11_gram8_right.bind (run row13283Orientation.signs 10 0x4085846586945084849250428420426584964285))).map Grid.toRows)
private def box13283_11_gram10_run0 : Option (Grid 12) := box13283_11_gram10_run0Rows.map Grid.ofRows
private theorem box13283_11_gram10_run0_eq : (box13283_11_gram8_right.bind (run row13283Orientation.signs 10 0x4085846586945084849250428420426584964285)) = box13283_11_gram10_run0 := by decide +kernel

private theorem box13283_11_gram10_run : box13283_11_gram8_right.bind (run row13283Orientation.signs 10 0x4085846586945084849250428420426584964285) = box13283_11_gram10_run0 :=
  box13283_11_gram10_run0_eq

def box13283_11_gram10 : Tree 12 := .close 10 0x4085846586945084849250428420426584964285
private theorem box13283_11_gram10_checked : box13283_11_gram10.checkToFrom row13283Orientation.signs (fun _ => false) box13283_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box13283_11_gram10_run (by decide +kernel)

def box13283_11_gram8 : Tree 12 := .split 0 0x0 4 5 (36916291881136) box13283_11_gram9 box13283_11_gram10
private theorem box13283_11_gram8_checked : box13283_11_gram8.checkToFrom row13283Orientation.signs (fun _ => false) box13283_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box13283_11_gram8_run box13283_11_gram8_left_eq box13283_11_gram8_right_eq box13283_11_gram9_checked box13283_11_gram10_checked

def box13283_11_gram6 : Tree 12 := .split 0 0x0 4 6 (-137441661815782) box13283_11_gram7 box13283_11_gram8
private theorem box13283_11_gram6_checked : box13283_11_gram6.checkToFrom row13283Orientation.signs (fun _ => false) box13283_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box13283_11_gram6_run box13283_11_gram6_left_eq box13283_11_gram6_right_eq box13283_11_gram7_checked box13283_11_gram8_checked

private def box13283_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_11_gram5_right.bind (run row13283Orientation.signs 3 0x428542658654))).map Grid.toRows)
private def box13283_11_gram11_run0 : Option (Grid 12) := box13283_11_gram11_run0Rows.map Grid.ofRows
private theorem box13283_11_gram11_run0_eq : (box13283_11_gram5_right.bind (run row13283Orientation.signs 3 0x428542658654)) = box13283_11_gram11_run0 := by decide +kernel

private theorem box13283_11_gram11_run : box13283_11_gram5_right.bind (run row13283Orientation.signs 3 0x428542658654) = box13283_11_gram11_run0 :=
  box13283_11_gram11_run0_eq

private def box13283_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_11_gram11_run0 0 0 4 6 (-137441661815782) false).map Grid.toRows)
private def box13283_11_gram11_left : Option (Grid 12) := box13283_11_gram11_leftRows.map Grid.ofRows
private theorem box13283_11_gram11_left_eq : splitChild? row13283Orientation.signs box13283_11_gram11_run0 0 0 4 6 (-137441661815782) false = box13283_11_gram11_left := by decide +kernel

private def box13283_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_11_gram11_run0 0 0 4 6 (-137441661815782) true).map Grid.toRows)
private def box13283_11_gram11_right : Option (Grid 12) := box13283_11_gram11_rightRows.map Grid.ofRows
private theorem box13283_11_gram11_right_eq : splitChild? row13283Orientation.signs box13283_11_gram11_run0 0 0 4 6 (-137441661815782) true = box13283_11_gram11_right := by decide +kernel

private def box13283_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_11_gram11_left.bind (run row13283Orientation.signs 18 0x31202194328484924371428091bab1a774b642a6ba968496a295426595a4ba94a9648654))).map Grid.toRows)
private def box13283_11_gram12_run0 : Option (Grid 12) := box13283_11_gram12_run0Rows.map Grid.ofRows
private theorem box13283_11_gram12_run0_eq : (box13283_11_gram11_left.bind (run row13283Orientation.signs 18 0x31202194328484924371428091bab1a774b642a6ba968496a295426595a4ba94a9648654)) = box13283_11_gram12_run0 := by decide +kernel

private theorem box13283_11_gram12_run : box13283_11_gram11_left.bind (run row13283Orientation.signs 18 0x31202194328484924371428091bab1a774b642a6ba968496a295426595a4ba94a9648654) = box13283_11_gram12_run0 :=
  box13283_11_gram12_run0_eq

def box13283_11_gram12 : Tree 12 := .close 18 0x31202194328484924371428091bab1a774b642a6ba968496a295426595a4ba94a9648654
private theorem box13283_11_gram12_checked : box13283_11_gram12.checkToFrom row13283Orientation.signs (fun _ => false) box13283_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box13283_11_gram12_run (by decide +kernel)

private def box13283_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_11_gram11_right.bind (run row13283Orientation.signs 16 0x91529542914251424280213042a6a2943284849240314280431040828496a964))).map Grid.toRows)
private def box13283_11_gram13_run0 : Option (Grid 12) := box13283_11_gram13_run0Rows.map Grid.ofRows
private theorem box13283_11_gram13_run0_eq : (box13283_11_gram11_right.bind (run row13283Orientation.signs 16 0x91529542914251424280213042a6a2943284849240314280431040828496a964)) = box13283_11_gram13_run0 := by decide +kernel

private theorem box13283_11_gram13_run : box13283_11_gram11_right.bind (run row13283Orientation.signs 16 0x91529542914251424280213042a6a2943284849240314280431040828496a964) = box13283_11_gram13_run0 :=
  box13283_11_gram13_run0_eq

def box13283_11_gram13 : Tree 12 := .close 16 0x91529542914251424280213042a6a2943284849240314280431040828496a964
private theorem box13283_11_gram13_checked : box13283_11_gram13.checkToFrom row13283Orientation.signs (fun _ => false) box13283_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box13283_11_gram13_run (by decide +kernel)

def box13283_11_gram11 : Tree 12 := .split 3 0x428542658654 4 6 (-137441661815782) box13283_11_gram12 box13283_11_gram13
private theorem box13283_11_gram11_checked : box13283_11_gram11.checkToFrom row13283Orientation.signs (fun _ => false) box13283_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box13283_11_gram11_run box13283_11_gram11_left_eq box13283_11_gram11_right_eq box13283_11_gram12_checked box13283_11_gram13_checked

def box13283_11_gram5 : Tree 12 := .split 0 0x0 4 5 (48336613357174) box13283_11_gram6 box13283_11_gram11
private theorem box13283_11_gram5_checked : box13283_11_gram5.checkToFrom row13283Orientation.signs (fun _ => false) box13283_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box13283_11_gram5_run box13283_11_gram5_left_eq box13283_11_gram5_right_eq box13283_11_gram6_checked box13283_11_gram11_checked

def box13283_11_gram3 : Tree 12 := .split 0 0x0 4 6 (-159830800097918) box13283_11_gram4 box13283_11_gram5
private theorem box13283_11_gram3_checked : box13283_11_gram3.checkToFrom row13283Orientation.signs (fun _ => false) box13283_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box13283_11_gram3_run box13283_11_gram3_left_eq box13283_11_gram3_right_eq box13283_11_gram4_checked box13283_11_gram5_checked

private def box13283_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_11_gram2_right.bind (run row13283Orientation.signs 14 0x321021943284914393424280431084924082849664a5428542658654))).map Grid.toRows)
private def box13283_11_gram14_run0 : Option (Grid 12) := box13283_11_gram14_run0Rows.map Grid.ofRows
private theorem box13283_11_gram14_run0_eq : (box13283_11_gram2_right.bind (run row13283Orientation.signs 14 0x321021943284914393424280431084924082849664a5428542658654)) = box13283_11_gram14_run0 := by decide +kernel

private theorem box13283_11_gram14_run : box13283_11_gram2_right.bind (run row13283Orientation.signs 14 0x321021943284914393424280431084924082849664a5428542658654) = box13283_11_gram14_run0 :=
  box13283_11_gram14_run0_eq

def box13283_11_gram14 : Tree 12 := .close 14 0x321021943284914393424280431084924082849664a5428542658654
private theorem box13283_11_gram14_checked : box13283_11_gram14.checkToFrom row13283Orientation.signs (fun _ => false) box13283_11_gram2_right = true :=
  Tree.checkToFrom_close_eq box13283_11_gram14_run (by decide +kernel)

def box13283_11_gram2 : Tree 12 := .split 4 0x4031437174b68654 4 5 (71177256309250) box13283_11_gram3 box13283_11_gram14
private theorem box13283_11_gram2_checked : box13283_11_gram2.checkToFrom row13283Orientation.signs (fun _ => false) box13283_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box13283_11_gram2_run box13283_11_gram2_left_eq box13283_11_gram2_right_eq box13283_11_gram3_checked box13283_11_gram14_checked

private theorem box13283_11_gram15_run : box13283_11_gram1_right.bind (run row13283Orientation.signs 0 0x0) = box13283_11_gram1_right :=
  run_from_zero row13283Orientation.signs 0 box13283_11_gram1_right

private def box13283_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_11_gram1_right 0 0 4 5 (71177256309250) false).map Grid.toRows)
private def box13283_11_gram15_left : Option (Grid 12) := box13283_11_gram15_leftRows.map Grid.ofRows
private theorem box13283_11_gram15_left_eq : splitChild? row13283Orientation.signs box13283_11_gram1_right 0 0 4 5 (71177256309250) false = box13283_11_gram15_left := by decide +kernel

private def box13283_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_11_gram1_right 0 0 4 5 (71177256309250) true).map Grid.toRows)
private def box13283_11_gram15_right : Option (Grid 12) := box13283_11_gram15_rightRows.map Grid.ofRows
private theorem box13283_11_gram15_right_eq : splitChild? row13283Orientation.signs box13283_11_gram1_right 0 0 4 5 (71177256309250) true = box13283_11_gram15_right := by decide +kernel

private theorem box13283_11_gram16_run : box13283_11_gram15_left.bind (run row13283Orientation.signs 0 0x0) = box13283_11_gram15_left :=
  run_from_zero row13283Orientation.signs 0 box13283_11_gram15_left

private def box13283_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_11_gram15_left 0 0 4 6 (-70274246969372) false).map Grid.toRows)
private def box13283_11_gram16_left : Option (Grid 12) := box13283_11_gram16_leftRows.map Grid.ofRows
private theorem box13283_11_gram16_left_eq : splitChild? row13283Orientation.signs box13283_11_gram15_left 0 0 4 6 (-70274246969372) false = box13283_11_gram16_left := by decide +kernel

private def box13283_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_11_gram15_left 0 0 4 6 (-70274246969372) true).map Grid.toRows)
private def box13283_11_gram16_right : Option (Grid 12) := box13283_11_gram16_rightRows.map Grid.ofRows
private theorem box13283_11_gram16_right_eq : splitChild? row13283Orientation.signs box13283_11_gram15_left 0 0 4 6 (-70274246969372) true = box13283_11_gram16_right := by decide +kernel

private def box13283_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_11_gram16_left.bind (run row13283Orientation.signs 1 0xa964))).map Grid.toRows)
private def box13283_11_gram17_run0 : Option (Grid 12) := box13283_11_gram17_run0Rows.map Grid.ofRows
private theorem box13283_11_gram17_run0_eq : (box13283_11_gram16_left.bind (run row13283Orientation.signs 1 0xa964)) = box13283_11_gram17_run0 := by decide +kernel

private theorem box13283_11_gram17_run : box13283_11_gram16_left.bind (run row13283Orientation.signs 1 0xa964) = box13283_11_gram17_run0 :=
  box13283_11_gram17_run0_eq

private def box13283_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_11_gram17_run0 0 0 4 5 (48336613357174) false).map Grid.toRows)
private def box13283_11_gram17_left : Option (Grid 12) := box13283_11_gram17_leftRows.map Grid.ofRows
private theorem box13283_11_gram17_left_eq : splitChild? row13283Orientation.signs box13283_11_gram17_run0 0 0 4 5 (48336613357174) false = box13283_11_gram17_left := by decide +kernel

private def box13283_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_11_gram17_run0 0 0 4 5 (48336613357174) true).map Grid.toRows)
private def box13283_11_gram17_right : Option (Grid 12) := box13283_11_gram17_rightRows.map Grid.ofRows
private theorem box13283_11_gram17_right_eq : splitChild? row13283Orientation.signs box13283_11_gram17_run0 0 0 4 5 (48336613357174) true = box13283_11_gram17_right := by decide +kernel

private def box13283_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_11_gram17_left.bind (run row13283Orientation.signs 4 0x40525042426595a4))).map Grid.toRows)
private def box13283_11_gram18_run0 : Option (Grid 12) := box13283_11_gram18_run0Rows.map Grid.ofRows
private theorem box13283_11_gram18_run0_eq : (box13283_11_gram17_left.bind (run row13283Orientation.signs 4 0x40525042426595a4)) = box13283_11_gram18_run0 := by decide +kernel

private theorem box13283_11_gram18_run : box13283_11_gram17_left.bind (run row13283Orientation.signs 4 0x40525042426595a4) = box13283_11_gram18_run0 :=
  box13283_11_gram18_run0_eq

private def box13283_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_11_gram18_run0 0 0 4 6 (-92663385251509) false).map Grid.toRows)
private def box13283_11_gram18_left : Option (Grid 12) := box13283_11_gram18_leftRows.map Grid.ofRows
private theorem box13283_11_gram18_left_eq : splitChild? row13283Orientation.signs box13283_11_gram18_run0 0 0 4 6 (-92663385251509) false = box13283_11_gram18_left := by decide +kernel

private def box13283_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_11_gram18_run0 0 0 4 6 (-92663385251509) true).map Grid.toRows)
private def box13283_11_gram18_right : Option (Grid 12) := box13283_11_gram18_rightRows.map Grid.ofRows
private theorem box13283_11_gram18_right_eq : splitChild? row13283Orientation.signs box13283_11_gram18_run0 0 0 4 6 (-92663385251509) true = box13283_11_gram18_right := by decide +kernel

private def box13283_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_11_gram18_left.bind (run row13283Orientation.signs 16 0x403143a551646194845091a6a59695a4619491a661946154514250424265a964))).map Grid.toRows)
private def box13283_11_gram19_run0 : Option (Grid 12) := box13283_11_gram19_run0Rows.map Grid.ofRows
private theorem box13283_11_gram19_run0_eq : (box13283_11_gram18_left.bind (run row13283Orientation.signs 16 0x403143a551646194845091a6a59695a4619491a661946154514250424265a964)) = box13283_11_gram19_run0 := by decide +kernel

private theorem box13283_11_gram19_run : box13283_11_gram18_left.bind (run row13283Orientation.signs 16 0x403143a551646194845091a6a59695a4619491a661946154514250424265a964) = box13283_11_gram19_run0 :=
  box13283_11_gram19_run0_eq

private def box13283_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_11_gram19_run0 0 0 4 5 (36916291881136) false).map Grid.toRows)
private def box13283_11_gram19_left : Option (Grid 12) := box13283_11_gram19_leftRows.map Grid.ofRows
private theorem box13283_11_gram19_left_eq : splitChild? row13283Orientation.signs box13283_11_gram19_run0 0 0 4 5 (36916291881136) false = box13283_11_gram19_left := by decide +kernel

private def box13283_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_11_gram19_run0 0 0 4 5 (36916291881136) true).map Grid.toRows)
private def box13283_11_gram19_right : Option (Grid 12) := box13283_11_gram19_rightRows.map Grid.ofRows
private theorem box13283_11_gram19_right_eq : splitChild? row13283Orientation.signs box13283_11_gram19_run0 0 0 4 5 (36916291881136) true = box13283_11_gram19_right := by decide +kernel

private def box13283_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_11_gram19_left.bind (run row13283Orientation.signs 21 0x90859065806595a48694906260525042904140314321213084203210a596849642659564865421544052))).map Grid.toRows)
private def box13283_11_gram20_run0 : Option (Grid 12) := box13283_11_gram20_run0Rows.map Grid.ofRows
private theorem box13283_11_gram20_run0_eq : (box13283_11_gram19_left.bind (run row13283Orientation.signs 21 0x90859065806595a48694906260525042904140314321213084203210a596849642659564865421544052)) = box13283_11_gram20_run0 := by decide +kernel

private theorem box13283_11_gram20_run : box13283_11_gram19_left.bind (run row13283Orientation.signs 21 0x90859065806595a48694906260525042904140314321213084203210a596849642659564865421544052) = box13283_11_gram20_run0 :=
  box13283_11_gram20_run0_eq

def box13283_11_gram20 : Tree 12 := .close 21 0x90859065806595a48694906260525042904140314321213084203210a596849642659564865421544052
private theorem box13283_11_gram20_checked : box13283_11_gram20.checkToFrom row13283Orientation.signs (fun _ => false) box13283_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box13283_11_gram20_run (by decide +kernel)

private def box13283_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_11_gram19_right.bind (run row13283Orientation.signs 26 0x90859065806595a486948654849290626052504290414031432121308420321091a6a59684964265216595645164865461545142))).map Grid.toRows)
private def box13283_11_gram21_run0 : Option (Grid 12) := box13283_11_gram21_run0Rows.map Grid.ofRows
private theorem box13283_11_gram21_run0_eq : (box13283_11_gram19_right.bind (run row13283Orientation.signs 26 0x90859065806595a486948654849290626052504290414031432121308420321091a6a59684964265216595645164865461545142)) = box13283_11_gram21_run0 := by decide +kernel

private theorem box13283_11_gram21_run : box13283_11_gram19_right.bind (run row13283Orientation.signs 26 0x90859065806595a486948654849290626052504290414031432121308420321091a6a59684964265216595645164865461545142) = box13283_11_gram21_run0 :=
  box13283_11_gram21_run0_eq

def box13283_11_gram21 : Tree 12 := .close 26 0x90859065806595a486948654849290626052504290414031432121308420321091a6a59684964265216595645164865461545142
private theorem box13283_11_gram21_checked : box13283_11_gram21.checkToFrom row13283Orientation.signs (fun _ => false) box13283_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box13283_11_gram21_run (by decide +kernel)

def box13283_11_gram19 : Tree 12 := .split 16 0x403143a551646194845091a6a59695a4619491a661946154514250424265a964 4 5 (36916291881136) box13283_11_gram20 box13283_11_gram21
private theorem box13283_11_gram19_checked : box13283_11_gram19.checkToFrom row13283Orientation.signs (fun _ => false) box13283_11_gram18_left = true :=
  Tree.checkToFrom_split_eq box13283_11_gram19_run box13283_11_gram19_left_eq box13283_11_gram19_right_eq box13283_11_gram20_checked box13283_11_gram21_checked

private def box13283_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_11_gram18_right.bind (run row13283Orientation.signs 21 0x509890659062506260525042904140314310915460545062605240525142504240314320426595646054))).map Grid.toRows)
private def box13283_11_gram22_run0 : Option (Grid 12) := box13283_11_gram22_run0Rows.map Grid.ofRows
private theorem box13283_11_gram22_run0_eq : (box13283_11_gram18_right.bind (run row13283Orientation.signs 21 0x509890659062506260525042904140314310915460545062605240525142504240314320426595646054)) = box13283_11_gram22_run0 := by decide +kernel

private theorem box13283_11_gram22_run : box13283_11_gram18_right.bind (run row13283Orientation.signs 21 0x509890659062506260525042904140314310915460545062605240525142504240314320426595646054) = box13283_11_gram22_run0 :=
  box13283_11_gram22_run0_eq

def box13283_11_gram22 : Tree 12 := .close 21 0x509890659062506260525042904140314310915460545062605240525142504240314320426595646054
private theorem box13283_11_gram22_checked : box13283_11_gram22.checkToFrom row13283Orientation.signs (fun _ => false) box13283_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box13283_11_gram22_run (by decide +kernel)

def box13283_11_gram18 : Tree 12 := .split 4 0x40525042426595a4 4 6 (-92663385251509) box13283_11_gram19 box13283_11_gram22
private theorem box13283_11_gram18_checked : box13283_11_gram18.checkToFrom row13283Orientation.signs (fun _ => false) box13283_11_gram17_left = true :=
  Tree.checkToFrom_split_eq box13283_11_gram18_run box13283_11_gram18_left_eq box13283_11_gram18_right_eq box13283_11_gram19_checked box13283_11_gram22_checked

private def box13283_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_11_gram17_right.bind (run row13283Orientation.signs 6 0x4031a89643a5428551a48654))).map Grid.toRows)
private def box13283_11_gram23_run0 : Option (Grid 12) := box13283_11_gram23_run0Rows.map Grid.ofRows
private theorem box13283_11_gram23_run0_eq : (box13283_11_gram17_right.bind (run row13283Orientation.signs 6 0x4031a89643a5428551a48654)) = box13283_11_gram23_run0 := by decide +kernel

private theorem box13283_11_gram23_run : box13283_11_gram17_right.bind (run row13283Orientation.signs 6 0x4031a89643a5428551a48654) = box13283_11_gram23_run0 :=
  box13283_11_gram23_run0_eq

private def box13283_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_11_gram23_run0 0 0 4 6 (-92663385251509) false).map Grid.toRows)
private def box13283_11_gram23_left : Option (Grid 12) := box13283_11_gram23_leftRows.map Grid.ofRows
private theorem box13283_11_gram23_left_eq : splitChild? row13283Orientation.signs box13283_11_gram23_run0 0 0 4 6 (-92663385251509) false = box13283_11_gram23_left := by decide +kernel

private def box13283_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_11_gram23_run0 0 0 4 6 (-92663385251509) true).map Grid.toRows)
private def box13283_11_gram23_right : Option (Grid 12) := box13283_11_gram23_rightRows.map Grid.ofRows
private theorem box13283_11_gram23_right_eq : splitChild? row13283Orientation.signs box13283_11_gram23_run0 0 0 4 6 (-92663385251509) true = box13283_11_gram23_right := by decide +kernel

private def box13283_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_11_gram23_left.bind (run row13283Orientation.signs 2 0x4265a964))).map Grid.toRows)
private def box13283_11_gram24_run0 : Option (Grid 12) := box13283_11_gram24_run0Rows.map Grid.ofRows
private theorem box13283_11_gram24_run0_eq : (box13283_11_gram23_left.bind (run row13283Orientation.signs 2 0x4265a964)) = box13283_11_gram24_run0 := by decide +kernel

private theorem box13283_11_gram24_run : box13283_11_gram23_left.bind (run row13283Orientation.signs 2 0x4265a964) = box13283_11_gram24_run0 :=
  box13283_11_gram24_run0_eq

private def box13283_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_11_gram24_run0 0 0 4 5 (59756934833212) false).map Grid.toRows)
private def box13283_11_gram24_left : Option (Grid 12) := box13283_11_gram24_leftRows.map Grid.ofRows
private theorem box13283_11_gram24_left_eq : splitChild? row13283Orientation.signs box13283_11_gram24_run0 0 0 4 5 (59756934833212) false = box13283_11_gram24_left := by decide +kernel

private def box13283_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_11_gram24_run0 0 0 4 5 (59756934833212) true).map Grid.toRows)
private def box13283_11_gram24_right : Option (Grid 12) := box13283_11_gram24_rightRows.map Grid.ofRows
private theorem box13283_11_gram24_right_eq : splitChild? row13283Orientation.signs box13283_11_gram24_run0 0 0 4 5 (59756934833212) true = box13283_11_gram24_right := by decide +kernel

private def box13283_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_11_gram24_left.bind (run row13283Orientation.signs 21 0x6520509860859065806595a48654906260525042904140314321213084203210a596426595a421545142))).map Grid.toRows)
private def box13283_11_gram25_run0 : Option (Grid 12) := box13283_11_gram25_run0Rows.map Grid.ofRows
private theorem box13283_11_gram25_run0_eq : (box13283_11_gram24_left.bind (run row13283Orientation.signs 21 0x6520509860859065806595a48654906260525042904140314321213084203210a596426595a421545142)) = box13283_11_gram25_run0 := by decide +kernel

private theorem box13283_11_gram25_run : box13283_11_gram24_left.bind (run row13283Orientation.signs 21 0x6520509860859065806595a48654906260525042904140314321213084203210a596426595a421545142) = box13283_11_gram25_run0 :=
  box13283_11_gram25_run0_eq

def box13283_11_gram25 : Tree 12 := .close 21 0x6520509860859065806595a48654906260525042904140314321213084203210a596426595a421545142
private theorem box13283_11_gram25_checked : box13283_11_gram25.checkToFrom row13283Orientation.signs (fun _ => false) box13283_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box13283_11_gram25_run (by decide +kernel)

private def box13283_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_11_gram24_right.bind (run row13283Orientation.signs 14 0x6520508660858694865460525042403142808420849643a542658654))).map Grid.toRows)
private def box13283_11_gram26_run0 : Option (Grid 12) := box13283_11_gram26_run0Rows.map Grid.ofRows
private theorem box13283_11_gram26_run0_eq : (box13283_11_gram24_right.bind (run row13283Orientation.signs 14 0x6520508660858694865460525042403142808420849643a542658654)) = box13283_11_gram26_run0 := by decide +kernel

private theorem box13283_11_gram26_run : box13283_11_gram24_right.bind (run row13283Orientation.signs 14 0x6520508660858694865460525042403142808420849643a542658654) = box13283_11_gram26_run0 :=
  box13283_11_gram26_run0_eq

def box13283_11_gram26 : Tree 12 := .close 14 0x6520508660858694865460525042403142808420849643a542658654
private theorem box13283_11_gram26_checked : box13283_11_gram26.checkToFrom row13283Orientation.signs (fun _ => false) box13283_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box13283_11_gram26_run (by decide +kernel)

def box13283_11_gram24 : Tree 12 := .split 2 0x4265a964 4 5 (59756934833212) box13283_11_gram25 box13283_11_gram26
private theorem box13283_11_gram24_checked : box13283_11_gram24.checkToFrom row13283Orientation.signs (fun _ => false) box13283_11_gram23_left = true :=
  Tree.checkToFrom_split_eq box13283_11_gram24_run box13283_11_gram24_left_eq box13283_11_gram24_right_eq box13283_11_gram25_checked box13283_11_gram26_checked

private def box13283_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_11_gram23_right.bind (run row13283Orientation.signs 31 0x806586948652605250428432425182314031432121308120321081a52165619491546152514221303210a596956421544052514250428496426595a4a964))).map Grid.toRows)
private def box13283_11_gram27_run0 : Option (Grid 12) := box13283_11_gram27_run0Rows.map Grid.ofRows
private theorem box13283_11_gram27_run0_eq : (box13283_11_gram23_right.bind (run row13283Orientation.signs 31 0x806586948652605250428432425182314031432121308120321081a52165619491546152514221303210a596956421544052514250428496426595a4a964)) = box13283_11_gram27_run0 := by decide +kernel

private theorem box13283_11_gram27_run : box13283_11_gram23_right.bind (run row13283Orientation.signs 31 0x806586948652605250428432425182314031432121308120321081a52165619491546152514221303210a596956421544052514250428496426595a4a964) = box13283_11_gram27_run0 :=
  box13283_11_gram27_run0_eq

def box13283_11_gram27 : Tree 12 := .close 31 0x806586948652605250428432425182314031432121308120321081a52165619491546152514221303210a596956421544052514250428496426595a4a964
private theorem box13283_11_gram27_checked : box13283_11_gram27.checkToFrom row13283Orientation.signs (fun _ => false) box13283_11_gram23_right = true :=
  Tree.checkToFrom_close_eq box13283_11_gram27_run (by decide +kernel)

def box13283_11_gram23 : Tree 12 := .split 6 0x4031a89643a5428551a48654 4 6 (-92663385251509) box13283_11_gram24 box13283_11_gram27
private theorem box13283_11_gram23_checked : box13283_11_gram23.checkToFrom row13283Orientation.signs (fun _ => false) box13283_11_gram17_right = true :=
  Tree.checkToFrom_split_eq box13283_11_gram23_run box13283_11_gram23_left_eq box13283_11_gram23_right_eq box13283_11_gram24_checked box13283_11_gram27_checked

def box13283_11_gram17 : Tree 12 := .split 1 0xa964 4 5 (48336613357174) box13283_11_gram18 box13283_11_gram23
private theorem box13283_11_gram17_checked : box13283_11_gram17.checkToFrom row13283Orientation.signs (fun _ => false) box13283_11_gram16_left = true :=
  Tree.checkToFrom_split_eq box13283_11_gram17_run box13283_11_gram17_left_eq box13283_11_gram17_right_eq box13283_11_gram18_checked box13283_11_gram23_checked

private def box13283_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_11_gram16_right.bind (run row13283Orientation.signs 5 0xa96464a9a96464a9a964))).map Grid.toRows)
private def box13283_11_gram28_run0 : Option (Grid 12) := box13283_11_gram28_run0Rows.map Grid.ofRows
private theorem box13283_11_gram28_run0_eq : (box13283_11_gram16_right.bind (run row13283Orientation.signs 5 0xa96464a9a96464a9a964)) = box13283_11_gram28_run0 := by decide +kernel

private theorem box13283_11_gram28_run : box13283_11_gram16_right.bind (run row13283Orientation.signs 5 0xa96464a9a96464a9a964) = box13283_11_gram28_run0 :=
  box13283_11_gram28_run0_eq

def box13283_11_gram28 : Tree 12 := .close 5 0xa96464a9a96464a9a964
private theorem box13283_11_gram28_checked : box13283_11_gram28.checkToFrom row13283Orientation.signs (fun _ => false) box13283_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box13283_11_gram28_run (by decide +kernel)

def box13283_11_gram16 : Tree 12 := .split 0 0x0 4 6 (-70274246969372) box13283_11_gram17 box13283_11_gram28
private theorem box13283_11_gram16_checked : box13283_11_gram16.checkToFrom row13283Orientation.signs (fun _ => false) box13283_11_gram15_left = true :=
  Tree.checkToFrom_split_eq box13283_11_gram16_run box13283_11_gram16_left_eq box13283_11_gram16_right_eq box13283_11_gram17_checked box13283_11_gram28_checked

private def box13283_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_11_gram15_right.bind (run row13283Orientation.signs 4 0x403143a5428551a4))).map Grid.toRows)
private def box13283_11_gram29_run0 : Option (Grid 12) := box13283_11_gram29_run0Rows.map Grid.ofRows
private theorem box13283_11_gram29_run0_eq : (box13283_11_gram15_right.bind (run row13283Orientation.signs 4 0x403143a5428551a4)) = box13283_11_gram29_run0 := by decide +kernel

private theorem box13283_11_gram29_run : box13283_11_gram15_right.bind (run row13283Orientation.signs 4 0x403143a5428551a4) = box13283_11_gram29_run0 :=
  box13283_11_gram29_run0_eq

private def box13283_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_11_gram29_run0 0 0 4 6 (-70274246969372) false).map Grid.toRows)
private def box13283_11_gram29_left : Option (Grid 12) := box13283_11_gram29_leftRows.map Grid.ofRows
private theorem box13283_11_gram29_left_eq : splitChild? row13283Orientation.signs box13283_11_gram29_run0 0 0 4 6 (-70274246969372) false = box13283_11_gram29_left := by decide +kernel

private def box13283_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_11_gram29_run0 0 0 4 6 (-70274246969372) true).map Grid.toRows)
private def box13283_11_gram29_right : Option (Grid 12) := box13283_11_gram29_rightRows.map Grid.ofRows
private theorem box13283_11_gram29_right_eq : splitChild? row13283Orientation.signs box13283_11_gram29_run0 0 0 4 6 (-70274246969372) true = box13283_11_gram29_right := by decide +kernel

private def box13283_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_11_gram29_left.bind (run row13283Orientation.signs 1 0xa964))).map Grid.toRows)
private def box13283_11_gram30_run0 : Option (Grid 12) := box13283_11_gram30_run0Rows.map Grid.ofRows
private theorem box13283_11_gram30_run0_eq : (box13283_11_gram29_left.bind (run row13283Orientation.signs 1 0xa964)) = box13283_11_gram30_run0 := by decide +kernel

private theorem box13283_11_gram30_run : box13283_11_gram29_left.bind (run row13283Orientation.signs 1 0xa964) = box13283_11_gram30_run0 :=
  box13283_11_gram30_run0_eq

private def box13283_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_11_gram30_run0 0 0 4 5 (94017899261326) false).map Grid.toRows)
private def box13283_11_gram30_left : Option (Grid 12) := box13283_11_gram30_leftRows.map Grid.ofRows
private theorem box13283_11_gram30_left_eq : splitChild? row13283Orientation.signs box13283_11_gram30_run0 0 0 4 5 (94017899261326) false = box13283_11_gram30_left := by decide +kernel

private def box13283_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_11_gram30_run0 0 0 4 5 (94017899261326) true).map Grid.toRows)
private def box13283_11_gram30_right : Option (Grid 12) := box13283_11_gram30_rightRows.map Grid.ofRows
private theorem box13283_11_gram30_right_eq : splitChild? row13283Orientation.signs box13283_11_gram30_run0 0 0 4 5 (94017899261326) true = box13283_11_gram30_right := by decide +kernel

private theorem box13283_11_gram31_run : box13283_11_gram30_left.bind (run row13283Orientation.signs 0 0x0) = box13283_11_gram30_left :=
  run_from_zero row13283Orientation.signs 0 box13283_11_gram30_left

private def box13283_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_11_gram30_left 0 0 4 6 (-92663385251509) false).map Grid.toRows)
private def box13283_11_gram31_left : Option (Grid 12) := box13283_11_gram31_leftRows.map Grid.ofRows
private theorem box13283_11_gram31_left_eq : splitChild? row13283Orientation.signs box13283_11_gram30_left 0 0 4 6 (-92663385251509) false = box13283_11_gram31_left := by decide +kernel

private def box13283_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_11_gram30_left 0 0 4 6 (-92663385251509) true).map Grid.toRows)
private def box13283_11_gram31_right : Option (Grid 12) := box13283_11_gram31_rightRows.map Grid.ofRows
private theorem box13283_11_gram31_right_eq : splitChild? row13283Orientation.signs box13283_11_gram30_left 0 0 4 6 (-92663385251509) true = box13283_11_gram31_right := by decide +kernel

private def box13283_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_11_gram31_left.bind (run row13283Orientation.signs 2 0x84968654))).map Grid.toRows)
private def box13283_11_gram32_run0 : Option (Grid 12) := box13283_11_gram32_run0Rows.map Grid.ofRows
private theorem box13283_11_gram32_run0_eq : (box13283_11_gram31_left.bind (run row13283Orientation.signs 2 0x84968654)) = box13283_11_gram32_run0 := by decide +kernel

private theorem box13283_11_gram32_run : box13283_11_gram31_left.bind (run row13283Orientation.signs 2 0x84968654) = box13283_11_gram32_run0 :=
  box13283_11_gram32_run0_eq

private def box13283_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_11_gram32_run0 0 0 4 5 (82597577785288) false).map Grid.toRows)
private def box13283_11_gram32_left : Option (Grid 12) := box13283_11_gram32_leftRows.map Grid.ofRows
private theorem box13283_11_gram32_left_eq : splitChild? row13283Orientation.signs box13283_11_gram32_run0 0 0 4 5 (82597577785288) false = box13283_11_gram32_left := by decide +kernel

private def box13283_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_11_gram32_run0 0 0 4 5 (82597577785288) true).map Grid.toRows)
private def box13283_11_gram32_right : Option (Grid 12) := box13283_11_gram32_rightRows.map Grid.ofRows
private theorem box13283_11_gram32_right_eq : splitChild? row13283Orientation.signs box13283_11_gram32_run0 0 0 4 5 (82597577785288) true = box13283_11_gram32_right := by decide +kernel

private def box13283_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_11_gram32_left.bind (run row13283Orientation.signs 7 0x8065869460525042428084204265))).map Grid.toRows)
private def box13283_11_gram33_run0 : Option (Grid 12) := box13283_11_gram33_run0Rows.map Grid.ofRows
private theorem box13283_11_gram33_run0_eq : (box13283_11_gram32_left.bind (run row13283Orientation.signs 7 0x8065869460525042428084204265)) = box13283_11_gram33_run0 := by decide +kernel

private theorem box13283_11_gram33_run : box13283_11_gram32_left.bind (run row13283Orientation.signs 7 0x8065869460525042428084204265) = box13283_11_gram33_run0 :=
  box13283_11_gram33_run0_eq

def box13283_11_gram33 : Tree 12 := .close 7 0x8065869460525042428084204265
private theorem box13283_11_gram33_checked : box13283_11_gram33.checkToFrom row13283Orientation.signs (fun _ => false) box13283_11_gram32_left = true :=
  Tree.checkToFrom_close_eq box13283_11_gram33_run (by decide +kernel)

private def box13283_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_11_gram32_right.bind (run row13283Orientation.signs 6 0x304140828496428542658654))).map Grid.toRows)
private def box13283_11_gram34_run0 : Option (Grid 12) := box13283_11_gram34_run0Rows.map Grid.ofRows
private theorem box13283_11_gram34_run0_eq : (box13283_11_gram32_right.bind (run row13283Orientation.signs 6 0x304140828496428542658654)) = box13283_11_gram34_run0 := by decide +kernel

private theorem box13283_11_gram34_run : box13283_11_gram32_right.bind (run row13283Orientation.signs 6 0x304140828496428542658654) = box13283_11_gram34_run0 :=
  box13283_11_gram34_run0_eq

def box13283_11_gram34 : Tree 12 := .close 6 0x304140828496428542658654
private theorem box13283_11_gram34_checked : box13283_11_gram34.checkToFrom row13283Orientation.signs (fun _ => false) box13283_11_gram32_right = true :=
  Tree.checkToFrom_close_eq box13283_11_gram34_run (by decide +kernel)

def box13283_11_gram32 : Tree 12 := .split 2 0x84968654 4 5 (82597577785288) box13283_11_gram33 box13283_11_gram34
private theorem box13283_11_gram32_checked : box13283_11_gram32.checkToFrom row13283Orientation.signs (fun _ => false) box13283_11_gram31_left = true :=
  Tree.checkToFrom_split_eq box13283_11_gram32_run box13283_11_gram32_left_eq box13283_11_gram32_right_eq box13283_11_gram33_checked box13283_11_gram34_checked

private def box13283_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_11_gram31_right.bind (run row13283Orientation.signs 23 0xa152a261a24142802130321084962165619486546152514284324251403143212130321091b4b154215451424265))).map Grid.toRows)
private def box13283_11_gram35_run0 : Option (Grid 12) := box13283_11_gram35_run0Rows.map Grid.ofRows
private theorem box13283_11_gram35_run0_eq : (box13283_11_gram31_right.bind (run row13283Orientation.signs 23 0xa152a261a24142802130321084962165619486546152514284324251403143212130321091b4b154215451424265)) = box13283_11_gram35_run0 := by decide +kernel

private theorem box13283_11_gram35_run : box13283_11_gram31_right.bind (run row13283Orientation.signs 23 0xa152a261a24142802130321084962165619486546152514284324251403143212130321091b4b154215451424265) = box13283_11_gram35_run0 :=
  box13283_11_gram35_run0_eq

def box13283_11_gram35 : Tree 12 := .close 23 0xa152a261a24142802130321084962165619486546152514284324251403143212130321091b4b154215451424265
private theorem box13283_11_gram35_checked : box13283_11_gram35.checkToFrom row13283Orientation.signs (fun _ => false) box13283_11_gram31_right = true :=
  Tree.checkToFrom_close_eq box13283_11_gram35_run (by decide +kernel)

def box13283_11_gram31 : Tree 12 := .split 0 0x0 4 6 (-92663385251509) box13283_11_gram32 box13283_11_gram35
private theorem box13283_11_gram31_checked : box13283_11_gram31.checkToFrom row13283Orientation.signs (fun _ => false) box13283_11_gram30_left = true :=
  Tree.checkToFrom_split_eq box13283_11_gram31_run box13283_11_gram31_left_eq box13283_11_gram31_right_eq box13283_11_gram32_checked box13283_11_gram35_checked

private def box13283_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_11_gram30_right.bind (run row13283Orientation.signs 21 0x312032842154843243214280321021545142403143212130321084a521545142a8964285426551a48654))).map Grid.toRows)
private def box13283_11_gram36_run0 : Option (Grid 12) := box13283_11_gram36_run0Rows.map Grid.ofRows
private theorem box13283_11_gram36_run0_eq : (box13283_11_gram30_right.bind (run row13283Orientation.signs 21 0x312032842154843243214280321021545142403143212130321084a521545142a8964285426551a48654)) = box13283_11_gram36_run0 := by decide +kernel

private theorem box13283_11_gram36_run : box13283_11_gram30_right.bind (run row13283Orientation.signs 21 0x312032842154843243214280321021545142403143212130321084a521545142a8964285426551a48654) = box13283_11_gram36_run0 :=
  box13283_11_gram36_run0_eq

def box13283_11_gram36 : Tree 12 := .close 21 0x312032842154843243214280321021545142403143212130321084a521545142a8964285426551a48654
private theorem box13283_11_gram36_checked : box13283_11_gram36.checkToFrom row13283Orientation.signs (fun _ => false) box13283_11_gram30_right = true :=
  Tree.checkToFrom_close_eq box13283_11_gram36_run (by decide +kernel)

def box13283_11_gram30 : Tree 12 := .split 1 0xa964 4 5 (94017899261326) box13283_11_gram31 box13283_11_gram36
private theorem box13283_11_gram30_checked : box13283_11_gram30.checkToFrom row13283Orientation.signs (fun _ => false) box13283_11_gram29_left = true :=
  Tree.checkToFrom_split_eq box13283_11_gram30_run box13283_11_gram30_left_eq box13283_11_gram30_right_eq box13283_11_gram31_checked box13283_11_gram36_checked

private def box13283_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_11_gram29_right.bind (run row13283Orientation.signs 5 0xa96464a9a96464a9a964))).map Grid.toRows)
private def box13283_11_gram37_run0 : Option (Grid 12) := box13283_11_gram37_run0Rows.map Grid.ofRows
private theorem box13283_11_gram37_run0_eq : (box13283_11_gram29_right.bind (run row13283Orientation.signs 5 0xa96464a9a96464a9a964)) = box13283_11_gram37_run0 := by decide +kernel

private theorem box13283_11_gram37_run : box13283_11_gram29_right.bind (run row13283Orientation.signs 5 0xa96464a9a96464a9a964) = box13283_11_gram37_run0 :=
  box13283_11_gram37_run0_eq

def box13283_11_gram37 : Tree 12 := .close 5 0xa96464a9a96464a9a964
private theorem box13283_11_gram37_checked : box13283_11_gram37.checkToFrom row13283Orientation.signs (fun _ => false) box13283_11_gram29_right = true :=
  Tree.checkToFrom_close_eq box13283_11_gram37_run (by decide +kernel)

def box13283_11_gram29 : Tree 12 := .split 4 0x403143a5428551a4 4 6 (-70274246969372) box13283_11_gram30 box13283_11_gram37
private theorem box13283_11_gram29_checked : box13283_11_gram29.checkToFrom row13283Orientation.signs (fun _ => false) box13283_11_gram15_right = true :=
  Tree.checkToFrom_split_eq box13283_11_gram29_run box13283_11_gram29_left_eq box13283_11_gram29_right_eq box13283_11_gram30_checked box13283_11_gram37_checked

def box13283_11_gram15 : Tree 12 := .split 0 0x0 4 5 (71177256309250) box13283_11_gram16 box13283_11_gram29
private theorem box13283_11_gram15_checked : box13283_11_gram15.checkToFrom row13283Orientation.signs (fun _ => false) box13283_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box13283_11_gram15_run box13283_11_gram15_left_eq box13283_11_gram15_right_eq box13283_11_gram16_checked box13283_11_gram29_checked

def box13283_11_gram1 : Tree 12 := .split 0 0x0 4 6 (-115052523533645) box13283_11_gram2 box13283_11_gram15
private theorem box13283_11_gram1_checked : box13283_11_gram1.checkToFrom row13283Orientation.signs (fun _ => false) box13283_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box13283_11_gram1_run box13283_11_gram1_left_eq box13283_11_gram1_right_eq box13283_11_gram2_checked box13283_11_gram15_checked

private def box13283_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_11_gram0_right.bind (run row13283Orientation.signs 21 0xa152514242a1a24142802130321084a52154403154a842a851a8a298a89643a5428551a4a954a8548654))).map Grid.toRows)
private def box13283_11_gram38_run0 : Option (Grid 12) := box13283_11_gram38_run0Rows.map Grid.ofRows
private theorem box13283_11_gram38_run0_eq : (box13283_11_gram0_right.bind (run row13283Orientation.signs 21 0xa152514242a1a24142802130321084a52154403154a842a851a8a298a89643a5428551a4a954a8548654)) = box13283_11_gram38_run0 := by decide +kernel

private theorem box13283_11_gram38_run : box13283_11_gram0_right.bind (run row13283Orientation.signs 21 0xa152514242a1a24142802130321084a52154403154a842a851a8a298a89643a5428551a4a954a8548654) = box13283_11_gram38_run0 :=
  box13283_11_gram38_run0_eq

def box13283_11_gram38 : Tree 12 := .close 21 0xa152514242a1a24142802130321084a52154403154a842a851a8a298a89643a5428551a4a954a8548654
private theorem box13283_11_gram38_checked : box13283_11_gram38.checkToFrom row13283Orientation.signs (fun _ => false) box13283_11_gram0_right = true :=
  Tree.checkToFrom_close_eq box13283_11_gram38_run (by decide +kernel)

def box13283_11_gram0 : Tree 12 := .split 9 0x2130321040312130321064b943a542852130 4 5 (116858542213402) box13283_11_gram1 box13283_11_gram38
private theorem box13283_11_gram0_checked : box13283_11_gram0.checkToFrom row13283Orientation.signs (fun _ => false) box13283_11_start = true :=
  Tree.checkToFrom_split_eq box13283_11_gram0_run box13283_11_gram0_left_eq box13283_11_gram0_right_eq box13283_11_gram1_checked box13283_11_gram38_checked

def box13283_11 : CoherenceTree 12 := .box box13283_11_gram0

theorem box13283_11_checked : box13283_11.withAngles row13283Pattern row13283Orientation.signs row13283Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13283Pattern) (s := row13283Orientation.signs) (cuts := row13283Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box13283_11_gram0)
    box13283_11_start_eq box13283_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
