module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part38.Row13283Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part38.Row13283Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13283 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13283_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13283Pattern row13283Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box13283_8_start : Option (Grid 12) := box13283_8_startRows.map Grid.ofRows
private theorem box13283_8_start_eq : (some (angleStart row13283Pattern row13283Cuts (206743370393976, 207112806300908))) = box13283_8_start := by decide +kernel

private def box13283_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_8_start.bind (run row13283Orientation.signs 22 0x50626052213061203210506260522130321050626052213032105062605240312130321043a5428595825062))).map Grid.toRows)
private def box13283_8_gram0_run0 : Option (Grid 12) := box13283_8_gram0_run0Rows.map Grid.ofRows
private theorem box13283_8_gram0_run0_eq : (box13283_8_start.bind (run row13283Orientation.signs 22 0x50626052213061203210506260522130321050626052213032105062605240312130321043a5428595825062)) = box13283_8_gram0_run0 := by decide +kernel

private theorem box13283_8_gram0_run : box13283_8_start.bind (run row13283Orientation.signs 22 0x50626052213061203210506260522130321050626052213032105062605240312130321043a5428595825062) = box13283_8_gram0_run0 :=
  box13283_8_gram0_run0_eq

private def box13283_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_8_gram0_run0 0 0 4 5 (114671920349500) false).map Grid.toRows)
private def box13283_8_gram0_left : Option (Grid 12) := box13283_8_gram0_leftRows.map Grid.ofRows
private theorem box13283_8_gram0_left_eq : splitChild? row13283Orientation.signs box13283_8_gram0_run0 0 0 4 5 (114671920349500) false = box13283_8_gram0_left := by decide +kernel

private def box13283_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_8_gram0_run0 0 0 4 5 (114671920349500) true).map Grid.toRows)
private def box13283_8_gram0_right : Option (Grid 12) := box13283_8_gram0_rightRows.map Grid.ofRows
private theorem box13283_8_gram0_right_eq : splitChild? row13283Orientation.signs box13283_8_gram0_run0 0 0 4 5 (114671920349500) true = box13283_8_gram0_right := by decide +kernel

private theorem box13283_8_gram1_run : box13283_8_gram0_left.bind (run row13283Orientation.signs 0 0x0) = box13283_8_gram0_left :=
  run_from_zero row13283Orientation.signs 0 box13283_8_gram0_left

private def box13283_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_8_gram0_left 0 0 4 6 (-114671920349500) false).map Grid.toRows)
private def box13283_8_gram1_left : Option (Grid 12) := box13283_8_gram1_leftRows.map Grid.ofRows
private theorem box13283_8_gram1_left_eq : splitChild? row13283Orientation.signs box13283_8_gram0_left 0 0 4 6 (-114671920349500) false = box13283_8_gram1_left := by decide +kernel

private def box13283_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_8_gram0_left 0 0 4 6 (-114671920349500) true).map Grid.toRows)
private def box13283_8_gram1_right : Option (Grid 12) := box13283_8_gram1_rightRows.map Grid.ofRows
private theorem box13283_8_gram1_right_eq : splitChild? row13283Orientation.signs box13283_8_gram0_left 0 0 4 6 (-114671920349500) true = box13283_8_gram1_right := by decide +kernel

private def box13283_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_8_gram1_left.bind (run row13283Orientation.signs 4 0x4031437174b68654))).map Grid.toRows)
private def box13283_8_gram2_run0 : Option (Grid 12) := box13283_8_gram2_run0Rows.map Grid.ofRows
private theorem box13283_8_gram2_run0_eq : (box13283_8_gram1_left.bind (run row13283Orientation.signs 4 0x4031437174b68654)) = box13283_8_gram2_run0 := by decide +kernel

private theorem box13283_8_gram2_run : box13283_8_gram1_left.bind (run row13283Orientation.signs 4 0x4031437174b68654) = box13283_8_gram2_run0 :=
  box13283_8_gram2_run0_eq

private def box13283_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_8_gram2_run0 0 0 4 5 (68451477373796) false).map Grid.toRows)
private def box13283_8_gram2_left : Option (Grid 12) := box13283_8_gram2_leftRows.map Grid.ofRows
private theorem box13283_8_gram2_left_eq : splitChild? row13283Orientation.signs box13283_8_gram2_run0 0 0 4 5 (68451477373796) false = box13283_8_gram2_left := by decide +kernel

private def box13283_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_8_gram2_run0 0 0 4 5 (68451477373796) true).map Grid.toRows)
private def box13283_8_gram2_right : Option (Grid 12) := box13283_8_gram2_rightRows.map Grid.ofRows
private theorem box13283_8_gram2_right_eq : splitChild? row13283Orientation.signs box13283_8_gram2_run0 0 0 4 5 (68451477373796) true = box13283_8_gram2_right := by decide +kernel

private theorem box13283_8_gram3_run : box13283_8_gram2_left.bind (run row13283Orientation.signs 0 0x0) = box13283_8_gram2_left :=
  run_from_zero row13283Orientation.signs 0 box13283_8_gram2_left

private def box13283_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_8_gram2_left 0 0 4 6 (-160892363325204) false).map Grid.toRows)
private def box13283_8_gram3_left : Option (Grid 12) := box13283_8_gram3_leftRows.map Grid.ofRows
private theorem box13283_8_gram3_left_eq : splitChild? row13283Orientation.signs box13283_8_gram2_left 0 0 4 6 (-160892363325204) false = box13283_8_gram3_left := by decide +kernel

private def box13283_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_8_gram2_left 0 0 4 6 (-160892363325204) true).map Grid.toRows)
private def box13283_8_gram3_right : Option (Grid 12) := box13283_8_gram3_rightRows.map Grid.ofRows
private theorem box13283_8_gram3_right_eq : splitChild? row13283Orientation.signs box13283_8_gram2_left 0 0 4 6 (-160892363325204) true = box13283_8_gram3_right := by decide +kernel

private def box13283_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_8_gram3_left.bind (run row13283Orientation.signs 26 0x92414280213032104285826586942194328491848492428021304285826586943284849243714031428043a774b6849642658654))).map Grid.toRows)
private def box13283_8_gram4_run0 : Option (Grid 12) := box13283_8_gram4_run0Rows.map Grid.ofRows
private theorem box13283_8_gram4_run0_eq : (box13283_8_gram3_left.bind (run row13283Orientation.signs 26 0x92414280213032104285826586942194328491848492428021304285826586943284849243714031428043a774b6849642658654)) = box13283_8_gram4_run0 := by decide +kernel

private theorem box13283_8_gram4_run : box13283_8_gram3_left.bind (run row13283Orientation.signs 26 0x92414280213032104285826586942194328491848492428021304285826586943284849243714031428043a774b6849642658654) = box13283_8_gram4_run0 :=
  box13283_8_gram4_run0_eq

def box13283_8_gram4 : Tree 12 := .close 26 0x92414280213032104285826586942194328491848492428021304285826586943284849243714031428043a774b6849642658654
private theorem box13283_8_gram4_checked : box13283_8_gram4.checkToFrom row13283Orientation.signs (fun _ => false) box13283_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box13283_8_gram4_run (by decide +kernel)

private theorem box13283_8_gram5_run : box13283_8_gram3_right.bind (run row13283Orientation.signs 0 0x0) = box13283_8_gram3_right :=
  run_from_zero row13283Orientation.signs 0 box13283_8_gram3_right

private def box13283_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_8_gram3_right 0 0 4 5 (45341255885944) false).map Grid.toRows)
private def box13283_8_gram5_left : Option (Grid 12) := box13283_8_gram5_leftRows.map Grid.ofRows
private theorem box13283_8_gram5_left_eq : splitChild? row13283Orientation.signs box13283_8_gram3_right 0 0 4 5 (45341255885944) false = box13283_8_gram5_left := by decide +kernel

private def box13283_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_8_gram3_right 0 0 4 5 (45341255885944) true).map Grid.toRows)
private def box13283_8_gram5_right : Option (Grid 12) := box13283_8_gram5_rightRows.map Grid.ofRows
private theorem box13283_8_gram5_right_eq : splitChild? row13283Orientation.signs box13283_8_gram3_right 0 0 4 5 (45341255885944) true = box13283_8_gram5_right := by decide +kernel

private theorem box13283_8_gram6_run : box13283_8_gram5_left.bind (run row13283Orientation.signs 0 0x0) = box13283_8_gram5_left :=
  run_from_zero row13283Orientation.signs 0 box13283_8_gram5_left

private def box13283_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_8_gram5_left 0 0 4 6 (-137782141837352) false).map Grid.toRows)
private def box13283_8_gram6_left : Option (Grid 12) := box13283_8_gram6_leftRows.map Grid.ofRows
private theorem box13283_8_gram6_left_eq : splitChild? row13283Orientation.signs box13283_8_gram5_left 0 0 4 6 (-137782141837352) false = box13283_8_gram6_left := by decide +kernel

private def box13283_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_8_gram5_left 0 0 4 6 (-137782141837352) true).map Grid.toRows)
private def box13283_8_gram6_right : Option (Grid 12) := box13283_8_gram6_rightRows.map Grid.ofRows
private theorem box13283_8_gram6_right_eq : splitChild? row13283Orientation.signs box13283_8_gram5_left 0 0 4 6 (-137782141837352) true = box13283_8_gram6_right := by decide +kernel

private def box13283_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_8_gram6_left.bind (run row13283Orientation.signs 20 0x31202194328484924280431042a6a2548492408291bab1a742a6ba968496a2964265ba94a9648654))).map Grid.toRows)
private def box13283_8_gram7_run0 : Option (Grid 12) := box13283_8_gram7_run0Rows.map Grid.ofRows
private theorem box13283_8_gram7_run0_eq : (box13283_8_gram6_left.bind (run row13283Orientation.signs 20 0x31202194328484924280431042a6a2548492408291bab1a742a6ba968496a2964265ba94a9648654)) = box13283_8_gram7_run0 := by decide +kernel

private theorem box13283_8_gram7_run : box13283_8_gram6_left.bind (run row13283Orientation.signs 20 0x31202194328484924280431042a6a2548492408291bab1a742a6ba968496a2964265ba94a9648654) = box13283_8_gram7_run0 :=
  box13283_8_gram7_run0_eq

def box13283_8_gram7 : Tree 12 := .close 20 0x31202194328484924280431042a6a2548492408291bab1a742a6ba968496a2964265ba94a9648654
private theorem box13283_8_gram7_checked : box13283_8_gram7.checkToFrom row13283Orientation.signs (fun _ => false) box13283_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box13283_8_gram7_run (by decide +kernel)

private def box13283_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_8_gram6_right.bind (run row13283Orientation.signs 20 0x84204298849640868265869486548492605250428420426542a6a265a59695648496a29695a4a964))).map Grid.toRows)
private def box13283_8_gram8_run0 : Option (Grid 12) := box13283_8_gram8_run0Rows.map Grid.ofRows
private theorem box13283_8_gram8_run0_eq : (box13283_8_gram6_right.bind (run row13283Orientation.signs 20 0x84204298849640868265869486548492605250428420426542a6a265a59695648496a29695a4a964)) = box13283_8_gram8_run0 := by decide +kernel

private theorem box13283_8_gram8_run : box13283_8_gram6_right.bind (run row13283Orientation.signs 20 0x84204298849640868265869486548492605250428420426542a6a265a59695648496a29695a4a964) = box13283_8_gram8_run0 :=
  box13283_8_gram8_run0_eq

def box13283_8_gram8 : Tree 12 := .close 20 0x84204298849640868265869486548492605250428420426542a6a265a59695648496a29695a4a964
private theorem box13283_8_gram8_checked : box13283_8_gram8.checkToFrom row13283Orientation.signs (fun _ => false) box13283_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box13283_8_gram8_run (by decide +kernel)

def box13283_8_gram6 : Tree 12 := .split 0 0x0 4 6 (-137782141837352) box13283_8_gram7 box13283_8_gram8
private theorem box13283_8_gram6_checked : box13283_8_gram6.checkToFrom row13283Orientation.signs (fun _ => false) box13283_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box13283_8_gram6_run box13283_8_gram6_left_eq box13283_8_gram6_right_eq box13283_8_gram7_checked box13283_8_gram8_checked

private def box13283_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_8_gram5_right.bind (run row13283Orientation.signs 3 0x428542658654))).map Grid.toRows)
private def box13283_8_gram9_run0 : Option (Grid 12) := box13283_8_gram9_run0Rows.map Grid.ofRows
private theorem box13283_8_gram9_run0_eq : (box13283_8_gram5_right.bind (run row13283Orientation.signs 3 0x428542658654)) = box13283_8_gram9_run0 := by decide +kernel

private theorem box13283_8_gram9_run : box13283_8_gram5_right.bind (run row13283Orientation.signs 3 0x428542658654) = box13283_8_gram9_run0 :=
  box13283_8_gram9_run0_eq

private def box13283_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_8_gram9_run0 0 0 4 6 (-137782141837352) false).map Grid.toRows)
private def box13283_8_gram9_left : Option (Grid 12) := box13283_8_gram9_leftRows.map Grid.ofRows
private theorem box13283_8_gram9_left_eq : splitChild? row13283Orientation.signs box13283_8_gram9_run0 0 0 4 6 (-137782141837352) false = box13283_8_gram9_left := by decide +kernel

private def box13283_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_8_gram9_run0 0 0 4 6 (-137782141837352) true).map Grid.toRows)
private def box13283_8_gram9_right : Option (Grid 12) := box13283_8_gram9_rightRows.map Grid.ofRows
private theorem box13283_8_gram9_right_eq : splitChild? row13283Orientation.signs box13283_8_gram9_run0 0 0 4 6 (-137782141837352) true = box13283_8_gram9_right := by decide +kernel

private def box13283_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_8_gram9_left.bind (run row13283Orientation.signs 23 0x9241428021304210321021943284849240824371428091bab1a774b642a6ba968496a295426595a4ba94a9648654))).map Grid.toRows)
private def box13283_8_gram10_run0 : Option (Grid 12) := box13283_8_gram10_run0Rows.map Grid.ofRows
private theorem box13283_8_gram10_run0_eq : (box13283_8_gram9_left.bind (run row13283Orientation.signs 23 0x9241428021304210321021943284849240824371428091bab1a774b642a6ba968496a295426595a4ba94a9648654)) = box13283_8_gram10_run0 := by decide +kernel

private theorem box13283_8_gram10_run : box13283_8_gram9_left.bind (run row13283Orientation.signs 23 0x9241428021304210321021943284849240824371428091bab1a774b642a6ba968496a295426595a4ba94a9648654) = box13283_8_gram10_run0 :=
  box13283_8_gram10_run0_eq

def box13283_8_gram10 : Tree 12 := .close 23 0x9241428021304210321021943284849240824371428091bab1a774b642a6ba968496a295426595a4ba94a9648654
private theorem box13283_8_gram10_checked : box13283_8_gram10.checkToFrom row13283Orientation.signs (fun _ => false) box13283_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box13283_8_gram10_run (by decide +kernel)

private def box13283_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_8_gram9_right.bind (run row13283Orientation.signs 25 0x209892a690a6a294a094a0849084825484924082845260525042a0419041403142804310403143104082a896849691a4a964))).map Grid.toRows)
private def box13283_8_gram11_run0 : Option (Grid 12) := box13283_8_gram11_run0Rows.map Grid.ofRows
private theorem box13283_8_gram11_run0_eq : (box13283_8_gram9_right.bind (run row13283Orientation.signs 25 0x209892a690a6a294a094a0849084825484924082845260525042a0419041403142804310403143104082a896849691a4a964)) = box13283_8_gram11_run0 := by decide +kernel

private theorem box13283_8_gram11_run : box13283_8_gram9_right.bind (run row13283Orientation.signs 25 0x209892a690a6a294a094a0849084825484924082845260525042a0419041403142804310403143104082a896849691a4a964) = box13283_8_gram11_run0 :=
  box13283_8_gram11_run0_eq

def box13283_8_gram11 : Tree 12 := .close 25 0x209892a690a6a294a094a0849084825484924082845260525042a0419041403142804310403143104082a896849691a4a964
private theorem box13283_8_gram11_checked : box13283_8_gram11.checkToFrom row13283Orientation.signs (fun _ => false) box13283_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box13283_8_gram11_run (by decide +kernel)

def box13283_8_gram9 : Tree 12 := .split 3 0x428542658654 4 6 (-137782141837352) box13283_8_gram10 box13283_8_gram11
private theorem box13283_8_gram9_checked : box13283_8_gram9.checkToFrom row13283Orientation.signs (fun _ => false) box13283_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box13283_8_gram9_run box13283_8_gram9_left_eq box13283_8_gram9_right_eq box13283_8_gram10_checked box13283_8_gram11_checked

def box13283_8_gram5 : Tree 12 := .split 0 0x0 4 5 (45341255885944) box13283_8_gram6 box13283_8_gram9
private theorem box13283_8_gram5_checked : box13283_8_gram5.checkToFrom row13283Orientation.signs (fun _ => false) box13283_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box13283_8_gram5_run box13283_8_gram5_left_eq box13283_8_gram5_right_eq box13283_8_gram6_checked box13283_8_gram9_checked

def box13283_8_gram3 : Tree 12 := .split 0 0x0 4 6 (-160892363325204) box13283_8_gram4 box13283_8_gram5
private theorem box13283_8_gram3_checked : box13283_8_gram3.checkToFrom row13283Orientation.signs (fun _ => false) box13283_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box13283_8_gram3_run box13283_8_gram3_left_eq box13283_8_gram3_right_eq box13283_8_gram4_checked box13283_8_gram5_checked

private def box13283_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_8_gram2_right.bind (run row13283Orientation.signs 12 0x321021943284918484924280431040828492428584654265))).map Grid.toRows)
private def box13283_8_gram12_run0 : Option (Grid 12) := box13283_8_gram12_run0Rows.map Grid.ofRows
private theorem box13283_8_gram12_run0_eq : (box13283_8_gram2_right.bind (run row13283Orientation.signs 12 0x321021943284918484924280431040828492428584654265)) = box13283_8_gram12_run0 := by decide +kernel

private theorem box13283_8_gram12_run : box13283_8_gram2_right.bind (run row13283Orientation.signs 12 0x321021943284918484924280431040828492428584654265) = box13283_8_gram12_run0 :=
  box13283_8_gram12_run0_eq

def box13283_8_gram12 : Tree 12 := .close 12 0x321021943284918484924280431040828492428584654265
private theorem box13283_8_gram12_checked : box13283_8_gram12.checkToFrom row13283Orientation.signs (fun _ => false) box13283_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box13283_8_gram12_run (by decide +kernel)

def box13283_8_gram2 : Tree 12 := .split 4 0x4031437174b68654 4 5 (68451477373796) box13283_8_gram3 box13283_8_gram12
private theorem box13283_8_gram2_checked : box13283_8_gram2.checkToFrom row13283Orientation.signs (fun _ => false) box13283_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box13283_8_gram2_run box13283_8_gram2_left_eq box13283_8_gram2_right_eq box13283_8_gram3_checked box13283_8_gram12_checked

private def box13283_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_8_gram1_right.bind (run row13283Orientation.signs 1 0x61a4))).map Grid.toRows)
private def box13283_8_gram13_run0 : Option (Grid 12) := box13283_8_gram13_run0Rows.map Grid.ofRows
private theorem box13283_8_gram13_run0_eq : (box13283_8_gram1_right.bind (run row13283Orientation.signs 1 0x61a4)) = box13283_8_gram13_run0 := by decide +kernel

private theorem box13283_8_gram13_run : box13283_8_gram1_right.bind (run row13283Orientation.signs 1 0x61a4) = box13283_8_gram13_run0 :=
  box13283_8_gram13_run0_eq

private def box13283_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_8_gram13_run0 0 0 4 5 (68451477373796) false).map Grid.toRows)
private def box13283_8_gram13_left : Option (Grid 12) := box13283_8_gram13_leftRows.map Grid.ofRows
private theorem box13283_8_gram13_left_eq : splitChild? row13283Orientation.signs box13283_8_gram13_run0 0 0 4 5 (68451477373796) false = box13283_8_gram13_left := by decide +kernel

private def box13283_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_8_gram13_run0 0 0 4 5 (68451477373796) true).map Grid.toRows)
private def box13283_8_gram13_right : Option (Grid 12) := box13283_8_gram13_rightRows.map Grid.ofRows
private theorem box13283_8_gram13_right_eq : splitChild? row13283Orientation.signs box13283_8_gram13_run0 0 0 4 5 (68451477373796) true = box13283_8_gram13_right := by decide +kernel

private theorem box13283_8_gram14_run : box13283_8_gram13_left.bind (run row13283Orientation.signs 0 0x0) = box13283_8_gram13_left :=
  run_from_zero row13283Orientation.signs 0 box13283_8_gram13_left

private def box13283_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_8_gram13_left 0 0 4 6 (-68451477373796) false).map Grid.toRows)
private def box13283_8_gram14_left : Option (Grid 12) := box13283_8_gram14_leftRows.map Grid.ofRows
private theorem box13283_8_gram14_left_eq : splitChild? row13283Orientation.signs box13283_8_gram13_left 0 0 4 6 (-68451477373796) false = box13283_8_gram14_left := by decide +kernel

private def box13283_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_8_gram13_left 0 0 4 6 (-68451477373796) true).map Grid.toRows)
private def box13283_8_gram14_right : Option (Grid 12) := box13283_8_gram14_rightRows.map Grid.ofRows
private theorem box13283_8_gram14_right_eq : splitChild? row13283Orientation.signs box13283_8_gram13_left 0 0 4 6 (-68451477373796) true = box13283_8_gram14_right := by decide +kernel

private def box13283_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_8_gram14_left.bind (run row13283Orientation.signs 1 0xa964))).map Grid.toRows)
private def box13283_8_gram15_run0 : Option (Grid 12) := box13283_8_gram15_run0Rows.map Grid.ofRows
private theorem box13283_8_gram15_run0_eq : (box13283_8_gram14_left.bind (run row13283Orientation.signs 1 0xa964)) = box13283_8_gram15_run0 := by decide +kernel

private theorem box13283_8_gram15_run : box13283_8_gram14_left.bind (run row13283Orientation.signs 1 0xa964) = box13283_8_gram15_run0 :=
  box13283_8_gram15_run0_eq

private def box13283_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_8_gram15_run0 0 0 4 5 (45341255885944) false).map Grid.toRows)
private def box13283_8_gram15_left : Option (Grid 12) := box13283_8_gram15_leftRows.map Grid.ofRows
private theorem box13283_8_gram15_left_eq : splitChild? row13283Orientation.signs box13283_8_gram15_run0 0 0 4 5 (45341255885944) false = box13283_8_gram15_left := by decide +kernel

private def box13283_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_8_gram15_run0 0 0 4 5 (45341255885944) true).map Grid.toRows)
private def box13283_8_gram15_right : Option (Grid 12) := box13283_8_gram15_rightRows.map Grid.ofRows
private theorem box13283_8_gram15_right_eq : splitChild? row13283Orientation.signs box13283_8_gram15_run0 0 0 4 5 (45341255885944) true = box13283_8_gram15_right := by decide +kernel

private def box13283_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_8_gram15_left.bind (run row13283Orientation.signs 32 0x849686545062605284506054506260524031431060545062605240314310605450626052605450626052403143106054506260524031431060545062605240314310605450626052403143106054504240314310403143104052426595a4))).map Grid.toRows)
private def box13283_8_gram16_run0 : Option (Grid 12) := box13283_8_gram16_run0Rows.map Grid.ofRows
private theorem box13283_8_gram16_run0_eq : (box13283_8_gram15_left.bind (run row13283Orientation.signs 32 0x849686545062605284506054506260524031431060545062605240314310605450626052605450626052403143106054506260524031431060545062605240314310605450626052403143106054504240314310403143104052426595a4)) = box13283_8_gram16_run0 := by decide +kernel

private def box13283_8_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_8_gram16_run0.bind (run row13283Orientation.signs 15 0x849686545062605284506054506260524031431060545062605240314310))).map Grid.toRows)
private def box13283_8_gram16_run32 : Option (Grid 12) := box13283_8_gram16_run32Rows.map Grid.ofRows
private theorem box13283_8_gram16_run32_eq : (box13283_8_gram16_run0.bind (run row13283Orientation.signs 15 0x849686545062605284506054506260524031431060545062605240314310)) = box13283_8_gram16_run32 := by decide +kernel

private theorem box13283_8_gram16_run : box13283_8_gram15_left.bind (run row13283Orientation.signs 47 0x849686545062605284506054506260524031431060545062605240314310605450626052605450626052403143106054506260524031431060545062605240314310605450626052403143106054504240314310403143104052426595a4) = box13283_8_gram16_run32 :=
  run_from_eq row13283Orientation.signs 32 15 0x849686545062605284506054506260524031431060545062605240314310605450626052605450626052403143106054506260524031431060545062605240314310605450626052403143106054504240314310403143104052426595a4 box13283_8_gram16_run0_eq (box13283_8_gram16_run32_eq)

private def box13283_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_8_gram16_run32 0 0 4 6 (-91561698861648) false).map Grid.toRows)
private def box13283_8_gram16_left : Option (Grid 12) := box13283_8_gram16_leftRows.map Grid.ofRows
private theorem box13283_8_gram16_left_eq : splitChild? row13283Orientation.signs box13283_8_gram16_run32 0 0 4 6 (-91561698861648) false = box13283_8_gram16_left := by decide +kernel

private def box13283_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_8_gram16_run32 0 0 4 6 (-91561698861648) true).map Grid.toRows)
private def box13283_8_gram16_right : Option (Grid 12) := box13283_8_gram16_rightRows.map Grid.ofRows
private theorem box13283_8_gram16_right_eq : splitChild? row13283Orientation.signs box13283_8_gram16_run32 0 0 4 6 (-91561698861648) true = box13283_8_gram16_right := by decide +kernel

private def box13283_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_8_gram16_left.bind (run row13283Orientation.signs 17 0x80648654608240826052405250424280842084968265426580658694865460528450))).map Grid.toRows)
private def box13283_8_gram17_run0 : Option (Grid 12) := box13283_8_gram17_run0Rows.map Grid.ofRows
private theorem box13283_8_gram17_run0_eq : (box13283_8_gram16_left.bind (run row13283Orientation.signs 17 0x80648654608240826052405250424280842084968265426580658694865460528450)) = box13283_8_gram17_run0 := by decide +kernel

private theorem box13283_8_gram17_run : box13283_8_gram16_left.bind (run row13283Orientation.signs 17 0x80648654608240826052405250424280842084968265426580658694865460528450) = box13283_8_gram17_run0 :=
  box13283_8_gram17_run0_eq

def box13283_8_gram17 : Tree 12 := .close 17 0x80648654608240826052405250424280842084968265426580658694865460528450
private theorem box13283_8_gram17_checked : box13283_8_gram17.checkToFrom row13283Orientation.signs (fun _ => false) box13283_8_gram16_left = true :=
  Tree.checkToFrom_close_eq box13283_8_gram17_run (by decide +kernel)

private def box13283_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_8_gram16_right.bind (run row13283Orientation.signs 14 0x60545062605240315420431050984265906540659564605490629041))).map Grid.toRows)
private def box13283_8_gram18_run0 : Option (Grid 12) := box13283_8_gram18_run0Rows.map Grid.ofRows
private theorem box13283_8_gram18_run0_eq : (box13283_8_gram16_right.bind (run row13283Orientation.signs 14 0x60545062605240315420431050984265906540659564605490629041)) = box13283_8_gram18_run0 := by decide +kernel

private theorem box13283_8_gram18_run : box13283_8_gram16_right.bind (run row13283Orientation.signs 14 0x60545062605240315420431050984265906540659564605490629041) = box13283_8_gram18_run0 :=
  box13283_8_gram18_run0_eq

def box13283_8_gram18 : Tree 12 := .close 14 0x60545062605240315420431050984265906540659564605490629041
private theorem box13283_8_gram18_checked : box13283_8_gram18.checkToFrom row13283Orientation.signs (fun _ => false) box13283_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box13283_8_gram18_run (by decide +kernel)

def box13283_8_gram16 : Tree 12 := .split 47 0x849686545062605284506054506260524031431060545062605240314310605450626052605450626052403143106054506260524031431060545062605240314310605450626052403143106054504240314310403143104052426595a4 4 6 (-91561698861648) box13283_8_gram17 box13283_8_gram18
private theorem box13283_8_gram16_checked : box13283_8_gram16.checkToFrom row13283Orientation.signs (fun _ => false) box13283_8_gram15_left = true :=
  Tree.checkToFrom_split_eq box13283_8_gram16_run box13283_8_gram16_left_eq box13283_8_gram16_right_eq box13283_8_gram17_checked box13283_8_gram18_checked

private def box13283_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_8_gram15_right.bind (run row13283Orientation.signs 4 0x403143a5428551a4))).map Grid.toRows)
private def box13283_8_gram19_run0 : Option (Grid 12) := box13283_8_gram19_run0Rows.map Grid.ofRows
private theorem box13283_8_gram19_run0_eq : (box13283_8_gram15_right.bind (run row13283Orientation.signs 4 0x403143a5428551a4)) = box13283_8_gram19_run0 := by decide +kernel

private theorem box13283_8_gram19_run : box13283_8_gram15_right.bind (run row13283Orientation.signs 4 0x403143a5428551a4) = box13283_8_gram19_run0 :=
  box13283_8_gram19_run0_eq

private def box13283_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_8_gram19_run0 0 0 4 6 (-91561698861648) false).map Grid.toRows)
private def box13283_8_gram19_left : Option (Grid 12) := box13283_8_gram19_leftRows.map Grid.ofRows
private theorem box13283_8_gram19_left_eq : splitChild? row13283Orientation.signs box13283_8_gram19_run0 0 0 4 6 (-91561698861648) false = box13283_8_gram19_left := by decide +kernel

private def box13283_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_8_gram19_run0 0 0 4 6 (-91561698861648) true).map Grid.toRows)
private def box13283_8_gram19_right : Option (Grid 12) := box13283_8_gram19_rightRows.map Grid.ofRows
private theorem box13283_8_gram19_right_eq : splitChild? row13283Orientation.signs box13283_8_gram19_run0 0 0 4 6 (-91561698861648) true = box13283_8_gram19_right := by decide +kernel

private def box13283_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_8_gram19_left.bind (run row13283Orientation.signs 26 0x8065869486545042843240314321321021655164615460525142213032102165619491a6615451425042428084964265a9648654))).map Grid.toRows)
private def box13283_8_gram20_run0 : Option (Grid 12) := box13283_8_gram20_run0Rows.map Grid.ofRows
private theorem box13283_8_gram20_run0_eq : (box13283_8_gram19_left.bind (run row13283Orientation.signs 26 0x8065869486545042843240314321321021655164615460525142213032102165619491a6615451425042428084964265a9648654)) = box13283_8_gram20_run0 := by decide +kernel

private theorem box13283_8_gram20_run : box13283_8_gram19_left.bind (run row13283Orientation.signs 26 0x8065869486545042843240314321321021655164615460525142213032102165619491a6615451425042428084964265a9648654) = box13283_8_gram20_run0 :=
  box13283_8_gram20_run0_eq

def box13283_8_gram20 : Tree 12 := .close 26 0x8065869486545042843240314321321021655164615460525142213032102165619491a6615451425042428084964265a9648654
private theorem box13283_8_gram20_checked : box13283_8_gram20.checkToFrom row13283Orientation.signs (fun _ => false) box13283_8_gram19_left = true :=
  Tree.checkToFrom_close_eq box13283_8_gram20_run (by decide +kernel)

private def box13283_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_8_gram19_right.bind (run row13283Orientation.signs 17 0x54205098906560549062605250429041403143109564915440525142426595a4a964))).map Grid.toRows)
private def box13283_8_gram21_run0 : Option (Grid 12) := box13283_8_gram21_run0Rows.map Grid.ofRows
private theorem box13283_8_gram21_run0_eq : (box13283_8_gram19_right.bind (run row13283Orientation.signs 17 0x54205098906560549062605250429041403143109564915440525142426595a4a964)) = box13283_8_gram21_run0 := by decide +kernel

private theorem box13283_8_gram21_run : box13283_8_gram19_right.bind (run row13283Orientation.signs 17 0x54205098906560549062605250429041403143109564915440525142426595a4a964) = box13283_8_gram21_run0 :=
  box13283_8_gram21_run0_eq

def box13283_8_gram21 : Tree 12 := .close 17 0x54205098906560549062605250429041403143109564915440525142426595a4a964
private theorem box13283_8_gram21_checked : box13283_8_gram21.checkToFrom row13283Orientation.signs (fun _ => false) box13283_8_gram19_right = true :=
  Tree.checkToFrom_close_eq box13283_8_gram21_run (by decide +kernel)

def box13283_8_gram19 : Tree 12 := .split 4 0x403143a5428551a4 4 6 (-91561698861648) box13283_8_gram20 box13283_8_gram21
private theorem box13283_8_gram19_checked : box13283_8_gram19.checkToFrom row13283Orientation.signs (fun _ => false) box13283_8_gram15_right = true :=
  Tree.checkToFrom_split_eq box13283_8_gram19_run box13283_8_gram19_left_eq box13283_8_gram19_right_eq box13283_8_gram20_checked box13283_8_gram21_checked

def box13283_8_gram15 : Tree 12 := .split 1 0xa964 4 5 (45341255885944) box13283_8_gram16 box13283_8_gram19
private theorem box13283_8_gram15_checked : box13283_8_gram15.checkToFrom row13283Orientation.signs (fun _ => false) box13283_8_gram14_left = true :=
  Tree.checkToFrom_split_eq box13283_8_gram15_run box13283_8_gram15_left_eq box13283_8_gram15_right_eq box13283_8_gram16_checked box13283_8_gram19_checked

private def box13283_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_8_gram14_right.bind (run row13283Orientation.signs 31 0x9085906595645064605490436052504290414031431064a942a991b4b9a4ba64a964b164b154405251424031432064a94265a96464a9ba9695a461a4a964))).map Grid.toRows)
private def box13283_8_gram22_run0 : Option (Grid 12) := box13283_8_gram22_run0Rows.map Grid.ofRows
private theorem box13283_8_gram22_run0_eq : (box13283_8_gram14_right.bind (run row13283Orientation.signs 31 0x9085906595645064605490436052504290414031431064a942a991b4b9a4ba64a964b164b154405251424031432064a94265a96464a9ba9695a461a4a964)) = box13283_8_gram22_run0 := by decide +kernel

private theorem box13283_8_gram22_run : box13283_8_gram14_right.bind (run row13283Orientation.signs 31 0x9085906595645064605490436052504290414031431064a942a991b4b9a4ba64a964b164b154405251424031432064a94265a96464a9ba9695a461a4a964) = box13283_8_gram22_run0 :=
  box13283_8_gram22_run0_eq

def box13283_8_gram22 : Tree 12 := .close 31 0x9085906595645064605490436052504290414031431064a942a991b4b9a4ba64a964b164b154405251424031432064a94265a96464a9ba9695a461a4a964
private theorem box13283_8_gram22_checked : box13283_8_gram22.checkToFrom row13283Orientation.signs (fun _ => false) box13283_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box13283_8_gram22_run (by decide +kernel)

def box13283_8_gram14 : Tree 12 := .split 0 0x0 4 6 (-68451477373796) box13283_8_gram15 box13283_8_gram22
private theorem box13283_8_gram14_checked : box13283_8_gram14.checkToFrom row13283Orientation.signs (fun _ => false) box13283_8_gram13_left = true :=
  Tree.checkToFrom_split_eq box13283_8_gram14_run box13283_8_gram14_left_eq box13283_8_gram14_right_eq box13283_8_gram15_checked box13283_8_gram22_checked

private def box13283_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_8_gram13_right.bind (run row13283Orientation.signs 2 0x428551a4))).map Grid.toRows)
private def box13283_8_gram23_run0 : Option (Grid 12) := box13283_8_gram23_run0Rows.map Grid.ofRows
private theorem box13283_8_gram23_run0_eq : (box13283_8_gram13_right.bind (run row13283Orientation.signs 2 0x428551a4)) = box13283_8_gram23_run0 := by decide +kernel

private theorem box13283_8_gram23_run : box13283_8_gram13_right.bind (run row13283Orientation.signs 2 0x428551a4) = box13283_8_gram23_run0 :=
  box13283_8_gram23_run0_eq

private def box13283_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_8_gram23_run0 0 0 4 6 (-68451477373796) false).map Grid.toRows)
private def box13283_8_gram23_left : Option (Grid 12) := box13283_8_gram23_leftRows.map Grid.ofRows
private theorem box13283_8_gram23_left_eq : splitChild? row13283Orientation.signs box13283_8_gram23_run0 0 0 4 6 (-68451477373796) false = box13283_8_gram23_left := by decide +kernel

private def box13283_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_8_gram23_run0 0 0 4 6 (-68451477373796) true).map Grid.toRows)
private def box13283_8_gram23_right : Option (Grid 12) := box13283_8_gram23_rightRows.map Grid.ofRows
private theorem box13283_8_gram23_right_eq : splitChild? row13283Orientation.signs box13283_8_gram23_run0 0 0 4 6 (-68451477373796) true = box13283_8_gram23_right := by decide +kernel

private def box13283_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_8_gram23_left.bind (run row13283Orientation.signs 2 0xa9648654))).map Grid.toRows)
private def box13283_8_gram24_run0 : Option (Grid 12) := box13283_8_gram24_run0Rows.map Grid.ofRows
private theorem box13283_8_gram24_run0_eq : (box13283_8_gram23_left.bind (run row13283Orientation.signs 2 0xa9648654)) = box13283_8_gram24_run0 := by decide +kernel

private theorem box13283_8_gram24_run : box13283_8_gram23_left.bind (run row13283Orientation.signs 2 0xa9648654) = box13283_8_gram24_run0 :=
  box13283_8_gram24_run0_eq

private def box13283_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_8_gram24_run0 0 0 4 5 (91561698861648) false).map Grid.toRows)
private def box13283_8_gram24_left : Option (Grid 12) := box13283_8_gram24_leftRows.map Grid.ofRows
private theorem box13283_8_gram24_left_eq : splitChild? row13283Orientation.signs box13283_8_gram24_run0 0 0 4 5 (91561698861648) false = box13283_8_gram24_left := by decide +kernel

private def box13283_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_8_gram24_run0 0 0 4 5 (91561698861648) true).map Grid.toRows)
private def box13283_8_gram24_right : Option (Grid 12) := box13283_8_gram24_rightRows.map Grid.ofRows
private theorem box13283_8_gram24_right_eq : splitChild? row13283Orientation.signs box13283_8_gram24_run0 0 0 4 5 (91561698861648) true = box13283_8_gram24_right := by decide +kernel

private theorem box13283_8_gram25_run : box13283_8_gram24_left.bind (run row13283Orientation.signs 0 0x0) = box13283_8_gram24_left :=
  run_from_zero row13283Orientation.signs 0 box13283_8_gram24_left

private def box13283_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_8_gram24_left 0 0 4 6 (-91561698861648) false).map Grid.toRows)
private def box13283_8_gram25_left : Option (Grid 12) := box13283_8_gram25_leftRows.map Grid.ofRows
private theorem box13283_8_gram25_left_eq : splitChild? row13283Orientation.signs box13283_8_gram24_left 0 0 4 6 (-91561698861648) false = box13283_8_gram25_left := by decide +kernel

private def box13283_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_8_gram24_left 0 0 4 6 (-91561698861648) true).map Grid.toRows)
private def box13283_8_gram25_right : Option (Grid 12) := box13283_8_gram25_rightRows.map Grid.ofRows
private theorem box13283_8_gram25_right_eq : splitChild? row13283Orientation.signs box13283_8_gram24_left 0 0 4 6 (-91561698861648) true = box13283_8_gram25_right := by decide +kernel

private def box13283_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_8_gram25_left.bind (run row13283Orientation.signs 4 0xba968496a9648654))).map Grid.toRows)
private def box13283_8_gram26_run0 : Option (Grid 12) := box13283_8_gram26_run0Rows.map Grid.ofRows
private theorem box13283_8_gram26_run0_eq : (box13283_8_gram25_left.bind (run row13283Orientation.signs 4 0xba968496a9648654)) = box13283_8_gram26_run0 := by decide +kernel

private theorem box13283_8_gram26_run : box13283_8_gram25_left.bind (run row13283Orientation.signs 4 0xba968496a9648654) = box13283_8_gram26_run0 :=
  box13283_8_gram26_run0_eq

private def box13283_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_8_gram26_run0 0 0 4 5 (80006588117722) false).map Grid.toRows)
private def box13283_8_gram26_left : Option (Grid 12) := box13283_8_gram26_leftRows.map Grid.ofRows
private theorem box13283_8_gram26_left_eq : splitChild? row13283Orientation.signs box13283_8_gram26_run0 0 0 4 5 (80006588117722) false = box13283_8_gram26_left := by decide +kernel

private def box13283_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_8_gram26_run0 0 0 4 5 (80006588117722) true).map Grid.toRows)
private def box13283_8_gram26_right : Option (Grid 12) := box13283_8_gram26_rightRows.map Grid.ofRows
private theorem box13283_8_gram26_right_eq : splitChild? row13283Orientation.signs box13283_8_gram26_run0 0 0 4 5 (80006588117722) true = box13283_8_gram26_right := by decide +kernel

private def box13283_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_8_gram26_left.bind (run row13283Orientation.signs 7 0x8065869460525042428084204265))).map Grid.toRows)
private def box13283_8_gram27_run0 : Option (Grid 12) := box13283_8_gram27_run0Rows.map Grid.ofRows
private theorem box13283_8_gram27_run0_eq : (box13283_8_gram26_left.bind (run row13283Orientation.signs 7 0x8065869460525042428084204265)) = box13283_8_gram27_run0 := by decide +kernel

private theorem box13283_8_gram27_run : box13283_8_gram26_left.bind (run row13283Orientation.signs 7 0x8065869460525042428084204265) = box13283_8_gram27_run0 :=
  box13283_8_gram27_run0_eq

def box13283_8_gram27 : Tree 12 := .close 7 0x8065869460525042428084204265
private theorem box13283_8_gram27_checked : box13283_8_gram27.checkToFrom row13283Orientation.signs (fun _ => false) box13283_8_gram26_left = true :=
  Tree.checkToFrom_close_eq box13283_8_gram27_run (by decide +kernel)

private def box13283_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_8_gram26_right.bind (run row13283Orientation.signs 14 0x8420421021b991b4b254b15440825142849642854265b9a4ba548654))).map Grid.toRows)
private def box13283_8_gram28_run0 : Option (Grid 12) := box13283_8_gram28_run0Rows.map Grid.ofRows
private theorem box13283_8_gram28_run0_eq : (box13283_8_gram26_right.bind (run row13283Orientation.signs 14 0x8420421021b991b4b254b15440825142849642854265b9a4ba548654)) = box13283_8_gram28_run0 := by decide +kernel

private theorem box13283_8_gram28_run : box13283_8_gram26_right.bind (run row13283Orientation.signs 14 0x8420421021b991b4b254b15440825142849642854265b9a4ba548654) = box13283_8_gram28_run0 :=
  box13283_8_gram28_run0_eq

def box13283_8_gram28 : Tree 12 := .close 14 0x8420421021b991b4b254b15440825142849642854265b9a4ba548654
private theorem box13283_8_gram28_checked : box13283_8_gram28.checkToFrom row13283Orientation.signs (fun _ => false) box13283_8_gram26_right = true :=
  Tree.checkToFrom_close_eq box13283_8_gram28_run (by decide +kernel)

def box13283_8_gram26 : Tree 12 := .split 4 0xba968496a9648654 4 5 (80006588117722) box13283_8_gram27 box13283_8_gram28
private theorem box13283_8_gram26_checked : box13283_8_gram26.checkToFrom row13283Orientation.signs (fun _ => false) box13283_8_gram25_left = true :=
  Tree.checkToFrom_split_eq box13283_8_gram26_run box13283_8_gram26_left_eq box13283_8_gram26_right_eq box13283_8_gram27_checked box13283_8_gram28_checked

private def box13283_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_8_gram25_right.bind (run row13283Orientation.signs 28 0x82108265816521658065869461948654615260525142504284324251403143212130321091b4b9a4ba54b15421545142ba9684964265a964))).map Grid.toRows)
private def box13283_8_gram29_run0 : Option (Grid 12) := box13283_8_gram29_run0Rows.map Grid.ofRows
private theorem box13283_8_gram29_run0_eq : (box13283_8_gram25_right.bind (run row13283Orientation.signs 28 0x82108265816521658065869461948654615260525142504284324251403143212130321091b4b9a4ba54b15421545142ba9684964265a964)) = box13283_8_gram29_run0 := by decide +kernel

private theorem box13283_8_gram29_run : box13283_8_gram25_right.bind (run row13283Orientation.signs 28 0x82108265816521658065869461948654615260525142504284324251403143212130321091b4b9a4ba54b15421545142ba9684964265a964) = box13283_8_gram29_run0 :=
  box13283_8_gram29_run0_eq

def box13283_8_gram29 : Tree 12 := .close 28 0x82108265816521658065869461948654615260525142504284324251403143212130321091b4b9a4ba54b15421545142ba9684964265a964
private theorem box13283_8_gram29_checked : box13283_8_gram29.checkToFrom row13283Orientation.signs (fun _ => false) box13283_8_gram25_right = true :=
  Tree.checkToFrom_close_eq box13283_8_gram29_run (by decide +kernel)

def box13283_8_gram25 : Tree 12 := .split 0 0x0 4 6 (-91561698861648) box13283_8_gram26 box13283_8_gram29
private theorem box13283_8_gram25_checked : box13283_8_gram25.checkToFrom row13283Orientation.signs (fun _ => false) box13283_8_gram24_left = true :=
  Tree.checkToFrom_split_eq box13283_8_gram25_run box13283_8_gram25_left_eq box13283_8_gram25_right_eq box13283_8_gram26_checked box13283_8_gram29_checked

private def box13283_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_8_gram24_right.bind (run row13283Orientation.signs 8 0x51424031a89643a54285426551a48654))).map Grid.toRows)
private def box13283_8_gram30_run0 : Option (Grid 12) := box13283_8_gram30_run0Rows.map Grid.ofRows
private theorem box13283_8_gram30_run0_eq : (box13283_8_gram24_right.bind (run row13283Orientation.signs 8 0x51424031a89643a54285426551a48654)) = box13283_8_gram30_run0 := by decide +kernel

private theorem box13283_8_gram30_run : box13283_8_gram24_right.bind (run row13283Orientation.signs 8 0x51424031a89643a54285426551a48654) = box13283_8_gram30_run0 :=
  box13283_8_gram30_run0_eq

private def box13283_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_8_gram30_run0 0 0 4 6 (-91561698861648) false).map Grid.toRows)
private def box13283_8_gram30_left : Option (Grid 12) := box13283_8_gram30_leftRows.map Grid.ofRows
private theorem box13283_8_gram30_left_eq : splitChild? row13283Orientation.signs box13283_8_gram30_run0 0 0 4 6 (-91561698861648) false = box13283_8_gram30_left := by decide +kernel

private def box13283_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_8_gram30_run0 0 0 4 6 (-91561698861648) true).map Grid.toRows)
private def box13283_8_gram30_right : Option (Grid 12) := box13283_8_gram30_rightRows.map Grid.ofRows
private theorem box13283_8_gram30_right_eq : splitChild? row13283Orientation.signs box13283_8_gram30_run0 0 0 4 6 (-91561698861648) true = box13283_8_gram30_right := by decide +kernel

private def box13283_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_8_gram30_left.bind (run row13283Orientation.signs 6 0x804242808420849642658654))).map Grid.toRows)
private def box13283_8_gram31_run0 : Option (Grid 12) := box13283_8_gram31_run0Rows.map Grid.ofRows
private theorem box13283_8_gram31_run0_eq : (box13283_8_gram30_left.bind (run row13283Orientation.signs 6 0x804242808420849642658654)) = box13283_8_gram31_run0 := by decide +kernel

private theorem box13283_8_gram31_run : box13283_8_gram30_left.bind (run row13283Orientation.signs 6 0x804242808420849642658654) = box13283_8_gram31_run0 :=
  box13283_8_gram31_run0_eq

def box13283_8_gram31 : Tree 12 := .close 6 0x804242808420849642658654
private theorem box13283_8_gram31_checked : box13283_8_gram31.checkToFrom row13283Orientation.signs (fun _ => false) box13283_8_gram30_left = true :=
  Tree.checkToFrom_close_eq box13283_8_gram31_run (by decide +kernel)

private def box13283_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_8_gram30_right.bind (run row13283Orientation.signs 2 0xba96a964))).map Grid.toRows)
private def box13283_8_gram32_run0 : Option (Grid 12) := box13283_8_gram32_run0Rows.map Grid.ofRows
private theorem box13283_8_gram32_run0_eq : (box13283_8_gram30_right.bind (run row13283Orientation.signs 2 0xba96a964)) = box13283_8_gram32_run0 := by decide +kernel

private theorem box13283_8_gram32_run : box13283_8_gram30_right.bind (run row13283Orientation.signs 2 0xba96a964) = box13283_8_gram32_run0 :=
  box13283_8_gram32_run0_eq

private def box13283_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_8_gram32_run0 0 0 4 5 (103116809605574) false).map Grid.toRows)
private def box13283_8_gram32_left : Option (Grid 12) := box13283_8_gram32_leftRows.map Grid.ofRows
private theorem box13283_8_gram32_left_eq : splitChild? row13283Orientation.signs box13283_8_gram32_run0 0 0 4 5 (103116809605574) false = box13283_8_gram32_left := by decide +kernel

private def box13283_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_8_gram32_run0 0 0 4 5 (103116809605574) true).map Grid.toRows)
private def box13283_8_gram32_right : Option (Grid 12) := box13283_8_gram32_rightRows.map Grid.ofRows
private theorem box13283_8_gram32_right_eq : splitChild? row13283Orientation.signs box13283_8_gram32_run0 0 0 4 5 (103116809605574) true = box13283_8_gram32_right := by decide +kernel

private def box13283_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_8_gram32_left.bind (run row13283Orientation.signs 20 0x806586946052504284324031432142802130321021b9b1a784a5426591b4b9a4ba54b254b1545142))).map Grid.toRows)
private def box13283_8_gram33_run0 : Option (Grid 12) := box13283_8_gram33_run0Rows.map Grid.ofRows
private theorem box13283_8_gram33_run0_eq : (box13283_8_gram32_left.bind (run row13283Orientation.signs 20 0x806586946052504284324031432142802130321021b9b1a784a5426591b4b9a4ba54b254b1545142)) = box13283_8_gram33_run0 := by decide +kernel

private theorem box13283_8_gram33_run : box13283_8_gram32_left.bind (run row13283Orientation.signs 20 0x806586946052504284324031432142802130321021b9b1a784a5426591b4b9a4ba54b254b1545142) = box13283_8_gram33_run0 :=
  box13283_8_gram33_run0_eq

def box13283_8_gram33 : Tree 12 := .close 20 0x806586946052504284324031432142802130321021b9b1a784a5426591b4b9a4ba54b254b1545142
private theorem box13283_8_gram33_checked : box13283_8_gram33.checkToFrom row13283Orientation.signs (fun _ => false) box13283_8_gram32_left = true :=
  Tree.checkToFrom_close_eq box13283_8_gram33_run (by decide +kernel)

private def box13283_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_8_gram32_right.bind (run row13283Orientation.signs 19 0x408343824082804240314321428021308420321021b9849642854265b9a4ba548654b254b154))).map Grid.toRows)
private def box13283_8_gram34_run0 : Option (Grid 12) := box13283_8_gram34_run0Rows.map Grid.ofRows
private theorem box13283_8_gram34_run0_eq : (box13283_8_gram32_right.bind (run row13283Orientation.signs 19 0x408343824082804240314321428021308420321021b9849642854265b9a4ba548654b254b154)) = box13283_8_gram34_run0 := by decide +kernel

private theorem box13283_8_gram34_run : box13283_8_gram32_right.bind (run row13283Orientation.signs 19 0x408343824082804240314321428021308420321021b9849642854265b9a4ba548654b254b154) = box13283_8_gram34_run0 :=
  box13283_8_gram34_run0_eq

def box13283_8_gram34 : Tree 12 := .close 19 0x408343824082804240314321428021308420321021b9849642854265b9a4ba548654b254b154
private theorem box13283_8_gram34_checked : box13283_8_gram34.checkToFrom row13283Orientation.signs (fun _ => false) box13283_8_gram32_right = true :=
  Tree.checkToFrom_close_eq box13283_8_gram34_run (by decide +kernel)

def box13283_8_gram32 : Tree 12 := .split 2 0xba96a964 4 5 (103116809605574) box13283_8_gram33 box13283_8_gram34
private theorem box13283_8_gram32_checked : box13283_8_gram32.checkToFrom row13283Orientation.signs (fun _ => false) box13283_8_gram30_right = true :=
  Tree.checkToFrom_split_eq box13283_8_gram32_run box13283_8_gram32_left_eq box13283_8_gram32_right_eq box13283_8_gram33_checked box13283_8_gram34_checked

def box13283_8_gram30 : Tree 12 := .split 8 0x51424031a89643a54285426551a48654 4 6 (-91561698861648) box13283_8_gram31 box13283_8_gram32
private theorem box13283_8_gram30_checked : box13283_8_gram30.checkToFrom row13283Orientation.signs (fun _ => false) box13283_8_gram24_right = true :=
  Tree.checkToFrom_split_eq box13283_8_gram30_run box13283_8_gram30_left_eq box13283_8_gram30_right_eq box13283_8_gram31_checked box13283_8_gram32_checked

def box13283_8_gram24 : Tree 12 := .split 2 0xa9648654 4 5 (91561698861648) box13283_8_gram25 box13283_8_gram30
private theorem box13283_8_gram24_checked : box13283_8_gram24.checkToFrom row13283Orientation.signs (fun _ => false) box13283_8_gram23_left = true :=
  Tree.checkToFrom_split_eq box13283_8_gram24_run box13283_8_gram24_left_eq box13283_8_gram24_right_eq box13283_8_gram25_checked box13283_8_gram30_checked

private def box13283_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_8_gram23_right.bind (run row13283Orientation.signs 19 0x51626152514221303210216551b46152514242a9b1a74265ba64a96464a9ba96429661a4a964))).map Grid.toRows)
private def box13283_8_gram35_run0 : Option (Grid 12) := box13283_8_gram35_run0Rows.map Grid.ofRows
private theorem box13283_8_gram35_run0_eq : (box13283_8_gram23_right.bind (run row13283Orientation.signs 19 0x51626152514221303210216551b46152514242a9b1a74265ba64a96464a9ba96429661a4a964)) = box13283_8_gram35_run0 := by decide +kernel

private theorem box13283_8_gram35_run : box13283_8_gram23_right.bind (run row13283Orientation.signs 19 0x51626152514221303210216551b46152514242a9b1a74265ba64a96464a9ba96429661a4a964) = box13283_8_gram35_run0 :=
  box13283_8_gram35_run0_eq

def box13283_8_gram35 : Tree 12 := .close 19 0x51626152514221303210216551b46152514242a9b1a74265ba64a96464a9ba96429661a4a964
private theorem box13283_8_gram35_checked : box13283_8_gram35.checkToFrom row13283Orientation.signs (fun _ => false) box13283_8_gram23_right = true :=
  Tree.checkToFrom_close_eq box13283_8_gram35_run (by decide +kernel)

def box13283_8_gram23 : Tree 12 := .split 2 0x428551a4 4 6 (-68451477373796) box13283_8_gram24 box13283_8_gram35
private theorem box13283_8_gram23_checked : box13283_8_gram23.checkToFrom row13283Orientation.signs (fun _ => false) box13283_8_gram13_right = true :=
  Tree.checkToFrom_split_eq box13283_8_gram23_run box13283_8_gram23_left_eq box13283_8_gram23_right_eq box13283_8_gram24_checked box13283_8_gram35_checked

def box13283_8_gram13 : Tree 12 := .split 1 0x61a4 4 5 (68451477373796) box13283_8_gram14 box13283_8_gram23
private theorem box13283_8_gram13_checked : box13283_8_gram13.checkToFrom row13283Orientation.signs (fun _ => false) box13283_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box13283_8_gram13_run box13283_8_gram13_left_eq box13283_8_gram13_right_eq box13283_8_gram14_checked box13283_8_gram23_checked

def box13283_8_gram1 : Tree 12 := .split 0 0x0 4 6 (-114671920349500) box13283_8_gram2 box13283_8_gram13
private theorem box13283_8_gram1_checked : box13283_8_gram1.checkToFrom row13283Orientation.signs (fun _ => false) box13283_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box13283_8_gram1_run box13283_8_gram1_left_eq box13283_8_gram1_right_eq box13283_8_gram2_checked box13283_8_gram13_checked

private def box13283_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_8_gram0_right.bind (run row13283Orientation.signs 30 0xa152514242a1a251a2412130321051a8215481a2514242a1a241213032102154428042a884a5a29595a4403154a8a89643a5428551a4a954a8548654))).map Grid.toRows)
private def box13283_8_gram36_run0 : Option (Grid 12) := box13283_8_gram36_run0Rows.map Grid.ofRows
private theorem box13283_8_gram36_run0_eq : (box13283_8_gram0_right.bind (run row13283Orientation.signs 30 0xa152514242a1a251a2412130321051a8215481a2514242a1a241213032102154428042a884a5a29595a4403154a8a89643a5428551a4a954a8548654)) = box13283_8_gram36_run0 := by decide +kernel

private theorem box13283_8_gram36_run : box13283_8_gram0_right.bind (run row13283Orientation.signs 30 0xa152514242a1a251a2412130321051a8215481a2514242a1a241213032102154428042a884a5a29595a4403154a8a89643a5428551a4a954a8548654) = box13283_8_gram36_run0 :=
  box13283_8_gram36_run0_eq

def box13283_8_gram36 : Tree 12 := .close 30 0xa152514242a1a251a2412130321051a8215481a2514242a1a241213032102154428042a884a5a29595a4403154a8a89643a5428551a4a954a8548654
private theorem box13283_8_gram36_checked : box13283_8_gram36.checkToFrom row13283Orientation.signs (fun _ => false) box13283_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box13283_8_gram36_run (by decide +kernel)

def box13283_8_gram0 : Tree 12 := .split 22 0x50626052213061203210506260522130321050626052213032105062605240312130321043a5428595825062 4 5 (114671920349500) box13283_8_gram1 box13283_8_gram36
private theorem box13283_8_gram0_checked : box13283_8_gram0.checkToFrom row13283Orientation.signs (fun _ => false) box13283_8_start = true :=
  Tree.checkToFrom_split_eq box13283_8_gram0_run box13283_8_gram0_left_eq box13283_8_gram0_right_eq box13283_8_gram1_checked box13283_8_gram36_checked

def box13283_8 : CoherenceTree 12 := .box box13283_8_gram0

theorem box13283_8_checked : box13283_8.withAngles row13283Pattern row13283Orientation.signs row13283Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13283Pattern) (s := row13283Orientation.signs) (cuts := row13283Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box13283_8_gram0)
    box13283_8_start_eq box13283_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
