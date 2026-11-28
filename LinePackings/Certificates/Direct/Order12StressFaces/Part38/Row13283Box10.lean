module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part38.Row13283Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part38.Row13283Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13283 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13283_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13283Pattern row13283Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box13283_10_start : Option (Grid 12) := box13283_10_startRows.map Grid.ofRows
private theorem box13283_10_start_eq : (some (angleStart row13283Pattern row13283Cuts (207482242207841, 207851678114774))) = box13283_10_start := by decide +kernel

private def box13283_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_10_start.bind (run row13283Orientation.signs 15 0x50626052213032105062213032102130321021303210213064b942859582))).map Grid.toRows)
private def box13283_10_gram0_run0 : Option (Grid 12) := box13283_10_gram0_run0Rows.map Grid.ofRows
private theorem box13283_10_gram0_run0_eq : (box13283_10_start.bind (run row13283Orientation.signs 15 0x50626052213032105062213032102130321021303210213064b942859582)) = box13283_10_gram0_run0 := by decide +kernel

private theorem box13283_10_gram0_run : box13283_10_start.bind (run row13283Orientation.signs 15 0x50626052213032105062213032102130321021303210213064b942859582) = box13283_10_gram0_run0 :=
  box13283_10_gram0_run0_eq

private def box13283_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_10_gram0_run0 0 0 4 5 (116128698489512) false).map Grid.toRows)
private def box13283_10_gram0_left : Option (Grid 12) := box13283_10_gram0_leftRows.map Grid.ofRows
private theorem box13283_10_gram0_left_eq : splitChild? row13283Orientation.signs box13283_10_gram0_run0 0 0 4 5 (116128698489512) false = box13283_10_gram0_left := by decide +kernel

private def box13283_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_10_gram0_run0 0 0 4 5 (116128698489512) true).map Grid.toRows)
private def box13283_10_gram0_right : Option (Grid 12) := box13283_10_gram0_rightRows.map Grid.ofRows
private theorem box13283_10_gram0_right_eq : splitChild? row13283Orientation.signs box13283_10_gram0_run0 0 0 4 5 (116128698489512) true = box13283_10_gram0_right := by decide +kernel

private theorem box13283_10_gram1_run : box13283_10_gram0_left.bind (run row13283Orientation.signs 0 0x0) = box13283_10_gram0_left :=
  run_from_zero row13283Orientation.signs 0 box13283_10_gram0_left

private def box13283_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_10_gram0_left 0 0 4 6 (-114965182942013) false).map Grid.toRows)
private def box13283_10_gram1_left : Option (Grid 12) := box13283_10_gram1_leftRows.map Grid.ofRows
private theorem box13283_10_gram1_left_eq : splitChild? row13283Orientation.signs box13283_10_gram0_left 0 0 4 6 (-114965182942013) false = box13283_10_gram1_left := by decide +kernel

private def box13283_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_10_gram0_left 0 0 4 6 (-114965182942013) true).map Grid.toRows)
private def box13283_10_gram1_right : Option (Grid 12) := box13283_10_gram1_rightRows.map Grid.ofRows
private theorem box13283_10_gram1_right_eq : splitChild? row13283Orientation.signs box13283_10_gram0_left 0 0 4 6 (-114965182942013) true = box13283_10_gram1_right := by decide +kernel

private def box13283_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_10_gram1_left.bind (run row13283Orientation.signs 4 0x4031437174b68654))).map Grid.toRows)
private def box13283_10_gram2_run0 : Option (Grid 12) := box13283_10_gram2_run0Rows.map Grid.ofRows
private theorem box13283_10_gram2_run0_eq : (box13283_10_gram1_left.bind (run row13283Orientation.signs 4 0x4031437174b68654)) = box13283_10_gram2_run0 := by decide +kernel

private theorem box13283_10_gram2_run : box13283_10_gram1_left.bind (run row13283Orientation.signs 4 0x4031437174b68654) = box13283_10_gram2_run0 :=
  box13283_10_gram2_run0_eq

private def box13283_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_10_gram2_run0 0 0 4 5 (70267208676881) false).map Grid.toRows)
private def box13283_10_gram2_left : Option (Grid 12) := box13283_10_gram2_leftRows.map Grid.ofRows
private theorem box13283_10_gram2_left_eq : splitChild? row13283Orientation.signs box13283_10_gram2_run0 0 0 4 5 (70267208676881) false = box13283_10_gram2_left := by decide +kernel

private def box13283_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_10_gram2_run0 0 0 4 5 (70267208676881) true).map Grid.toRows)
private def box13283_10_gram2_right : Option (Grid 12) := box13283_10_gram2_rightRows.map Grid.ofRows
private theorem box13283_10_gram2_right_eq : splitChild? row13283Orientation.signs box13283_10_gram2_run0 0 0 4 5 (70267208676881) true = box13283_10_gram2_right := by decide +kernel

private theorem box13283_10_gram3_run : box13283_10_gram2_left.bind (run row13283Orientation.signs 0 0x0) = box13283_10_gram2_left :=
  run_from_zero row13283Orientation.signs 0 box13283_10_gram2_left

private def box13283_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_10_gram2_left 0 0 4 6 (-160244914980894) false).map Grid.toRows)
private def box13283_10_gram3_left : Option (Grid 12) := box13283_10_gram3_leftRows.map Grid.ofRows
private theorem box13283_10_gram3_left_eq : splitChild? row13283Orientation.signs box13283_10_gram2_left 0 0 4 6 (-160244914980894) false = box13283_10_gram3_left := by decide +kernel

private def box13283_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_10_gram2_left 0 0 4 6 (-160244914980894) true).map Grid.toRows)
private def box13283_10_gram3_right : Option (Grid 12) := box13283_10_gram3_rightRows.map Grid.ofRows
private theorem box13283_10_gram3_right_eq : splitChild? row13283Orientation.signs box13283_10_gram2_left 0 0 4 6 (-160244914980894) true = box13283_10_gram3_right := by decide +kernel

private def box13283_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_10_gram3_left.bind (run row13283Orientation.signs 25 0x321032988265869421949184849293428142428021304285826586943284849243714031428043a774b68496826542658654))).map Grid.toRows)
private def box13283_10_gram4_run0 : Option (Grid 12) := box13283_10_gram4_run0Rows.map Grid.ofRows
private theorem box13283_10_gram4_run0_eq : (box13283_10_gram3_left.bind (run row13283Orientation.signs 25 0x321032988265869421949184849293428142428021304285826586943284849243714031428043a774b68496826542658654)) = box13283_10_gram4_run0 := by decide +kernel

private theorem box13283_10_gram4_run : box13283_10_gram3_left.bind (run row13283Orientation.signs 25 0x321032988265869421949184849293428142428021304285826586943284849243714031428043a774b68496826542658654) = box13283_10_gram4_run0 :=
  box13283_10_gram4_run0_eq

def box13283_10_gram4 : Tree 12 := .close 25 0x321032988265869421949184849293428142428021304285826586943284849243714031428043a774b68496826542658654
private theorem box13283_10_gram4_checked : box13283_10_gram4.checkToFrom row13283Orientation.signs (fun _ => false) box13283_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box13283_10_gram4_run (by decide +kernel)

private theorem box13283_10_gram5_run : box13283_10_gram3_right.bind (run row13283Orientation.signs 0 0x0) = box13283_10_gram3_right :=
  run_from_zero row13283Orientation.signs 0 box13283_10_gram3_right

private def box13283_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_10_gram3_right 0 0 4 5 (47336463770565) false).map Grid.toRows)
private def box13283_10_gram5_left : Option (Grid 12) := box13283_10_gram5_leftRows.map Grid.ofRows
private theorem box13283_10_gram5_left_eq : splitChild? row13283Orientation.signs box13283_10_gram3_right 0 0 4 5 (47336463770565) false = box13283_10_gram5_left := by decide +kernel

private def box13283_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_10_gram3_right 0 0 4 5 (47336463770565) true).map Grid.toRows)
private def box13283_10_gram5_right : Option (Grid 12) := box13283_10_gram5_rightRows.map Grid.ofRows
private theorem box13283_10_gram5_right_eq : splitChild? row13283Orientation.signs box13283_10_gram3_right 0 0 4 5 (47336463770565) true = box13283_10_gram5_right := by decide +kernel

private theorem box13283_10_gram6_run : box13283_10_gram5_left.bind (run row13283Orientation.signs 0 0x0) = box13283_10_gram5_left :=
  run_from_zero row13283Orientation.signs 0 box13283_10_gram5_left

private def box13283_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_10_gram5_left 0 0 4 6 (-137605048961454) false).map Grid.toRows)
private def box13283_10_gram6_left : Option (Grid 12) := box13283_10_gram6_leftRows.map Grid.ofRows
private theorem box13283_10_gram6_left_eq : splitChild? row13283Orientation.signs box13283_10_gram5_left 0 0 4 6 (-137605048961454) false = box13283_10_gram6_left := by decide +kernel

private def box13283_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_10_gram5_left 0 0 4 6 (-137605048961454) true).map Grid.toRows)
private def box13283_10_gram6_right : Option (Grid 12) := box13283_10_gram6_rightRows.map Grid.ofRows
private theorem box13283_10_gram6_right_eq : splitChild? row13283Orientation.signs box13283_10_gram5_left 0 0 4 6 (-137605048961454) true = box13283_10_gram6_right := by decide +kernel

private def box13283_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_10_gram6_left.bind (run row13283Orientation.signs 25 0x924142802130321042a621a6a2943284849240314280431061b461948492408291bab1a742a6ba968496a2964265a9648654))).map Grid.toRows)
private def box13283_10_gram7_run0 : Option (Grid 12) := box13283_10_gram7_run0Rows.map Grid.ofRows
private theorem box13283_10_gram7_run0_eq : (box13283_10_gram6_left.bind (run row13283Orientation.signs 25 0x924142802130321042a621a6a2943284849240314280431061b461948492408291bab1a742a6ba968496a2964265a9648654)) = box13283_10_gram7_run0 := by decide +kernel

private theorem box13283_10_gram7_run : box13283_10_gram6_left.bind (run row13283Orientation.signs 25 0x924142802130321042a621a6a2943284849240314280431061b461948492408291bab1a742a6ba968496a2964265a9648654) = box13283_10_gram7_run0 :=
  box13283_10_gram7_run0_eq

def box13283_10_gram7 : Tree 12 := .close 25 0x924142802130321042a621a6a2943284849240314280431061b461948492408291bab1a742a6ba968496a2964265a9648654
private theorem box13283_10_gram7_checked : box13283_10_gram7.checkToFrom row13283Orientation.signs (fun _ => false) box13283_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box13283_10_gram7_run (by decide +kernel)

private theorem box13283_10_gram8_run : box13283_10_gram6_right.bind (run row13283Orientation.signs 0 0x0) = box13283_10_gram6_right :=
  run_from_zero row13283Orientation.signs 0 box13283_10_gram6_right

private def box13283_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_10_gram6_right 0 0 4 5 (35871091317407) false).map Grid.toRows)
private def box13283_10_gram8_left : Option (Grid 12) := box13283_10_gram8_leftRows.map Grid.ofRows
private theorem box13283_10_gram8_left_eq : splitChild? row13283Orientation.signs box13283_10_gram6_right 0 0 4 5 (35871091317407) false = box13283_10_gram8_left := by decide +kernel

private def box13283_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_10_gram6_right 0 0 4 5 (35871091317407) true).map Grid.toRows)
private def box13283_10_gram8_right : Option (Grid 12) := box13283_10_gram8_rightRows.map Grid.ofRows
private theorem box13283_10_gram8_right_eq : splitChild? row13283Orientation.signs box13283_10_gram6_right 0 0 4 5 (35871091317407) true = box13283_10_gram8_right := by decide +kernel

private def box13283_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_10_gram8_left.bind (run row13283Orientation.signs 6 0x869486548492842084964265))).map Grid.toRows)
private def box13283_10_gram9_run0 : Option (Grid 12) := box13283_10_gram9_run0Rows.map Grid.ofRows
private theorem box13283_10_gram9_run0_eq : (box13283_10_gram8_left.bind (run row13283Orientation.signs 6 0x869486548492842084964265)) = box13283_10_gram9_run0 := by decide +kernel

private theorem box13283_10_gram9_run : box13283_10_gram8_left.bind (run row13283Orientation.signs 6 0x869486548492842084964265) = box13283_10_gram9_run0 :=
  box13283_10_gram9_run0_eq

def box13283_10_gram9 : Tree 12 := .close 6 0x869486548492842084964265
private theorem box13283_10_gram9_checked : box13283_10_gram9.checkToFrom row13283Orientation.signs (fun _ => false) box13283_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box13283_10_gram9_run (by decide +kernel)

private def box13283_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_10_gram8_right.bind (run row13283Orientation.signs 7 0x8694865484928420426584964285))).map Grid.toRows)
private def box13283_10_gram10_run0 : Option (Grid 12) := box13283_10_gram10_run0Rows.map Grid.ofRows
private theorem box13283_10_gram10_run0_eq : (box13283_10_gram8_right.bind (run row13283Orientation.signs 7 0x8694865484928420426584964285)) = box13283_10_gram10_run0 := by decide +kernel

private theorem box13283_10_gram10_run : box13283_10_gram8_right.bind (run row13283Orientation.signs 7 0x8694865484928420426584964285) = box13283_10_gram10_run0 :=
  box13283_10_gram10_run0_eq

def box13283_10_gram10 : Tree 12 := .close 7 0x8694865484928420426584964285
private theorem box13283_10_gram10_checked : box13283_10_gram10.checkToFrom row13283Orientation.signs (fun _ => false) box13283_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box13283_10_gram10_run (by decide +kernel)

def box13283_10_gram8 : Tree 12 := .split 0 0x0 4 5 (35871091317407) box13283_10_gram9 box13283_10_gram10
private theorem box13283_10_gram8_checked : box13283_10_gram8.checkToFrom row13283Orientation.signs (fun _ => false) box13283_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box13283_10_gram8_run box13283_10_gram8_left_eq box13283_10_gram8_right_eq box13283_10_gram9_checked box13283_10_gram10_checked

def box13283_10_gram6 : Tree 12 := .split 0 0x0 4 6 (-137605048961454) box13283_10_gram7 box13283_10_gram8
private theorem box13283_10_gram6_checked : box13283_10_gram6.checkToFrom row13283Orientation.signs (fun _ => false) box13283_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box13283_10_gram6_run box13283_10_gram6_left_eq box13283_10_gram6_right_eq box13283_10_gram7_checked box13283_10_gram8_checked

private def box13283_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_10_gram5_right.bind (run row13283Orientation.signs 3 0x428542658654))).map Grid.toRows)
private def box13283_10_gram11_run0 : Option (Grid 12) := box13283_10_gram11_run0Rows.map Grid.ofRows
private theorem box13283_10_gram11_run0_eq : (box13283_10_gram5_right.bind (run row13283Orientation.signs 3 0x428542658654)) = box13283_10_gram11_run0 := by decide +kernel

private theorem box13283_10_gram11_run : box13283_10_gram5_right.bind (run row13283Orientation.signs 3 0x428542658654) = box13283_10_gram11_run0 :=
  box13283_10_gram11_run0_eq

private def box13283_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_10_gram11_run0 0 0 4 6 (-137605048961454) false).map Grid.toRows)
private def box13283_10_gram11_left : Option (Grid 12) := box13283_10_gram11_leftRows.map Grid.ofRows
private theorem box13283_10_gram11_left_eq : splitChild? row13283Orientation.signs box13283_10_gram11_run0 0 0 4 6 (-137605048961454) false = box13283_10_gram11_left := by decide +kernel

private def box13283_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_10_gram11_run0 0 0 4 6 (-137605048961454) true).map Grid.toRows)
private def box13283_10_gram11_right : Option (Grid 12) := box13283_10_gram11_rightRows.map Grid.ofRows
private theorem box13283_10_gram11_right_eq : splitChild? row13283Orientation.signs box13283_10_gram11_run0 0 0 4 6 (-137605048961454) true = box13283_10_gram11_right := by decide +kernel

private def box13283_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_10_gram11_left.bind (run row13283Orientation.signs 18 0x31202194328484924371428091bab1a774b642a6ba968496a295426595a4ba94a9648654))).map Grid.toRows)
private def box13283_10_gram12_run0 : Option (Grid 12) := box13283_10_gram12_run0Rows.map Grid.ofRows
private theorem box13283_10_gram12_run0_eq : (box13283_10_gram11_left.bind (run row13283Orientation.signs 18 0x31202194328484924371428091bab1a774b642a6ba968496a295426595a4ba94a9648654)) = box13283_10_gram12_run0 := by decide +kernel

private theorem box13283_10_gram12_run : box13283_10_gram11_left.bind (run row13283Orientation.signs 18 0x31202194328484924371428091bab1a774b642a6ba968496a295426595a4ba94a9648654) = box13283_10_gram12_run0 :=
  box13283_10_gram12_run0_eq

def box13283_10_gram12 : Tree 12 := .close 18 0x31202194328484924371428091bab1a774b642a6ba968496a295426595a4ba94a9648654
private theorem box13283_10_gram12_checked : box13283_10_gram12.checkToFrom row13283Orientation.signs (fun _ => false) box13283_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box13283_10_gram12_run (by decide +kernel)

private def box13283_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_10_gram11_right.bind (run row13283Orientation.signs 19 0x61526142514242802130329892a642a6a294619491848492934240314280431040828496a964))).map Grid.toRows)
private def box13283_10_gram13_run0 : Option (Grid 12) := box13283_10_gram13_run0Rows.map Grid.ofRows
private theorem box13283_10_gram13_run0_eq : (box13283_10_gram11_right.bind (run row13283Orientation.signs 19 0x61526142514242802130329892a642a6a294619491848492934240314280431040828496a964)) = box13283_10_gram13_run0 := by decide +kernel

private theorem box13283_10_gram13_run : box13283_10_gram11_right.bind (run row13283Orientation.signs 19 0x61526142514242802130329892a642a6a294619491848492934240314280431040828496a964) = box13283_10_gram13_run0 :=
  box13283_10_gram13_run0_eq

def box13283_10_gram13 : Tree 12 := .close 19 0x61526142514242802130329892a642a6a294619491848492934240314280431040828496a964
private theorem box13283_10_gram13_checked : box13283_10_gram13.checkToFrom row13283Orientation.signs (fun _ => false) box13283_10_gram11_right = true :=
  Tree.checkToFrom_close_eq box13283_10_gram13_run (by decide +kernel)

def box13283_10_gram11 : Tree 12 := .split 3 0x428542658654 4 6 (-137605048961454) box13283_10_gram12 box13283_10_gram13
private theorem box13283_10_gram11_checked : box13283_10_gram11.checkToFrom row13283Orientation.signs (fun _ => false) box13283_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box13283_10_gram11_run box13283_10_gram11_left_eq box13283_10_gram11_right_eq box13283_10_gram12_checked box13283_10_gram13_checked

def box13283_10_gram5 : Tree 12 := .split 0 0x0 4 5 (47336463770565) box13283_10_gram6 box13283_10_gram11
private theorem box13283_10_gram5_checked : box13283_10_gram5.checkToFrom row13283Orientation.signs (fun _ => false) box13283_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box13283_10_gram5_run box13283_10_gram5_left_eq box13283_10_gram5_right_eq box13283_10_gram6_checked box13283_10_gram11_checked

def box13283_10_gram3 : Tree 12 := .split 0 0x0 4 6 (-160244914980894) box13283_10_gram4 box13283_10_gram5
private theorem box13283_10_gram3_checked : box13283_10_gram3.checkToFrom row13283Orientation.signs (fun _ => false) box13283_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box13283_10_gram3_run box13283_10_gram3_left_eq box13283_10_gram3_right_eq box13283_10_gram4_checked box13283_10_gram5_checked

private def box13283_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_10_gram2_right.bind (run row13283Orientation.signs 14 0x32102194328491848492428043104082849664a54285826542658654))).map Grid.toRows)
private def box13283_10_gram14_run0 : Option (Grid 12) := box13283_10_gram14_run0Rows.map Grid.ofRows
private theorem box13283_10_gram14_run0_eq : (box13283_10_gram2_right.bind (run row13283Orientation.signs 14 0x32102194328491848492428043104082849664a54285826542658654)) = box13283_10_gram14_run0 := by decide +kernel

private theorem box13283_10_gram14_run : box13283_10_gram2_right.bind (run row13283Orientation.signs 14 0x32102194328491848492428043104082849664a54285826542658654) = box13283_10_gram14_run0 :=
  box13283_10_gram14_run0_eq

def box13283_10_gram14 : Tree 12 := .close 14 0x32102194328491848492428043104082849664a54285826542658654
private theorem box13283_10_gram14_checked : box13283_10_gram14.checkToFrom row13283Orientation.signs (fun _ => false) box13283_10_gram2_right = true :=
  Tree.checkToFrom_close_eq box13283_10_gram14_run (by decide +kernel)

def box13283_10_gram2 : Tree 12 := .split 4 0x4031437174b68654 4 5 (70267208676881) box13283_10_gram3 box13283_10_gram14
private theorem box13283_10_gram2_checked : box13283_10_gram2.checkToFrom row13283Orientation.signs (fun _ => false) box13283_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box13283_10_gram2_run box13283_10_gram2_left_eq box13283_10_gram2_right_eq box13283_10_gram3_checked box13283_10_gram14_checked

private def box13283_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_10_gram1_right.bind (run row13283Orientation.signs 1 0x61a4))).map Grid.toRows)
private def box13283_10_gram15_run0 : Option (Grid 12) := box13283_10_gram15_run0Rows.map Grid.ofRows
private theorem box13283_10_gram15_run0_eq : (box13283_10_gram1_right.bind (run row13283Orientation.signs 1 0x61a4)) = box13283_10_gram15_run0 := by decide +kernel

private theorem box13283_10_gram15_run : box13283_10_gram1_right.bind (run row13283Orientation.signs 1 0x61a4) = box13283_10_gram15_run0 :=
  box13283_10_gram15_run0_eq

private def box13283_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_10_gram15_run0 0 0 4 5 (70267208676881) false).map Grid.toRows)
private def box13283_10_gram15_left : Option (Grid 12) := box13283_10_gram15_leftRows.map Grid.ofRows
private theorem box13283_10_gram15_left_eq : splitChild? row13283Orientation.signs box13283_10_gram15_run0 0 0 4 5 (70267208676881) false = box13283_10_gram15_left := by decide +kernel

private def box13283_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_10_gram15_run0 0 0 4 5 (70267208676881) true).map Grid.toRows)
private def box13283_10_gram15_right : Option (Grid 12) := box13283_10_gram15_rightRows.map Grid.ofRows
private theorem box13283_10_gram15_right_eq : splitChild? row13283Orientation.signs box13283_10_gram15_run0 0 0 4 5 (70267208676881) true = box13283_10_gram15_right := by decide +kernel

private theorem box13283_10_gram16_run : box13283_10_gram15_left.bind (run row13283Orientation.signs 0 0x0) = box13283_10_gram15_left :=
  run_from_zero row13283Orientation.signs 0 box13283_10_gram15_left

private def box13283_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_10_gram15_left 0 0 4 6 (-69685450903132) false).map Grid.toRows)
private def box13283_10_gram16_left : Option (Grid 12) := box13283_10_gram16_leftRows.map Grid.ofRows
private theorem box13283_10_gram16_left_eq : splitChild? row13283Orientation.signs box13283_10_gram15_left 0 0 4 6 (-69685450903132) false = box13283_10_gram16_left := by decide +kernel

private def box13283_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_10_gram15_left 0 0 4 6 (-69685450903132) true).map Grid.toRows)
private def box13283_10_gram16_right : Option (Grid 12) := box13283_10_gram16_rightRows.map Grid.ofRows
private theorem box13283_10_gram16_right_eq : splitChild? row13283Orientation.signs box13283_10_gram15_left 0 0 4 6 (-69685450903132) true = box13283_10_gram16_right := by decide +kernel

private def box13283_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_10_gram16_left.bind (run row13283Orientation.signs 1 0xa964))).map Grid.toRows)
private def box13283_10_gram17_run0 : Option (Grid 12) := box13283_10_gram17_run0Rows.map Grid.ofRows
private theorem box13283_10_gram17_run0_eq : (box13283_10_gram16_left.bind (run row13283Orientation.signs 1 0xa964)) = box13283_10_gram17_run0 := by decide +kernel

private theorem box13283_10_gram17_run : box13283_10_gram16_left.bind (run row13283Orientation.signs 1 0xa964) = box13283_10_gram17_run0 :=
  box13283_10_gram17_run0_eq

private def box13283_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_10_gram17_run0 0 0 4 5 (47336463770565) false).map Grid.toRows)
private def box13283_10_gram17_left : Option (Grid 12) := box13283_10_gram17_leftRows.map Grid.ofRows
private theorem box13283_10_gram17_left_eq : splitChild? row13283Orientation.signs box13283_10_gram17_run0 0 0 4 5 (47336463770565) false = box13283_10_gram17_left := by decide +kernel

private def box13283_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_10_gram17_run0 0 0 4 5 (47336463770565) true).map Grid.toRows)
private def box13283_10_gram17_right : Option (Grid 12) := box13283_10_gram17_rightRows.map Grid.ofRows
private theorem box13283_10_gram17_right_eq : splitChild? row13283Orientation.signs box13283_10_gram17_run0 0 0 4 5 (47336463770565) true = box13283_10_gram17_right := by decide +kernel

private def box13283_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_10_gram17_left.bind (run row13283Orientation.signs 5 0x403140525142426595a4))).map Grid.toRows)
private def box13283_10_gram18_run0 : Option (Grid 12) := box13283_10_gram18_run0Rows.map Grid.ofRows
private theorem box13283_10_gram18_run0_eq : (box13283_10_gram17_left.bind (run row13283Orientation.signs 5 0x403140525142426595a4)) = box13283_10_gram18_run0 := by decide +kernel

private theorem box13283_10_gram18_run : box13283_10_gram17_left.bind (run row13283Orientation.signs 5 0x403140525142426595a4) = box13283_10_gram18_run0 :=
  box13283_10_gram18_run0_eq

private def box13283_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_10_gram18_run0 0 0 4 6 (-92325316922573) false).map Grid.toRows)
private def box13283_10_gram18_left : Option (Grid 12) := box13283_10_gram18_leftRows.map Grid.ofRows
private theorem box13283_10_gram18_left_eq : splitChild? row13283Orientation.signs box13283_10_gram18_run0 0 0 4 6 (-92325316922573) false = box13283_10_gram18_left := by decide +kernel

private def box13283_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_10_gram18_run0 0 0 4 6 (-92325316922573) true).map Grid.toRows)
private def box13283_10_gram18_right : Option (Grid 12) := box13283_10_gram18_rightRows.map Grid.ofRows
private theorem box13283_10_gram18_right_eq : splitChild? row13283Orientation.signs box13283_10_gram18_run0 0 0 4 6 (-92325316922573) true = box13283_10_gram18_right := by decide +kernel

private def box13283_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_10_gram18_left.bind (run row13283Orientation.signs 32 0x5120509821a59065806595a48694516486546054605251425042a261904140314321845021303210a59684962165806595a48694a194619451648654a2546154605490626052514250424031432184502130321091a6a596849695a48694a194619486546154514250424031432184502130321091a661542154514250424031432121303210a596849695a45164215461945164865491a6a59695a46194842091a6a59695a46194615451424031431091a64265a964a5646154))).map Grid.toRows)
private def box13283_10_gram19_run0 : Option (Grid 12) := box13283_10_gram19_run0Rows.map Grid.ofRows
private theorem box13283_10_gram19_run0_eq : (box13283_10_gram18_left.bind (run row13283Orientation.signs 32 0x5120509821a59065806595a48694516486546054605251425042a261904140314321845021303210a59684962165806595a48694a194619451648654a2546154605490626052514250424031432184502130321091a6a596849695a48694a194619486546154514250424031432184502130321091a661542154514250424031432121303210a596849695a45164215461945164865491a6a59695a46194842091a6a59695a46194615451424031431091a64265a964a5646154)) = box13283_10_gram19_run0 := by decide +kernel

private def box13283_10_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_10_gram19_run0.bind (run row13283Orientation.signs 32 0x5120509821a59065806595a48694516486546054605251425042a261904140314321845021303210a59684962165806595a48694a194619451648654a2546154605490626052514250424031432184502130321091a6a596849695a48694a194619486546154514250424031432184502130321091a661542154))).map Grid.toRows)
private def box13283_10_gram19_run32 : Option (Grid 12) := box13283_10_gram19_run32Rows.map Grid.ofRows
private theorem box13283_10_gram19_run32_eq : (box13283_10_gram19_run0.bind (run row13283Orientation.signs 32 0x5120509821a59065806595a48694516486546054605251425042a261904140314321845021303210a59684962165806595a48694a194619451648654a2546154605490626052514250424031432184502130321091a6a596849695a48694a194619486546154514250424031432184502130321091a661542154)) = box13283_10_gram19_run32 := by decide +kernel

private def box13283_10_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_10_gram19_run32.bind (run row13283Orientation.signs 29 0x5120509821a59065806595a48694516486546054605251425042a261904140314321845021303210a59684962165806595a48694a19461945164))).map Grid.toRows)
private def box13283_10_gram19_run64 : Option (Grid 12) := box13283_10_gram19_run64Rows.map Grid.ofRows
private theorem box13283_10_gram19_run64_eq : (box13283_10_gram19_run32.bind (run row13283Orientation.signs 29 0x5120509821a59065806595a48694516486546054605251425042a261904140314321845021303210a59684962165806595a48694a19461945164)) = box13283_10_gram19_run64 := by decide +kernel

private theorem box13283_10_gram19_run : box13283_10_gram18_left.bind (run row13283Orientation.signs 93 0x5120509821a59065806595a48694516486546054605251425042a261904140314321845021303210a59684962165806595a48694a194619451648654a2546154605490626052514250424031432184502130321091a6a596849695a48694a194619486546154514250424031432184502130321091a661542154514250424031432121303210a596849695a45164215461945164865491a6a59695a46194842091a6a59695a46194615451424031431091a64265a964a5646154) = box13283_10_gram19_run64 :=
  run_from_eq row13283Orientation.signs 32 61 0x5120509821a59065806595a48694516486546054605251425042a261904140314321845021303210a59684962165806595a48694a194619451648654a2546154605490626052514250424031432184502130321091a6a596849695a48694a194619486546154514250424031432184502130321091a661542154514250424031432121303210a596849695a45164215461945164865491a6a59695a46194842091a6a59695a46194615451424031431091a64265a964a5646154 box13283_10_gram19_run0_eq (run_from_eq row13283Orientation.signs 32 29 0x5120509821a59065806595a48694516486546054605251425042a261904140314321845021303210a59684962165806595a48694a194619451648654a2546154605490626052514250424031432184502130321091a6a596849695a48694a194619486546154514250424031432184502130321091a661542154 box13283_10_gram19_run32_eq (box13283_10_gram19_run64_eq))

def box13283_10_gram19 : Tree 12 := .close 93 0x5120509821a59065806595a48694516486546054605251425042a261904140314321845021303210a59684962165806595a48694a194619451648654a2546154605490626052514250424031432184502130321091a6a596849695a48694a194619486546154514250424031432184502130321091a661542154514250424031432121303210a596849695a45164215461945164865491a6a59695a46194842091a6a59695a46194615451424031431091a64265a964a5646154
private theorem box13283_10_gram19_checked : box13283_10_gram19.checkToFrom row13283Orientation.signs (fun _ => false) box13283_10_gram18_left = true :=
  Tree.checkToFrom_close_eq box13283_10_gram19_run (by decide +kernel)

private def box13283_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_10_gram18_right.bind (run row13283Orientation.signs 22 0x9085906550626052904140314310915460549062506260524052514240314320426595646054504240314310))).map Grid.toRows)
private def box13283_10_gram20_run0 : Option (Grid 12) := box13283_10_gram20_run0Rows.map Grid.ofRows
private theorem box13283_10_gram20_run0_eq : (box13283_10_gram18_right.bind (run row13283Orientation.signs 22 0x9085906550626052904140314310915460549062506260524052514240314320426595646054504240314310)) = box13283_10_gram20_run0 := by decide +kernel

private theorem box13283_10_gram20_run : box13283_10_gram18_right.bind (run row13283Orientation.signs 22 0x9085906550626052904140314310915460549062506260524052514240314320426595646054504240314310) = box13283_10_gram20_run0 :=
  box13283_10_gram20_run0_eq

def box13283_10_gram20 : Tree 12 := .close 22 0x9085906550626052904140314310915460549062506260524052514240314320426595646054504240314310
private theorem box13283_10_gram20_checked : box13283_10_gram20.checkToFrom row13283Orientation.signs (fun _ => false) box13283_10_gram18_right = true :=
  Tree.checkToFrom_close_eq box13283_10_gram20_run (by decide +kernel)

def box13283_10_gram18 : Tree 12 := .split 5 0x403140525142426595a4 4 6 (-92325316922573) box13283_10_gram19 box13283_10_gram20
private theorem box13283_10_gram18_checked : box13283_10_gram18.checkToFrom row13283Orientation.signs (fun _ => false) box13283_10_gram17_left = true :=
  Tree.checkToFrom_split_eq box13283_10_gram18_run box13283_10_gram18_left_eq box13283_10_gram18_right_eq box13283_10_gram19_checked box13283_10_gram20_checked

private def box13283_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_10_gram17_right.bind (run row13283Orientation.signs 4 0x403143a5428551a4))).map Grid.toRows)
private def box13283_10_gram21_run0 : Option (Grid 12) := box13283_10_gram21_run0Rows.map Grid.ofRows
private theorem box13283_10_gram21_run0_eq : (box13283_10_gram17_right.bind (run row13283Orientation.signs 4 0x403143a5428551a4)) = box13283_10_gram21_run0 := by decide +kernel

private theorem box13283_10_gram21_run : box13283_10_gram17_right.bind (run row13283Orientation.signs 4 0x403143a5428551a4) = box13283_10_gram21_run0 :=
  box13283_10_gram21_run0_eq

private def box13283_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_10_gram21_run0 0 0 4 6 (-92325316922573) false).map Grid.toRows)
private def box13283_10_gram21_left : Option (Grid 12) := box13283_10_gram21_leftRows.map Grid.ofRows
private theorem box13283_10_gram21_left_eq : splitChild? row13283Orientation.signs box13283_10_gram21_run0 0 0 4 6 (-92325316922573) false = box13283_10_gram21_left := by decide +kernel

private def box13283_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_10_gram21_run0 0 0 4 6 (-92325316922573) true).map Grid.toRows)
private def box13283_10_gram21_right : Option (Grid 12) := box13283_10_gram21_rightRows.map Grid.ofRows
private theorem box13283_10_gram21_right_eq : splitChild? row13283Orientation.signs box13283_10_gram21_run0 0 0 4 6 (-92325316922573) true = box13283_10_gram21_right := by decide +kernel

private def box13283_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_10_gram21_left.bind (run row13283Orientation.signs 9 0x619491a6619491a661545142426595a4a964))).map Grid.toRows)
private def box13283_10_gram22_run0 : Option (Grid 12) := box13283_10_gram22_run0Rows.map Grid.ofRows
private theorem box13283_10_gram22_run0_eq : (box13283_10_gram21_left.bind (run row13283Orientation.signs 9 0x619491a6619491a661545142426595a4a964)) = box13283_10_gram22_run0 := by decide +kernel

private theorem box13283_10_gram22_run : box13283_10_gram21_left.bind (run row13283Orientation.signs 9 0x619491a6619491a661545142426595a4a964) = box13283_10_gram22_run0 :=
  box13283_10_gram22_run0_eq

private def box13283_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_10_gram22_run0 0 0 4 5 (58801836223723) false).map Grid.toRows)
private def box13283_10_gram22_left : Option (Grid 12) := box13283_10_gram22_leftRows.map Grid.ofRows
private theorem box13283_10_gram22_left_eq : splitChild? row13283Orientation.signs box13283_10_gram22_run0 0 0 4 5 (58801836223723) false = box13283_10_gram22_left := by decide +kernel

private def box13283_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_10_gram22_run0 0 0 4 5 (58801836223723) true).map Grid.toRows)
private def box13283_10_gram22_right : Option (Grid 12) := box13283_10_gram22_rightRows.map Grid.ofRows
private theorem box13283_10_gram22_right_eq : splitChild? row13283Orientation.signs box13283_10_gram22_run0 0 0 4 5 (58801836223723) true = box13283_10_gram22_right := by decide +kernel

private def box13283_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_10_gram22_left.bind (run row13283Orientation.signs 19 0x1096908560859065806595a4865490626052504240314321213084203210a596426595642154))).map Grid.toRows)
private def box13283_10_gram23_run0 : Option (Grid 12) := box13283_10_gram23_run0Rows.map Grid.ofRows
private theorem box13283_10_gram23_run0_eq : (box13283_10_gram22_left.bind (run row13283Orientation.signs 19 0x1096908560859065806595a4865490626052504240314321213084203210a596426595642154)) = box13283_10_gram23_run0 := by decide +kernel

private theorem box13283_10_gram23_run : box13283_10_gram22_left.bind (run row13283Orientation.signs 19 0x1096908560859065806595a4865490626052504240314321213084203210a596426595642154) = box13283_10_gram23_run0 :=
  box13283_10_gram23_run0_eq

def box13283_10_gram23 : Tree 12 := .close 19 0x1096908560859065806595a4865490626052504240314321213084203210a596426595642154
private theorem box13283_10_gram23_checked : box13283_10_gram23.checkToFrom row13283Orientation.signs (fun _ => false) box13283_10_gram22_left = true :=
  Tree.checkToFrom_close_eq box13283_10_gram23_run (by decide +kernel)

private def box13283_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_10_gram22_right.bind (run row13283Orientation.signs 15 0x806586948654605250424031432142808420321084964265216551a48654))).map Grid.toRows)
private def box13283_10_gram24_run0 : Option (Grid 12) := box13283_10_gram24_run0Rows.map Grid.ofRows
private theorem box13283_10_gram24_run0_eq : (box13283_10_gram22_right.bind (run row13283Orientation.signs 15 0x806586948654605250424031432142808420321084964265216551a48654)) = box13283_10_gram24_run0 := by decide +kernel

private theorem box13283_10_gram24_run : box13283_10_gram22_right.bind (run row13283Orientation.signs 15 0x806586948654605250424031432142808420321084964265216551a48654) = box13283_10_gram24_run0 :=
  box13283_10_gram24_run0_eq

def box13283_10_gram24 : Tree 12 := .close 15 0x806586948654605250424031432142808420321084964265216551a48654
private theorem box13283_10_gram24_checked : box13283_10_gram24.checkToFrom row13283Orientation.signs (fun _ => false) box13283_10_gram22_right = true :=
  Tree.checkToFrom_close_eq box13283_10_gram24_run (by decide +kernel)

def box13283_10_gram22 : Tree 12 := .split 9 0x619491a6619491a661545142426595a4a964 4 5 (58801836223723) box13283_10_gram23 box13283_10_gram24
private theorem box13283_10_gram22_checked : box13283_10_gram22.checkToFrom row13283Orientation.signs (fun _ => false) box13283_10_gram21_left = true :=
  Tree.checkToFrom_split_eq box13283_10_gram22_run box13283_10_gram22_left_eq box13283_10_gram22_right_eq box13283_10_gram23_checked box13283_10_gram24_checked

private def box13283_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_10_gram21_right.bind (run row13283Orientation.signs 21 0x54205098906560549062605250429041403143212130321091b49564b154215440525142426595a4a964))).map Grid.toRows)
private def box13283_10_gram25_run0 : Option (Grid 12) := box13283_10_gram25_run0Rows.map Grid.ofRows
private theorem box13283_10_gram25_run0_eq : (box13283_10_gram21_right.bind (run row13283Orientation.signs 21 0x54205098906560549062605250429041403143212130321091b49564b154215440525142426595a4a964)) = box13283_10_gram25_run0 := by decide +kernel

private theorem box13283_10_gram25_run : box13283_10_gram21_right.bind (run row13283Orientation.signs 21 0x54205098906560549062605250429041403143212130321091b49564b154215440525142426595a4a964) = box13283_10_gram25_run0 :=
  box13283_10_gram25_run0_eq

def box13283_10_gram25 : Tree 12 := .close 21 0x54205098906560549062605250429041403143212130321091b49564b154215440525142426595a4a964
private theorem box13283_10_gram25_checked : box13283_10_gram25.checkToFrom row13283Orientation.signs (fun _ => false) box13283_10_gram21_right = true :=
  Tree.checkToFrom_close_eq box13283_10_gram25_run (by decide +kernel)

def box13283_10_gram21 : Tree 12 := .split 4 0x403143a5428551a4 4 6 (-92325316922573) box13283_10_gram22 box13283_10_gram25
private theorem box13283_10_gram21_checked : box13283_10_gram21.checkToFrom row13283Orientation.signs (fun _ => false) box13283_10_gram17_right = true :=
  Tree.checkToFrom_split_eq box13283_10_gram21_run box13283_10_gram21_left_eq box13283_10_gram21_right_eq box13283_10_gram22_checked box13283_10_gram25_checked

def box13283_10_gram17 : Tree 12 := .split 1 0xa964 4 5 (47336463770565) box13283_10_gram18 box13283_10_gram21
private theorem box13283_10_gram17_checked : box13283_10_gram17.checkToFrom row13283Orientation.signs (fun _ => false) box13283_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box13283_10_gram17_run box13283_10_gram17_left_eq box13283_10_gram17_right_eq box13283_10_gram18_checked box13283_10_gram21_checked

private def box13283_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_10_gram16_right.bind (run row13283Orientation.signs 7 0xa96464a9a96464a9a96464a9a964))).map Grid.toRows)
private def box13283_10_gram26_run0 : Option (Grid 12) := box13283_10_gram26_run0Rows.map Grid.ofRows
private theorem box13283_10_gram26_run0_eq : (box13283_10_gram16_right.bind (run row13283Orientation.signs 7 0xa96464a9a96464a9a96464a9a964)) = box13283_10_gram26_run0 := by decide +kernel

private theorem box13283_10_gram26_run : box13283_10_gram16_right.bind (run row13283Orientation.signs 7 0xa96464a9a96464a9a96464a9a964) = box13283_10_gram26_run0 :=
  box13283_10_gram26_run0_eq

def box13283_10_gram26 : Tree 12 := .close 7 0xa96464a9a96464a9a96464a9a964
private theorem box13283_10_gram26_checked : box13283_10_gram26.checkToFrom row13283Orientation.signs (fun _ => false) box13283_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box13283_10_gram26_run (by decide +kernel)

def box13283_10_gram16 : Tree 12 := .split 0 0x0 4 6 (-69685450903132) box13283_10_gram17 box13283_10_gram26
private theorem box13283_10_gram16_checked : box13283_10_gram16.checkToFrom row13283Orientation.signs (fun _ => false) box13283_10_gram15_left = true :=
  Tree.checkToFrom_split_eq box13283_10_gram16_run box13283_10_gram16_left_eq box13283_10_gram16_right_eq box13283_10_gram17_checked box13283_10_gram26_checked

private def box13283_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_10_gram15_right.bind (run row13283Orientation.signs 4 0x403143a5428551a4))).map Grid.toRows)
private def box13283_10_gram27_run0 : Option (Grid 12) := box13283_10_gram27_run0Rows.map Grid.ofRows
private theorem box13283_10_gram27_run0_eq : (box13283_10_gram15_right.bind (run row13283Orientation.signs 4 0x403143a5428551a4)) = box13283_10_gram27_run0 := by decide +kernel

private theorem box13283_10_gram27_run : box13283_10_gram15_right.bind (run row13283Orientation.signs 4 0x403143a5428551a4) = box13283_10_gram27_run0 :=
  box13283_10_gram27_run0_eq

private def box13283_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_10_gram27_run0 0 0 4 6 (-69685450903132) false).map Grid.toRows)
private def box13283_10_gram27_left : Option (Grid 12) := box13283_10_gram27_leftRows.map Grid.ofRows
private theorem box13283_10_gram27_left_eq : splitChild? row13283Orientation.signs box13283_10_gram27_run0 0 0 4 6 (-69685450903132) false = box13283_10_gram27_left := by decide +kernel

private def box13283_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_10_gram27_run0 0 0 4 6 (-69685450903132) true).map Grid.toRows)
private def box13283_10_gram27_right : Option (Grid 12) := box13283_10_gram27_rightRows.map Grid.ofRows
private theorem box13283_10_gram27_right_eq : splitChild? row13283Orientation.signs box13283_10_gram27_run0 0 0 4 6 (-69685450903132) true = box13283_10_gram27_right := by decide +kernel

private def box13283_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_10_gram27_left.bind (run row13283Orientation.signs 1 0xa964))).map Grid.toRows)
private def box13283_10_gram28_run0 : Option (Grid 12) := box13283_10_gram28_run0Rows.map Grid.ofRows
private theorem box13283_10_gram28_run0_eq : (box13283_10_gram27_left.bind (run row13283Orientation.signs 1 0xa964)) = box13283_10_gram28_run0 := by decide +kernel

private theorem box13283_10_gram28_run : box13283_10_gram27_left.bind (run row13283Orientation.signs 1 0xa964) = box13283_10_gram28_run0 :=
  box13283_10_gram28_run0_eq

private def box13283_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_10_gram28_run0 0 0 4 5 (93197953583196) false).map Grid.toRows)
private def box13283_10_gram28_left : Option (Grid 12) := box13283_10_gram28_leftRows.map Grid.ofRows
private theorem box13283_10_gram28_left_eq : splitChild? row13283Orientation.signs box13283_10_gram28_run0 0 0 4 5 (93197953583196) false = box13283_10_gram28_left := by decide +kernel

private def box13283_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_10_gram28_run0 0 0 4 5 (93197953583196) true).map Grid.toRows)
private def box13283_10_gram28_right : Option (Grid 12) := box13283_10_gram28_rightRows.map Grid.ofRows
private theorem box13283_10_gram28_right_eq : splitChild? row13283Orientation.signs box13283_10_gram28_run0 0 0 4 5 (93197953583196) true = box13283_10_gram28_right := by decide +kernel

private theorem box13283_10_gram29_run : box13283_10_gram28_left.bind (run row13283Orientation.signs 0 0x0) = box13283_10_gram28_left :=
  run_from_zero row13283Orientation.signs 0 box13283_10_gram28_left

private def box13283_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_10_gram28_left 0 0 4 6 (-92325316922573) false).map Grid.toRows)
private def box13283_10_gram29_left : Option (Grid 12) := box13283_10_gram29_leftRows.map Grid.ofRows
private theorem box13283_10_gram29_left_eq : splitChild? row13283Orientation.signs box13283_10_gram28_left 0 0 4 6 (-92325316922573) false = box13283_10_gram29_left := by decide +kernel

private def box13283_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_10_gram28_left 0 0 4 6 (-92325316922573) true).map Grid.toRows)
private def box13283_10_gram29_right : Option (Grid 12) := box13283_10_gram29_rightRows.map Grid.ofRows
private theorem box13283_10_gram29_right_eq : splitChild? row13283Orientation.signs box13283_10_gram28_left 0 0 4 6 (-92325316922573) true = box13283_10_gram29_right := by decide +kernel

private def box13283_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_10_gram29_left.bind (run row13283Orientation.signs 4 0xba968496a9648654))).map Grid.toRows)
private def box13283_10_gram30_run0 : Option (Grid 12) := box13283_10_gram30_run0Rows.map Grid.ofRows
private theorem box13283_10_gram30_run0_eq : (box13283_10_gram29_left.bind (run row13283Orientation.signs 4 0xba968496a9648654)) = box13283_10_gram30_run0 := by decide +kernel

private theorem box13283_10_gram30_run : box13283_10_gram29_left.bind (run row13283Orientation.signs 4 0xba968496a9648654) = box13283_10_gram30_run0 :=
  box13283_10_gram30_run0_eq

private def box13283_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_10_gram30_run0 0 0 4 5 (81732581130038) false).map Grid.toRows)
private def box13283_10_gram30_left : Option (Grid 12) := box13283_10_gram30_leftRows.map Grid.ofRows
private theorem box13283_10_gram30_left_eq : splitChild? row13283Orientation.signs box13283_10_gram30_run0 0 0 4 5 (81732581130038) false = box13283_10_gram30_left := by decide +kernel

private def box13283_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_10_gram30_run0 0 0 4 5 (81732581130038) true).map Grid.toRows)
private def box13283_10_gram30_right : Option (Grid 12) := box13283_10_gram30_rightRows.map Grid.ofRows
private theorem box13283_10_gram30_right_eq : splitChild? row13283Orientation.signs box13283_10_gram30_run0 0 0 4 5 (81732581130038) true = box13283_10_gram30_right := by decide +kernel

private def box13283_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_10_gram30_left.bind (run row13283Orientation.signs 7 0x8065869460525042428084204265))).map Grid.toRows)
private def box13283_10_gram31_run0 : Option (Grid 12) := box13283_10_gram31_run0Rows.map Grid.ofRows
private theorem box13283_10_gram31_run0_eq : (box13283_10_gram30_left.bind (run row13283Orientation.signs 7 0x8065869460525042428084204265)) = box13283_10_gram31_run0 := by decide +kernel

private theorem box13283_10_gram31_run : box13283_10_gram30_left.bind (run row13283Orientation.signs 7 0x8065869460525042428084204265) = box13283_10_gram31_run0 :=
  box13283_10_gram31_run0_eq

def box13283_10_gram31 : Tree 12 := .close 7 0x8065869460525042428084204265
private theorem box13283_10_gram31_checked : box13283_10_gram31.checkToFrom row13283Orientation.signs (fun _ => false) box13283_10_gram30_left = true :=
  Tree.checkToFrom_close_eq box13283_10_gram31_run (by decide +kernel)

private def box13283_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_10_gram30_right.bind (run row13283Orientation.signs 13 0x8420421021b9b254b15440825142849642854265b9a4ba548654))).map Grid.toRows)
private def box13283_10_gram32_run0 : Option (Grid 12) := box13283_10_gram32_run0Rows.map Grid.ofRows
private theorem box13283_10_gram32_run0_eq : (box13283_10_gram30_right.bind (run row13283Orientation.signs 13 0x8420421021b9b254b15440825142849642854265b9a4ba548654)) = box13283_10_gram32_run0 := by decide +kernel

private theorem box13283_10_gram32_run : box13283_10_gram30_right.bind (run row13283Orientation.signs 13 0x8420421021b9b254b15440825142849642854265b9a4ba548654) = box13283_10_gram32_run0 :=
  box13283_10_gram32_run0_eq

def box13283_10_gram32 : Tree 12 := .close 13 0x8420421021b9b254b15440825142849642854265b9a4ba548654
private theorem box13283_10_gram32_checked : box13283_10_gram32.checkToFrom row13283Orientation.signs (fun _ => false) box13283_10_gram30_right = true :=
  Tree.checkToFrom_close_eq box13283_10_gram32_run (by decide +kernel)

def box13283_10_gram30 : Tree 12 := .split 4 0xba968496a9648654 4 5 (81732581130038) box13283_10_gram31 box13283_10_gram32
private theorem box13283_10_gram30_checked : box13283_10_gram30.checkToFrom row13283Orientation.signs (fun _ => false) box13283_10_gram29_left = true :=
  Tree.checkToFrom_split_eq box13283_10_gram30_run box13283_10_gram30_left_eq box13283_10_gram30_right_eq box13283_10_gram31_checked box13283_10_gram32_checked

private def box13283_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_10_gram29_right.bind (run row13283Orientation.signs 20 0x652121303210216561946152514242512130321091b4b9a4ba64b15421545142ba964265a964b654))).map Grid.toRows)
private def box13283_10_gram33_run0 : Option (Grid 12) := box13283_10_gram33_run0Rows.map Grid.ofRows
private theorem box13283_10_gram33_run0_eq : (box13283_10_gram29_right.bind (run row13283Orientation.signs 20 0x652121303210216561946152514242512130321091b4b9a4ba64b15421545142ba964265a964b654)) = box13283_10_gram33_run0 := by decide +kernel

private theorem box13283_10_gram33_run : box13283_10_gram29_right.bind (run row13283Orientation.signs 20 0x652121303210216561946152514242512130321091b4b9a4ba64b15421545142ba964265a964b654) = box13283_10_gram33_run0 :=
  box13283_10_gram33_run0_eq

def box13283_10_gram33 : Tree 12 := .close 20 0x652121303210216561946152514242512130321091b4b9a4ba64b15421545142ba964265a964b654
private theorem box13283_10_gram33_checked : box13283_10_gram33.checkToFrom row13283Orientation.signs (fun _ => false) box13283_10_gram29_right = true :=
  Tree.checkToFrom_close_eq box13283_10_gram33_run (by decide +kernel)

def box13283_10_gram29 : Tree 12 := .split 0 0x0 4 6 (-92325316922573) box13283_10_gram30 box13283_10_gram33
private theorem box13283_10_gram29_checked : box13283_10_gram29.checkToFrom row13283Orientation.signs (fun _ => false) box13283_10_gram28_left = true :=
  Tree.checkToFrom_split_eq box13283_10_gram29_run box13283_10_gram29_left_eq box13283_10_gram29_right_eq box13283_10_gram30_checked box13283_10_gram33_checked

private def box13283_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_10_gram28_right.bind (run row13283Orientation.signs 28 0x3120216561946452514242802130321091a62154615251424031432121303210215451422130321084a521545142a8964285426551a48654))).map Grid.toRows)
private def box13283_10_gram34_run0 : Option (Grid 12) := box13283_10_gram34_run0Rows.map Grid.ofRows
private theorem box13283_10_gram34_run0_eq : (box13283_10_gram28_right.bind (run row13283Orientation.signs 28 0x3120216561946452514242802130321091a62154615251424031432121303210215451422130321084a521545142a8964285426551a48654)) = box13283_10_gram34_run0 := by decide +kernel

private theorem box13283_10_gram34_run : box13283_10_gram28_right.bind (run row13283Orientation.signs 28 0x3120216561946452514242802130321091a62154615251424031432121303210215451422130321084a521545142a8964285426551a48654) = box13283_10_gram34_run0 :=
  box13283_10_gram34_run0_eq

def box13283_10_gram34 : Tree 12 := .close 28 0x3120216561946452514242802130321091a62154615251424031432121303210215451422130321084a521545142a8964285426551a48654
private theorem box13283_10_gram34_checked : box13283_10_gram34.checkToFrom row13283Orientation.signs (fun _ => false) box13283_10_gram28_right = true :=
  Tree.checkToFrom_close_eq box13283_10_gram34_run (by decide +kernel)

def box13283_10_gram28 : Tree 12 := .split 1 0xa964 4 5 (93197953583196) box13283_10_gram29 box13283_10_gram34
private theorem box13283_10_gram28_checked : box13283_10_gram28.checkToFrom row13283Orientation.signs (fun _ => false) box13283_10_gram27_left = true :=
  Tree.checkToFrom_split_eq box13283_10_gram28_run box13283_10_gram28_left_eq box13283_10_gram28_right_eq box13283_10_gram29_checked box13283_10_gram34_checked

private def box13283_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_10_gram27_right.bind (run row13283Orientation.signs 7 0xa96464a9a96464a9a96464a9a964))).map Grid.toRows)
private def box13283_10_gram35_run0 : Option (Grid 12) := box13283_10_gram35_run0Rows.map Grid.ofRows
private theorem box13283_10_gram35_run0_eq : (box13283_10_gram27_right.bind (run row13283Orientation.signs 7 0xa96464a9a96464a9a96464a9a964)) = box13283_10_gram35_run0 := by decide +kernel

private theorem box13283_10_gram35_run : box13283_10_gram27_right.bind (run row13283Orientation.signs 7 0xa96464a9a96464a9a96464a9a964) = box13283_10_gram35_run0 :=
  box13283_10_gram35_run0_eq

def box13283_10_gram35 : Tree 12 := .close 7 0xa96464a9a96464a9a96464a9a964
private theorem box13283_10_gram35_checked : box13283_10_gram35.checkToFrom row13283Orientation.signs (fun _ => false) box13283_10_gram27_right = true :=
  Tree.checkToFrom_close_eq box13283_10_gram35_run (by decide +kernel)

def box13283_10_gram27 : Tree 12 := .split 4 0x403143a5428551a4 4 6 (-69685450903132) box13283_10_gram28 box13283_10_gram35
private theorem box13283_10_gram27_checked : box13283_10_gram27.checkToFrom row13283Orientation.signs (fun _ => false) box13283_10_gram15_right = true :=
  Tree.checkToFrom_split_eq box13283_10_gram27_run box13283_10_gram27_left_eq box13283_10_gram27_right_eq box13283_10_gram28_checked box13283_10_gram35_checked

def box13283_10_gram15 : Tree 12 := .split 1 0x61a4 4 5 (70267208676881) box13283_10_gram16 box13283_10_gram27
private theorem box13283_10_gram15_checked : box13283_10_gram15.checkToFrom row13283Orientation.signs (fun _ => false) box13283_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box13283_10_gram15_run box13283_10_gram15_left_eq box13283_10_gram15_right_eq box13283_10_gram16_checked box13283_10_gram27_checked

def box13283_10_gram1 : Tree 12 := .split 0 0x0 4 6 (-114965182942013) box13283_10_gram2 box13283_10_gram15
private theorem box13283_10_gram1_checked : box13283_10_gram1.checkToFrom row13283Orientation.signs (fun _ => false) box13283_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box13283_10_gram1_run box13283_10_gram1_left_eq box13283_10_gram1_right_eq box13283_10_gram2_checked box13283_10_gram15_checked

private def box13283_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_10_gram0_right.bind (run row13283Orientation.signs 24 0x823121308120321081a52154514242802130321084a52154403154a842a851a8a298a89643a5428551a4a954a8548654))).map Grid.toRows)
private def box13283_10_gram36_run0 : Option (Grid 12) := box13283_10_gram36_run0Rows.map Grid.ofRows
private theorem box13283_10_gram36_run0_eq : (box13283_10_gram0_right.bind (run row13283Orientation.signs 24 0x823121308120321081a52154514242802130321084a52154403154a842a851a8a298a89643a5428551a4a954a8548654)) = box13283_10_gram36_run0 := by decide +kernel

private theorem box13283_10_gram36_run : box13283_10_gram0_right.bind (run row13283Orientation.signs 24 0x823121308120321081a52154514242802130321084a52154403154a842a851a8a298a89643a5428551a4a954a8548654) = box13283_10_gram36_run0 :=
  box13283_10_gram36_run0_eq

def box13283_10_gram36 : Tree 12 := .close 24 0x823121308120321081a52154514242802130321084a52154403154a842a851a8a298a89643a5428551a4a954a8548654
private theorem box13283_10_gram36_checked : box13283_10_gram36.checkToFrom row13283Orientation.signs (fun _ => false) box13283_10_gram0_right = true :=
  Tree.checkToFrom_close_eq box13283_10_gram36_run (by decide +kernel)

def box13283_10_gram0 : Tree 12 := .split 15 0x50626052213032105062213032102130321021303210213064b942859582 4 5 (116128698489512) box13283_10_gram1 box13283_10_gram36
private theorem box13283_10_gram0_checked : box13283_10_gram0.checkToFrom row13283Orientation.signs (fun _ => false) box13283_10_start = true :=
  Tree.checkToFrom_split_eq box13283_10_gram0_run box13283_10_gram0_left_eq box13283_10_gram0_right_eq box13283_10_gram1_checked box13283_10_gram36_checked

def box13283_10 : CoherenceTree 12 := .box box13283_10_gram0

theorem box13283_10_checked : box13283_10.withAngles row13283Pattern row13283Orientation.signs row13283Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13283Pattern) (s := row13283Orientation.signs) (cuts := row13283Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box13283_10_gram0)
    box13283_10_start_eq box13283_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
