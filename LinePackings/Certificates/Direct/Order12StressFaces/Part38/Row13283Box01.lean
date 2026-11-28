module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part38.Row13283Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part38.Row13283Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13283 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13283_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13283Pattern row13283Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box13283_1_start : Option (Grid 12) := box13283_1_startRows.map Grid.ofRows
private theorem box13283_1_start_eq : (some (angleStart row13283Pattern row13283Cuts (204157319045446, 204526754952379))) = box13283_1_start := by decide +kernel

private def box13283_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_1_start.bind (run row13283Orientation.signs 11 0x61202130321060522130321050626052869295825062))).map Grid.toRows)
private def box13283_1_gram0_run0 : Option (Grid 12) := box13283_1_gram0_run0Rows.map Grid.ofRows
private theorem box13283_1_gram0_run0_eq : (box13283_1_start.bind (run row13283Orientation.signs 11 0x61202130321060522130321050626052869295825062)) = box13283_1_gram0_run0 := by decide +kernel

private theorem box13283_1_gram0_run : box13283_1_start.bind (run row13283Orientation.signs 11 0x61202130321060522130321050626052869295825062) = box13283_1_gram0_run0 :=
  box13283_1_gram0_run0_eq

private def box13283_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_1_gram0_run0 0 0 4 5 (109603744591009) false).map Grid.toRows)
private def box13283_1_gram0_left : Option (Grid 12) := box13283_1_gram0_leftRows.map Grid.ofRows
private theorem box13283_1_gram0_left_eq : splitChild? row13283Orientation.signs box13283_1_gram0_run0 0 0 4 5 (109603744591009) false = box13283_1_gram0_left := by decide +kernel

private def box13283_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_1_gram0_run0 0 0 4 5 (109603744591009) true).map Grid.toRows)
private def box13283_1_gram0_right : Option (Grid 12) := box13283_1_gram0_rightRows.map Grid.ofRows
private theorem box13283_1_gram0_right_eq : splitChild? row13283Orientation.signs box13283_1_gram0_run0 0 0 4 5 (109603744591009) true = box13283_1_gram0_right := by decide +kernel

private theorem box13283_1_gram1_run : box13283_1_gram0_left.bind (run row13283Orientation.signs 0 0x0) = box13283_1_gram0_left :=
  run_from_zero row13283Orientation.signs 0 box13283_1_gram0_left

private def box13283_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_1_gram0_left 0 0 4 6 (-109603744591010) false).map Grid.toRows)
private def box13283_1_gram1_left : Option (Grid 12) := box13283_1_gram1_leftRows.map Grid.ofRows
private theorem box13283_1_gram1_left_eq : splitChild? row13283Orientation.signs box13283_1_gram0_left 0 0 4 6 (-109603744591010) false = box13283_1_gram1_left := by decide +kernel

private def box13283_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_1_gram0_left 0 0 4 6 (-109603744591010) true).map Grid.toRows)
private def box13283_1_gram1_right : Option (Grid 12) := box13283_1_gram1_rightRows.map Grid.ofRows
private theorem box13283_1_gram1_right_eq : splitChild? row13283Orientation.signs box13283_1_gram0_left 0 0 4 6 (-109603744591010) true = box13283_1_gram1_right := by decide +kernel

private def box13283_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_1_gram1_left.bind (run row13283Orientation.signs 4 0x4031437174b68654))).map Grid.toRows)
private def box13283_1_gram2_run0 : Option (Grid 12) := box13283_1_gram2_run0Rows.map Grid.ofRows
private theorem box13283_1_gram2_run0_eq : (box13283_1_gram1_left.bind (run row13283Orientation.signs 4 0x4031437174b68654)) = box13283_1_gram2_run0 := by decide +kernel

private theorem box13283_1_gram2_run : box13283_1_gram1_left.bind (run row13283Orientation.signs 4 0x4031437174b68654) = box13283_1_gram2_run0 :=
  box13283_1_gram2_run0_eq

private def box13283_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_1_gram2_run0 0 0 4 5 (62142239410324) false).map Grid.toRows)
private def box13283_1_gram2_left : Option (Grid 12) := box13283_1_gram2_leftRows.map Grid.ofRows
private theorem box13283_1_gram2_left_eq : splitChild? row13283Orientation.signs box13283_1_gram2_run0 0 0 4 5 (62142239410324) false = box13283_1_gram2_left := by decide +kernel

private def box13283_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_1_gram2_run0 0 0 4 5 (62142239410324) true).map Grid.toRows)
private def box13283_1_gram2_right : Option (Grid 12) := box13283_1_gram2_rightRows.map Grid.ofRows
private theorem box13283_1_gram2_right_eq : splitChild? row13283Orientation.signs box13283_1_gram2_run0 0 0 4 5 (62142239410324) true = box13283_1_gram2_right := by decide +kernel

private theorem box13283_1_gram3_run : box13283_1_gram2_left.bind (run row13283Orientation.signs 0 0x0) = box13283_1_gram2_left :=
  run_from_zero row13283Orientation.signs 0 box13283_1_gram2_left

private def box13283_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_1_gram2_left 0 0 4 6 (-157065249771695) false).map Grid.toRows)
private def box13283_1_gram3_left : Option (Grid 12) := box13283_1_gram3_leftRows.map Grid.ofRows
private theorem box13283_1_gram3_left_eq : splitChild? row13283Orientation.signs box13283_1_gram2_left 0 0 4 6 (-157065249771695) false = box13283_1_gram3_left := by decide +kernel

private def box13283_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_1_gram2_left 0 0 4 6 (-157065249771695) true).map Grid.toRows)
private def box13283_1_gram3_right : Option (Grid 12) := box13283_1_gram3_rightRows.map Grid.ofRows
private theorem box13283_1_gram3_right_eq : splitChild? row13283Orientation.signs box13283_1_gram2_left 0 0 4 6 (-157065249771695) true = box13283_1_gram3_right := by decide +kernel

private def box13283_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_1_gram3_left.bind (run row13283Orientation.signs 19 0x80929082906260529041403143108265869450848492408242a68496a296426591a4a9648654))).map Grid.toRows)
private def box13283_1_gram4_run0 : Option (Grid 12) := box13283_1_gram4_run0Rows.map Grid.ofRows
private theorem box13283_1_gram4_run0_eq : (box13283_1_gram3_left.bind (run row13283Orientation.signs 19 0x80929082906260529041403143108265869450848492408242a68496a296426591a4a9648654)) = box13283_1_gram4_run0 := by decide +kernel

private theorem box13283_1_gram4_run : box13283_1_gram3_left.bind (run row13283Orientation.signs 19 0x80929082906260529041403143108265869450848492408242a68496a296426591a4a9648654) = box13283_1_gram4_run0 :=
  box13283_1_gram4_run0_eq

def box13283_1_gram4 : Tree 12 := .close 19 0x80929082906260529041403143108265869450848492408242a68496a296426591a4a9648654
private theorem box13283_1_gram4_checked : box13283_1_gram4.checkToFrom row13283Orientation.signs (fun _ => false) box13283_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box13283_1_gram4_run (by decide +kernel)

private theorem box13283_1_gram5_run : box13283_1_gram3_right.bind (run row13283Orientation.signs 0 0x0) = box13283_1_gram3_right :=
  run_from_zero row13283Orientation.signs 0 box13283_1_gram3_right

private def box13283_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_1_gram3_right 0 0 4 6 (-133334497181353) false).map Grid.toRows)
private def box13283_1_gram5_left : Option (Grid 12) := box13283_1_gram5_leftRows.map Grid.ofRows
private theorem box13283_1_gram5_left_eq : splitChild? row13283Orientation.signs box13283_1_gram3_right 0 0 4 6 (-133334497181353) false = box13283_1_gram5_left := by decide +kernel

private def box13283_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_1_gram3_right 0 0 4 6 (-133334497181353) true).map Grid.toRows)
private def box13283_1_gram5_right : Option (Grid 12) := box13283_1_gram5_rightRows.map Grid.ofRows
private theorem box13283_1_gram5_right_eq : splitChild? row13283Orientation.signs box13283_1_gram3_right 0 0 4 6 (-133334497181353) true = box13283_1_gram5_right := by decide +kernel

private def box13283_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_1_gram5_left.bind (run row13283Orientation.signs 23 0x908480548492908240825062605290414031428043105084408240318492437174b642a68496a296426591a4a964))).map Grid.toRows)
private def box13283_1_gram6_run0 : Option (Grid 12) := box13283_1_gram6_run0Rows.map Grid.ofRows
private theorem box13283_1_gram6_run0_eq : (box13283_1_gram5_left.bind (run row13283Orientation.signs 23 0x908480548492908240825062605290414031428043105084408240318492437174b642a68496a296426591a4a964)) = box13283_1_gram6_run0 := by decide +kernel

private theorem box13283_1_gram6_run : box13283_1_gram5_left.bind (run row13283Orientation.signs 23 0x908480548492908240825062605290414031428043105084408240318492437174b642a68496a296426591a4a964) = box13283_1_gram6_run0 :=
  box13283_1_gram6_run0_eq

def box13283_1_gram6 : Tree 12 := .close 23 0x908480548492908240825062605290414031428043105084408240318492437174b642a68496a296426591a4a964
private theorem box13283_1_gram6_checked : box13283_1_gram6.checkToFrom row13283Orientation.signs (fun _ => false) box13283_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box13283_1_gram6_run (by decide +kernel)

private def box13283_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_1_gram5_right.bind (run row13283Orientation.signs 5 0x42a6a29691a46194a964))).map Grid.toRows)
private def box13283_1_gram7_run0 : Option (Grid 12) := box13283_1_gram7_run0Rows.map Grid.ofRows
private theorem box13283_1_gram7_run0_eq : (box13283_1_gram5_right.bind (run row13283Orientation.signs 5 0x42a6a29691a46194a964)) = box13283_1_gram7_run0 := by decide +kernel

private theorem box13283_1_gram7_run : box13283_1_gram5_right.bind (run row13283Orientation.signs 5 0x42a6a29691a46194a964) = box13283_1_gram7_run0 :=
  box13283_1_gram7_run0_eq

private def box13283_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_1_gram7_run0 0 0 4 5 (38411486819982) false).map Grid.toRows)
private def box13283_1_gram7_left : Option (Grid 12) := box13283_1_gram7_leftRows.map Grid.ofRows
private theorem box13283_1_gram7_left_eq : splitChild? row13283Orientation.signs box13283_1_gram7_run0 0 0 4 5 (38411486819982) false = box13283_1_gram7_left := by decide +kernel

private def box13283_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_1_gram7_run0 0 0 4 5 (38411486819982) true).map Grid.toRows)
private def box13283_1_gram7_right : Option (Grid 12) := box13283_1_gram7_rightRows.map Grid.ofRows
private theorem box13283_1_gram7_right_eq : splitChild? row13283Orientation.signs box13283_1_gram7_run0 0 0 4 5 (38411486819982) true = box13283_1_gram7_right := by decide +kernel

private def box13283_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_1_gram7_left.bind (run row13283Orientation.signs 20 0x5420421021a9408691a56085869450848654a25484926052514250428420a5968496426595a45164))).map Grid.toRows)
private def box13283_1_gram8_run0 : Option (Grid 12) := box13283_1_gram8_run0Rows.map Grid.ofRows
private theorem box13283_1_gram8_run0_eq : (box13283_1_gram7_left.bind (run row13283Orientation.signs 20 0x5420421021a9408691a56085869450848654a25484926052514250428420a5968496426595a45164)) = box13283_1_gram8_run0 := by decide +kernel

private theorem box13283_1_gram8_run : box13283_1_gram7_left.bind (run row13283Orientation.signs 20 0x5420421021a9408691a56085869450848654a25484926052514250428420a5968496426595a45164) = box13283_1_gram8_run0 :=
  box13283_1_gram8_run0_eq

def box13283_1_gram8 : Tree 12 := .close 20 0x5420421021a9408691a56085869450848654a25484926052514250428420a5968496426595a45164
private theorem box13283_1_gram8_checked : box13283_1_gram8.checkToFrom row13283Orientation.signs (fun _ => false) box13283_1_gram7_left = true :=
  Tree.checkToFrom_close_eq box13283_1_gram8_run (by decide +kernel)

private def box13283_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_1_gram7_right.bind (run row13283Orientation.signs 1 0x8654))).map Grid.toRows)
private def box13283_1_gram9_run0 : Option (Grid 12) := box13283_1_gram9_run0Rows.map Grid.ofRows
private theorem box13283_1_gram9_run0_eq : (box13283_1_gram7_right.bind (run row13283Orientation.signs 1 0x8654)) = box13283_1_gram9_run0 := by decide +kernel

private theorem box13283_1_gram9_run : box13283_1_gram7_right.bind (run row13283Orientation.signs 1 0x8654) = box13283_1_gram9_run0 :=
  box13283_1_gram9_run0_eq

private def box13283_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_1_gram9_run0 0 0 4 6 (-121469120886182) false).map Grid.toRows)
private def box13283_1_gram9_left : Option (Grid 12) := box13283_1_gram9_leftRows.map Grid.ofRows
private theorem box13283_1_gram9_left_eq : splitChild? row13283Orientation.signs box13283_1_gram9_run0 0 0 4 6 (-121469120886182) false = box13283_1_gram9_left := by decide +kernel

private def box13283_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_1_gram9_run0 0 0 4 6 (-121469120886182) true).map Grid.toRows)
private def box13283_1_gram9_right : Option (Grid 12) := box13283_1_gram9_rightRows.map Grid.ofRows
private theorem box13283_1_gram9_right_eq : splitChild? row13283Orientation.signs box13283_1_gram9_run0 0 0 4 6 (-121469120886182) true = box13283_1_gram9_right := by decide +kernel

private def box13283_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_1_gram9_left.bind (run row13283Orientation.signs 10 0x842042658492408242a68496a295426595a4a964))).map Grid.toRows)
private def box13283_1_gram10_run0 : Option (Grid 12) := box13283_1_gram10_run0Rows.map Grid.ofRows
private theorem box13283_1_gram10_run0_eq : (box13283_1_gram9_left.bind (run row13283Orientation.signs 10 0x842042658492408242a68496a295426595a4a964)) = box13283_1_gram10_run0 := by decide +kernel

private theorem box13283_1_gram10_run : box13283_1_gram9_left.bind (run row13283Orientation.signs 10 0x842042658492408242a68496a295426595a4a964) = box13283_1_gram10_run0 :=
  box13283_1_gram10_run0_eq

def box13283_1_gram10 : Tree 12 := .close 10 0x842042658492408242a68496a295426595a4a964
private theorem box13283_1_gram10_checked : box13283_1_gram10.checkToFrom row13283Orientation.signs (fun _ => false) box13283_1_gram9_left = true :=
  Tree.checkToFrom_close_eq box13283_1_gram10_run (by decide +kernel)

private def box13283_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_1_gram9_right.bind (run row13283Orientation.signs 5 0x40824052428084964265))).map Grid.toRows)
private def box13283_1_gram11_run0 : Option (Grid 12) := box13283_1_gram11_run0Rows.map Grid.ofRows
private theorem box13283_1_gram11_run0_eq : (box13283_1_gram9_right.bind (run row13283Orientation.signs 5 0x40824052428084964265)) = box13283_1_gram11_run0 := by decide +kernel

private theorem box13283_1_gram11_run : box13283_1_gram9_right.bind (run row13283Orientation.signs 5 0x40824052428084964265) = box13283_1_gram11_run0 :=
  box13283_1_gram11_run0_eq

def box13283_1_gram11 : Tree 12 := .close 5 0x40824052428084964265
private theorem box13283_1_gram11_checked : box13283_1_gram11.checkToFrom row13283Orientation.signs (fun _ => false) box13283_1_gram9_right = true :=
  Tree.checkToFrom_close_eq box13283_1_gram11_run (by decide +kernel)

def box13283_1_gram9 : Tree 12 := .split 1 0x8654 4 6 (-121469120886182) box13283_1_gram10 box13283_1_gram11
private theorem box13283_1_gram9_checked : box13283_1_gram9.checkToFrom row13283Orientation.signs (fun _ => false) box13283_1_gram7_right = true :=
  Tree.checkToFrom_split_eq box13283_1_gram9_run box13283_1_gram9_left_eq box13283_1_gram9_right_eq box13283_1_gram10_checked box13283_1_gram11_checked

def box13283_1_gram7 : Tree 12 := .split 5 0x42a6a29691a46194a964 4 5 (38411486819982) box13283_1_gram8 box13283_1_gram9
private theorem box13283_1_gram7_checked : box13283_1_gram7.checkToFrom row13283Orientation.signs (fun _ => false) box13283_1_gram5_right = true :=
  Tree.checkToFrom_split_eq box13283_1_gram7_run box13283_1_gram7_left_eq box13283_1_gram7_right_eq box13283_1_gram8_checked box13283_1_gram9_checked

def box13283_1_gram5 : Tree 12 := .split 0 0x0 4 6 (-133334497181353) box13283_1_gram6 box13283_1_gram7
private theorem box13283_1_gram5_checked : box13283_1_gram5.checkToFrom row13283Orientation.signs (fun _ => false) box13283_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box13283_1_gram5_run box13283_1_gram5_left_eq box13283_1_gram5_right_eq box13283_1_gram6_checked box13283_1_gram7_checked

def box13283_1_gram3 : Tree 12 := .split 0 0x0 4 6 (-157065249771695) box13283_1_gram4 box13283_1_gram5
private theorem box13283_1_gram3_checked : box13283_1_gram3.checkToFrom row13283Orientation.signs (fun _ => false) box13283_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box13283_1_gram3_run box13283_1_gram3_left_eq box13283_1_gram3_right_eq box13283_1_gram4_checked box13283_1_gram5_checked

private def box13283_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_1_gram2_right.bind (run row13283Orientation.signs 4 0x403143a542858654))).map Grid.toRows)
private def box13283_1_gram12_run0 : Option (Grid 12) := box13283_1_gram12_run0Rows.map Grid.ofRows
private theorem box13283_1_gram12_run0_eq : (box13283_1_gram2_right.bind (run row13283Orientation.signs 4 0x403143a542858654)) = box13283_1_gram12_run0 := by decide +kernel

private theorem box13283_1_gram12_run : box13283_1_gram2_right.bind (run row13283Orientation.signs 4 0x403143a542858654) = box13283_1_gram12_run0 :=
  box13283_1_gram12_run0_eq

private def box13283_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_1_gram12_run0 0 0 4 6 (-152463133684940) false).map Grid.toRows)
private def box13283_1_gram12_left : Option (Grid 12) := box13283_1_gram12_leftRows.map Grid.ofRows
private theorem box13283_1_gram12_left_eq : splitChild? row13283Orientation.signs box13283_1_gram12_run0 0 0 4 6 (-152463133684940) false = box13283_1_gram12_left := by decide +kernel

private def box13283_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_1_gram12_run0 0 0 4 6 (-152463133684940) true).map Grid.toRows)
private def box13283_1_gram12_right : Option (Grid 12) := box13283_1_gram12_rightRows.map Grid.ofRows
private theorem box13283_1_gram12_right_eq : splitChild? row13283Orientation.signs box13283_1_gram12_run0 0 0 4 6 (-152463133684940) true = box13283_1_gram12_right := by decide +kernel

private def box13283_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_1_gram12_left.bind (run row13283Orientation.signs 1 0x6054))).map Grid.toRows)
private def box13283_1_gram13_run0 : Option (Grid 12) := box13283_1_gram13_run0Rows.map Grid.ofRows
private theorem box13283_1_gram13_run0_eq : (box13283_1_gram12_left.bind (run row13283Orientation.signs 1 0x6054)) = box13283_1_gram13_run0 := by decide +kernel

private theorem box13283_1_gram13_run : box13283_1_gram12_left.bind (run row13283Orientation.signs 1 0x6054) = box13283_1_gram13_run0 :=
  box13283_1_gram13_run0_eq

def box13283_1_gram13 : Tree 12 := .close 1 0x6054
private theorem box13283_1_gram13_checked : box13283_1_gram13.checkToFrom row13283Orientation.signs (fun _ => false) box13283_1_gram12_left = true :=
  Tree.checkToFrom_close_eq box13283_1_gram13_run (by decide +kernel)

private def box13283_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_1_gram12_right.bind (run row13283Orientation.signs 1 0x8496))).map Grid.toRows)
private def box13283_1_gram14_run0 : Option (Grid 12) := box13283_1_gram14_run0Rows.map Grid.ofRows
private theorem box13283_1_gram14_run0_eq : (box13283_1_gram12_right.bind (run row13283Orientation.signs 1 0x8496)) = box13283_1_gram14_run0 := by decide +kernel

private theorem box13283_1_gram14_run : box13283_1_gram12_right.bind (run row13283Orientation.signs 1 0x8496) = box13283_1_gram14_run0 :=
  box13283_1_gram14_run0_eq

private def box13283_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_1_gram14_run0 0 0 4 5 (85872992000666) false).map Grid.toRows)
private def box13283_1_gram14_left : Option (Grid 12) := box13283_1_gram14_leftRows.map Grid.ofRows
private theorem box13283_1_gram14_left_eq : splitChild? row13283Orientation.signs box13283_1_gram14_run0 0 0 4 5 (85872992000666) false = box13283_1_gram14_left := by decide +kernel

private def box13283_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_1_gram14_run0 0 0 4 5 (85872992000666) true).map Grid.toRows)
private def box13283_1_gram14_right : Option (Grid 12) := box13283_1_gram14_rightRows.map Grid.ofRows
private theorem box13283_1_gram14_right_eq : splitChild? row13283Orientation.signs box13283_1_gram14_run0 0 0 4 5 (85872992000666) true = box13283_1_gram14_right := by decide +kernel

private def box13283_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_1_gram14_left.bind (run row13283Orientation.signs 16 0x2065609490845084408384925062605280425042904140314280431040824265))).map Grid.toRows)
private def box13283_1_gram15_run0 : Option (Grid 12) := box13283_1_gram15_run0Rows.map Grid.ofRows
private theorem box13283_1_gram15_run0_eq : (box13283_1_gram14_left.bind (run row13283Orientation.signs 16 0x2065609490845084408384925062605280425042904140314280431040824265)) = box13283_1_gram15_run0 := by decide +kernel

private theorem box13283_1_gram15_run : box13283_1_gram14_left.bind (run row13283Orientation.signs 16 0x2065609490845084408384925062605280425042904140314280431040824265) = box13283_1_gram15_run0 :=
  box13283_1_gram15_run0_eq

def box13283_1_gram15 : Tree 12 := .close 16 0x2065609490845084408384925062605280425042904140314280431040824265
private theorem box13283_1_gram15_checked : box13283_1_gram15.checkToFrom row13283Orientation.signs (fun _ => false) box13283_1_gram14_left = true :=
  Tree.checkToFrom_close_eq box13283_1_gram15_run (by decide +kernel)

private def box13283_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_1_gram14_right.bind (run row13283Orientation.signs 16 0x1094918490848492408284528142804290414021428042858465826542658654))).map Grid.toRows)
private def box13283_1_gram16_run0 : Option (Grid 12) := box13283_1_gram16_run0Rows.map Grid.ofRows
private theorem box13283_1_gram16_run0_eq : (box13283_1_gram14_right.bind (run row13283Orientation.signs 16 0x1094918490848492408284528142804290414021428042858465826542658654)) = box13283_1_gram16_run0 := by decide +kernel

private theorem box13283_1_gram16_run : box13283_1_gram14_right.bind (run row13283Orientation.signs 16 0x1094918490848492408284528142804290414021428042858465826542658654) = box13283_1_gram16_run0 :=
  box13283_1_gram16_run0_eq

def box13283_1_gram16 : Tree 12 := .close 16 0x1094918490848492408284528142804290414021428042858465826542658654
private theorem box13283_1_gram16_checked : box13283_1_gram16.checkToFrom row13283Orientation.signs (fun _ => false) box13283_1_gram14_right = true :=
  Tree.checkToFrom_close_eq box13283_1_gram16_run (by decide +kernel)

def box13283_1_gram14 : Tree 12 := .split 1 0x8496 4 5 (85872992000666) box13283_1_gram15 box13283_1_gram16
private theorem box13283_1_gram14_checked : box13283_1_gram14.checkToFrom row13283Orientation.signs (fun _ => false) box13283_1_gram12_right = true :=
  Tree.checkToFrom_split_eq box13283_1_gram14_run box13283_1_gram14_left_eq box13283_1_gram14_right_eq box13283_1_gram15_checked box13283_1_gram16_checked

def box13283_1_gram12 : Tree 12 := .split 4 0x403143a542858654 4 6 (-152463133684940) box13283_1_gram13 box13283_1_gram14
private theorem box13283_1_gram12_checked : box13283_1_gram12.checkToFrom row13283Orientation.signs (fun _ => false) box13283_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box13283_1_gram12_run box13283_1_gram12_left_eq box13283_1_gram12_right_eq box13283_1_gram13_checked box13283_1_gram14_checked

def box13283_1_gram2 : Tree 12 := .split 4 0x4031437174b68654 4 5 (62142239410324) box13283_1_gram3 box13283_1_gram12
private theorem box13283_1_gram2_checked : box13283_1_gram2.checkToFrom row13283Orientation.signs (fun _ => false) box13283_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box13283_1_gram2_run box13283_1_gram2_left_eq box13283_1_gram2_right_eq box13283_1_gram3_checked box13283_1_gram12_checked

private def box13283_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_1_gram1_right.bind (run row13283Orientation.signs 2 0x429661a4))).map Grid.toRows)
private def box13283_1_gram17_run0 : Option (Grid 12) := box13283_1_gram17_run0Rows.map Grid.ofRows
private theorem box13283_1_gram17_run0_eq : (box13283_1_gram1_right.bind (run row13283Orientation.signs 2 0x429661a4)) = box13283_1_gram17_run0 := by decide +kernel

private theorem box13283_1_gram17_run : box13283_1_gram1_right.bind (run row13283Orientation.signs 2 0x429661a4) = box13283_1_gram17_run0 :=
  box13283_1_gram17_run0_eq

private def box13283_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_1_gram17_run0 0 0 4 6 (-62142239410325) false).map Grid.toRows)
private def box13283_1_gram17_left : Option (Grid 12) := box13283_1_gram17_leftRows.map Grid.ofRows
private theorem box13283_1_gram17_left_eq : splitChild? row13283Orientation.signs box13283_1_gram17_run0 0 0 4 6 (-62142239410325) false = box13283_1_gram17_left := by decide +kernel

private def box13283_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_1_gram17_run0 0 0 4 6 (-62142239410325) true).map Grid.toRows)
private def box13283_1_gram17_right : Option (Grid 12) := box13283_1_gram17_rightRows.map Grid.ofRows
private theorem box13283_1_gram17_right_eq : splitChild? row13283Orientation.signs box13283_1_gram17_run0 0 0 4 6 (-62142239410325) true = box13283_1_gram17_right := by decide +kernel

private def box13283_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_1_gram17_left.bind (run row13283Orientation.signs 2 0xba96a964))).map Grid.toRows)
private def box13283_1_gram18_run0 : Option (Grid 12) := box13283_1_gram18_run0Rows.map Grid.ofRows
private theorem box13283_1_gram18_run0_eq : (box13283_1_gram17_left.bind (run row13283Orientation.signs 2 0xba96a964)) = box13283_1_gram18_run0 := by decide +kernel

private theorem box13283_1_gram18_run : box13283_1_gram17_left.bind (run row13283Orientation.signs 2 0xba96a964) = box13283_1_gram18_run0 :=
  box13283_1_gram18_run0_eq

private def box13283_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_1_gram18_run0 0 0 4 5 (62142239410324) false).map Grid.toRows)
private def box13283_1_gram18_left : Option (Grid 12) := box13283_1_gram18_leftRows.map Grid.ofRows
private theorem box13283_1_gram18_left_eq : splitChild? row13283Orientation.signs box13283_1_gram18_run0 0 0 4 5 (62142239410324) false = box13283_1_gram18_left := by decide +kernel

private def box13283_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_1_gram18_run0 0 0 4 5 (62142239410324) true).map Grid.toRows)
private def box13283_1_gram18_right : Option (Grid 12) := box13283_1_gram18_rightRows.map Grid.ofRows
private theorem box13283_1_gram18_right_eq : splitChild? row13283Orientation.signs box13283_1_gram18_run0 0 0 4 5 (62142239410324) true = box13283_1_gram18_right := by decide +kernel

private def box13283_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_1_gram18_left.bind (run row13283Orientation.signs 1 0x95a4))).map Grid.toRows)
private def box13283_1_gram19_run0 : Option (Grid 12) := box13283_1_gram19_run0Rows.map Grid.ofRows
private theorem box13283_1_gram19_run0_eq : (box13283_1_gram18_left.bind (run row13283Orientation.signs 1 0x95a4)) = box13283_1_gram19_run0 := by decide +kernel

private theorem box13283_1_gram19_run : box13283_1_gram18_left.bind (run row13283Orientation.signs 1 0x95a4) = box13283_1_gram19_run0 :=
  box13283_1_gram19_run0_eq

private def box13283_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_1_gram19_run0 0 0 4 6 (-85872992000668) false).map Grid.toRows)
private def box13283_1_gram19_left : Option (Grid 12) := box13283_1_gram19_leftRows.map Grid.ofRows
private theorem box13283_1_gram19_left_eq : splitChild? row13283Orientation.signs box13283_1_gram19_run0 0 0 4 6 (-85872992000668) false = box13283_1_gram19_left := by decide +kernel

private def box13283_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_1_gram19_run0 0 0 4 6 (-85872992000668) true).map Grid.toRows)
private def box13283_1_gram19_right : Option (Grid 12) := box13283_1_gram19_rightRows.map Grid.ofRows
private theorem box13283_1_gram19_right_eq : splitChild? row13283Orientation.signs box13283_1_gram19_run0 0 0 4 6 (-85872992000668) true = box13283_1_gram19_right := by decide +kernel

private def box13283_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_1_gram19_left.bind (run row13283Orientation.signs 4 0xa596ba64a9649564))).map Grid.toRows)
private def box13283_1_gram20_run0 : Option (Grid 12) := box13283_1_gram20_run0Rows.map Grid.ofRows
private theorem box13283_1_gram20_run0_eq : (box13283_1_gram19_left.bind (run row13283Orientation.signs 4 0xa596ba64a9649564)) = box13283_1_gram20_run0 := by decide +kernel

private theorem box13283_1_gram20_run : box13283_1_gram19_left.bind (run row13283Orientation.signs 4 0xa596ba64a9649564) = box13283_1_gram20_run0 :=
  box13283_1_gram20_run0_eq

private def box13283_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_1_gram20_run0 0 0 4 5 (38411486819982) false).map Grid.toRows)
private def box13283_1_gram20_left : Option (Grid 12) := box13283_1_gram20_leftRows.map Grid.ofRows
private theorem box13283_1_gram20_left_eq : splitChild? row13283Orientation.signs box13283_1_gram20_run0 0 0 4 5 (38411486819982) false = box13283_1_gram20_left := by decide +kernel

private def box13283_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_1_gram20_run0 0 0 4 5 (38411486819982) true).map Grid.toRows)
private def box13283_1_gram20_right : Option (Grid 12) := box13283_1_gram20_rightRows.map Grid.ofRows
private theorem box13283_1_gram20_right_eq : splitChild? row13283Orientation.signs box13283_1_gram20_run0 0 0 4 5 (38411486819982) true = box13283_1_gram20_right := by decide +kernel

private def box13283_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_1_gram20_left.bind (run row13283Orientation.signs 19 0x8065869450648654605440826052504240318420431084b9b8924052504240314265b9a4ba54))).map Grid.toRows)
private def box13283_1_gram21_run0 : Option (Grid 12) := box13283_1_gram21_run0Rows.map Grid.ofRows
private theorem box13283_1_gram21_run0_eq : (box13283_1_gram20_left.bind (run row13283Orientation.signs 19 0x8065869450648654605440826052504240318420431084b9b8924052504240314265b9a4ba54)) = box13283_1_gram21_run0 := by decide +kernel

private theorem box13283_1_gram21_run : box13283_1_gram20_left.bind (run row13283Orientation.signs 19 0x8065869450648654605440826052504240318420431084b9b8924052504240314265b9a4ba54) = box13283_1_gram21_run0 :=
  box13283_1_gram21_run0_eq

def box13283_1_gram21 : Tree 12 := .close 19 0x8065869450648654605440826052504240318420431084b9b8924052504240314265b9a4ba54
private theorem box13283_1_gram21_checked : box13283_1_gram21.checkToFrom row13283Orientation.signs (fun _ => false) box13283_1_gram20_left = true :=
  Tree.checkToFrom_close_eq box13283_1_gram21_run (by decide +kernel)

private def box13283_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_1_gram20_right.bind (run row13283Orientation.signs 10 0x3120216561b451b4b15461545142b1a74265ba54))).map Grid.toRows)
private def box13283_1_gram22_run0 : Option (Grid 12) := box13283_1_gram22_run0Rows.map Grid.ofRows
private theorem box13283_1_gram22_run0_eq : (box13283_1_gram20_right.bind (run row13283Orientation.signs 10 0x3120216561b451b4b15461545142b1a74265ba54)) = box13283_1_gram22_run0 := by decide +kernel

private theorem box13283_1_gram22_run : box13283_1_gram20_right.bind (run row13283Orientation.signs 10 0x3120216561b451b4b15461545142b1a74265ba54) = box13283_1_gram22_run0 :=
  box13283_1_gram22_run0_eq

def box13283_1_gram22 : Tree 12 := .close 10 0x3120216561b451b4b15461545142b1a74265ba54
private theorem box13283_1_gram22_checked : box13283_1_gram22.checkToFrom row13283Orientation.signs (fun _ => false) box13283_1_gram20_right = true :=
  Tree.checkToFrom_close_eq box13283_1_gram22_run (by decide +kernel)

def box13283_1_gram20 : Tree 12 := .split 4 0xa596ba64a9649564 4 5 (38411486819982) box13283_1_gram21 box13283_1_gram22
private theorem box13283_1_gram20_checked : box13283_1_gram20.checkToFrom row13283Orientation.signs (fun _ => false) box13283_1_gram19_left = true :=
  Tree.checkToFrom_split_eq box13283_1_gram20_run box13283_1_gram20_left_eq box13283_1_gram20_right_eq box13283_1_gram21_checked box13283_1_gram22_checked

private def box13283_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_1_gram19_right.bind (run row13283Orientation.signs 24 0x5420509890a6a085a0546054a06250629041403143106054a8926052504240314310a25440524031a896426595a4a964))).map Grid.toRows)
private def box13283_1_gram23_run0 : Option (Grid 12) := box13283_1_gram23_run0Rows.map Grid.ofRows
private theorem box13283_1_gram23_run0_eq : (box13283_1_gram19_right.bind (run row13283Orientation.signs 24 0x5420509890a6a085a0546054a06250629041403143106054a8926052504240314310a25440524031a896426595a4a964)) = box13283_1_gram23_run0 := by decide +kernel

private theorem box13283_1_gram23_run : box13283_1_gram19_right.bind (run row13283Orientation.signs 24 0x5420509890a6a085a0546054a06250629041403143106054a8926052504240314310a25440524031a896426595a4a964) = box13283_1_gram23_run0 :=
  box13283_1_gram23_run0_eq

def box13283_1_gram23 : Tree 12 := .close 24 0x5420509890a6a085a0546054a06250629041403143106054a8926052504240314310a25440524031a896426595a4a964
private theorem box13283_1_gram23_checked : box13283_1_gram23.checkToFrom row13283Orientation.signs (fun _ => false) box13283_1_gram19_right = true :=
  Tree.checkToFrom_close_eq box13283_1_gram23_run (by decide +kernel)

def box13283_1_gram19 : Tree 12 := .split 1 0x95a4 4 6 (-85872992000668) box13283_1_gram20 box13283_1_gram23
private theorem box13283_1_gram19_checked : box13283_1_gram19.checkToFrom row13283Orientation.signs (fun _ => false) box13283_1_gram18_left = true :=
  Tree.checkToFrom_split_eq box13283_1_gram19_run box13283_1_gram19_left_eq box13283_1_gram19_right_eq box13283_1_gram20_checked box13283_1_gram23_checked

private def box13283_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_1_gram18_right.bind (run row13283Orientation.signs 2 0x40314285))).map Grid.toRows)
private def box13283_1_gram24_run0 : Option (Grid 12) := box13283_1_gram24_run0Rows.map Grid.ofRows
private theorem box13283_1_gram24_run0_eq : (box13283_1_gram18_right.bind (run row13283Orientation.signs 2 0x40314285)) = box13283_1_gram24_run0 := by decide +kernel

private theorem box13283_1_gram24_run : box13283_1_gram18_right.bind (run row13283Orientation.signs 2 0x40314285) = box13283_1_gram24_run0 :=
  box13283_1_gram24_run0_eq

private def box13283_1_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_1_gram24_run0 0 0 4 5 (85872992000666) false).map Grid.toRows)
private def box13283_1_gram24_left : Option (Grid 12) := box13283_1_gram24_leftRows.map Grid.ofRows
private theorem box13283_1_gram24_left_eq : splitChild? row13283Orientation.signs box13283_1_gram24_run0 0 0 4 5 (85872992000666) false = box13283_1_gram24_left := by decide +kernel

private def box13283_1_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_1_gram24_run0 0 0 4 5 (85872992000666) true).map Grid.toRows)
private def box13283_1_gram24_right : Option (Grid 12) := box13283_1_gram24_rightRows.map Grid.ofRows
private theorem box13283_1_gram24_right_eq : splitChild? row13283Orientation.signs box13283_1_gram24_run0 0 0 4 5 (85872992000666) true = box13283_1_gram24_right := by decide +kernel

private def box13283_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_1_gram24_left.bind (run row13283Orientation.signs 3 0x51b4b1a7ba54))).map Grid.toRows)
private def box13283_1_gram25_run0 : Option (Grid 12) := box13283_1_gram25_run0Rows.map Grid.ofRows
private theorem box13283_1_gram25_run0_eq : (box13283_1_gram24_left.bind (run row13283Orientation.signs 3 0x51b4b1a7ba54)) = box13283_1_gram25_run0 := by decide +kernel

private theorem box13283_1_gram25_run : box13283_1_gram24_left.bind (run row13283Orientation.signs 3 0x51b4b1a7ba54) = box13283_1_gram25_run0 :=
  box13283_1_gram25_run0_eq

private def box13283_1_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_1_gram25_run0 0 0 4 6 (-85872992000668) false).map Grid.toRows)
private def box13283_1_gram25_left : Option (Grid 12) := box13283_1_gram25_leftRows.map Grid.ofRows
private theorem box13283_1_gram25_left_eq : splitChild? row13283Orientation.signs box13283_1_gram25_run0 0 0 4 6 (-85872992000668) false = box13283_1_gram25_left := by decide +kernel

private def box13283_1_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_1_gram25_run0 0 0 4 6 (-85872992000668) true).map Grid.toRows)
private def box13283_1_gram25_right : Option (Grid 12) := box13283_1_gram25_rightRows.map Grid.ofRows
private theorem box13283_1_gram25_right_eq : splitChild? row13283Orientation.signs box13283_1_gram25_run0 0 0 4 6 (-85872992000668) true = box13283_1_gram25_right := by decide +kernel

private theorem box13283_1_gram26_run : box13283_1_gram25_left.bind (run row13283Orientation.signs 0 0x0) = box13283_1_gram25_left :=
  run_from_zero row13283Orientation.signs 0 box13283_1_gram25_left

private def box13283_1_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_1_gram25_left 0 0 4 5 (74007615705495) false).map Grid.toRows)
private def box13283_1_gram26_left : Option (Grid 12) := box13283_1_gram26_leftRows.map Grid.ofRows
private theorem box13283_1_gram26_left_eq : splitChild? row13283Orientation.signs box13283_1_gram25_left 0 0 4 5 (74007615705495) false = box13283_1_gram26_left := by decide +kernel

private def box13283_1_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_1_gram25_left 0 0 4 5 (74007615705495) true).map Grid.toRows)
private def box13283_1_gram26_right : Option (Grid 12) := box13283_1_gram26_rightRows.map Grid.ofRows
private theorem box13283_1_gram26_right_eq : splitChild? row13283Orientation.signs box13283_1_gram25_left 0 0 4 5 (74007615705495) true = box13283_1_gram26_right := by decide +kernel

private def box13283_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_1_gram26_left.bind (run row13283Orientation.signs 5 0xb1545142b1a74265ba54))).map Grid.toRows)
private def box13283_1_gram27_run0 : Option (Grid 12) := box13283_1_gram27_run0Rows.map Grid.ofRows
private theorem box13283_1_gram27_run0_eq : (box13283_1_gram26_left.bind (run row13283Orientation.signs 5 0xb1545142b1a74265ba54)) = box13283_1_gram27_run0 := by decide +kernel

private theorem box13283_1_gram27_run : box13283_1_gram26_left.bind (run row13283Orientation.signs 5 0xb1545142b1a74265ba54) = box13283_1_gram27_run0 :=
  box13283_1_gram27_run0_eq

def box13283_1_gram27 : Tree 12 := .close 5 0xb1545142b1a74265ba54
private theorem box13283_1_gram27_checked : box13283_1_gram27.checkToFrom row13283Orientation.signs (fun _ => false) box13283_1_gram26_left = true :=
  Tree.checkToFrom_close_eq box13283_1_gram27_run (by decide +kernel)

private def box13283_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_1_gram26_right.bind (run row13283Orientation.signs 6 0x514242808496426551b48654))).map Grid.toRows)
private def box13283_1_gram28_run0 : Option (Grid 12) := box13283_1_gram28_run0Rows.map Grid.ofRows
private theorem box13283_1_gram28_run0_eq : (box13283_1_gram26_right.bind (run row13283Orientation.signs 6 0x514242808496426551b48654)) = box13283_1_gram28_run0 := by decide +kernel

private theorem box13283_1_gram28_run : box13283_1_gram26_right.bind (run row13283Orientation.signs 6 0x514242808496426551b48654) = box13283_1_gram28_run0 :=
  box13283_1_gram28_run0_eq

def box13283_1_gram28 : Tree 12 := .close 6 0x514242808496426551b48654
private theorem box13283_1_gram28_checked : box13283_1_gram28.checkToFrom row13283Orientation.signs (fun _ => false) box13283_1_gram26_right = true :=
  Tree.checkToFrom_close_eq box13283_1_gram28_run (by decide +kernel)

def box13283_1_gram26 : Tree 12 := .split 0 0x0 4 5 (74007615705495) box13283_1_gram27 box13283_1_gram28
private theorem box13283_1_gram26_checked : box13283_1_gram26.checkToFrom row13283Orientation.signs (fun _ => false) box13283_1_gram25_left = true :=
  Tree.checkToFrom_split_eq box13283_1_gram26_run box13283_1_gram26_left_eq box13283_1_gram26_right_eq box13283_1_gram27_checked box13283_1_gram28_checked

private def box13283_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_1_gram25_right.bind (run row13283Orientation.signs 4 0x2165615451424265))).map Grid.toRows)
private def box13283_1_gram29_run0 : Option (Grid 12) := box13283_1_gram29_run0Rows.map Grid.ofRows
private theorem box13283_1_gram29_run0_eq : (box13283_1_gram25_right.bind (run row13283Orientation.signs 4 0x2165615451424265)) = box13283_1_gram29_run0 := by decide +kernel

private theorem box13283_1_gram29_run : box13283_1_gram25_right.bind (run row13283Orientation.signs 4 0x2165615451424265) = box13283_1_gram29_run0 :=
  box13283_1_gram29_run0_eq

def box13283_1_gram29 : Tree 12 := .close 4 0x2165615451424265
private theorem box13283_1_gram29_checked : box13283_1_gram29.checkToFrom row13283Orientation.signs (fun _ => false) box13283_1_gram25_right = true :=
  Tree.checkToFrom_close_eq box13283_1_gram29_run (by decide +kernel)

def box13283_1_gram25 : Tree 12 := .split 3 0x51b4b1a7ba54 4 6 (-85872992000668) box13283_1_gram26 box13283_1_gram29
private theorem box13283_1_gram25_checked : box13283_1_gram25.checkToFrom row13283Orientation.signs (fun _ => false) box13283_1_gram24_left = true :=
  Tree.checkToFrom_split_eq box13283_1_gram25_run box13283_1_gram25_left_eq box13283_1_gram25_right_eq box13283_1_gram26_checked box13283_1_gram29_checked

private def box13283_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_1_gram24_right.bind (run row13283Orientation.signs 18 0x31202154428351424251432121303210215484a551b4b1a7a89643a542854265ba548654))).map Grid.toRows)
private def box13283_1_gram30_run0 : Option (Grid 12) := box13283_1_gram30_run0Rows.map Grid.ofRows
private theorem box13283_1_gram30_run0_eq : (box13283_1_gram24_right.bind (run row13283Orientation.signs 18 0x31202154428351424251432121303210215484a551b4b1a7a89643a542854265ba548654)) = box13283_1_gram30_run0 := by decide +kernel

private theorem box13283_1_gram30_run : box13283_1_gram24_right.bind (run row13283Orientation.signs 18 0x31202154428351424251432121303210215484a551b4b1a7a89643a542854265ba548654) = box13283_1_gram30_run0 :=
  box13283_1_gram30_run0_eq

def box13283_1_gram30 : Tree 12 := .close 18 0x31202154428351424251432121303210215484a551b4b1a7a89643a542854265ba548654
private theorem box13283_1_gram30_checked : box13283_1_gram30.checkToFrom row13283Orientation.signs (fun _ => false) box13283_1_gram24_right = true :=
  Tree.checkToFrom_close_eq box13283_1_gram30_run (by decide +kernel)

def box13283_1_gram24 : Tree 12 := .split 2 0x40314285 4 5 (85872992000666) box13283_1_gram25 box13283_1_gram30
private theorem box13283_1_gram24_checked : box13283_1_gram24.checkToFrom row13283Orientation.signs (fun _ => false) box13283_1_gram18_right = true :=
  Tree.checkToFrom_split_eq box13283_1_gram24_run box13283_1_gram24_left_eq box13283_1_gram24_right_eq box13283_1_gram25_checked box13283_1_gram30_checked

def box13283_1_gram18 : Tree 12 := .split 2 0xba96a964 4 5 (62142239410324) box13283_1_gram19 box13283_1_gram24
private theorem box13283_1_gram18_checked : box13283_1_gram18.checkToFrom row13283Orientation.signs (fun _ => false) box13283_1_gram17_left = true :=
  Tree.checkToFrom_split_eq box13283_1_gram18_run box13283_1_gram18_left_eq box13283_1_gram18_right_eq box13283_1_gram19_checked box13283_1_gram24_checked

private def box13283_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_1_gram17_right.bind (run row13283Orientation.signs 27 0x823121308120321021b9b1a7a1b491b4b9a4ba64a964916464a9b1a7a1b461b4ba64a96464a9b1a7ba64a964b16464a9ba9661a4a964))).map Grid.toRows)
private def box13283_1_gram31_run0 : Option (Grid 12) := box13283_1_gram31_run0Rows.map Grid.ofRows
private theorem box13283_1_gram31_run0_eq : (box13283_1_gram17_right.bind (run row13283Orientation.signs 27 0x823121308120321021b9b1a7a1b491b4b9a4ba64a964916464a9b1a7a1b461b4ba64a96464a9b1a7ba64a964b16464a9ba9661a4a964)) = box13283_1_gram31_run0 := by decide +kernel

private theorem box13283_1_gram31_run : box13283_1_gram17_right.bind (run row13283Orientation.signs 27 0x823121308120321021b9b1a7a1b491b4b9a4ba64a964916464a9b1a7a1b461b4ba64a96464a9b1a7ba64a964b16464a9ba9661a4a964) = box13283_1_gram31_run0 :=
  box13283_1_gram31_run0_eq

def box13283_1_gram31 : Tree 12 := .close 27 0x823121308120321021b9b1a7a1b491b4b9a4ba64a964916464a9b1a7a1b461b4ba64a96464a9b1a7ba64a964b16464a9ba9661a4a964
private theorem box13283_1_gram31_checked : box13283_1_gram31.checkToFrom row13283Orientation.signs (fun _ => false) box13283_1_gram17_right = true :=
  Tree.checkToFrom_close_eq box13283_1_gram31_run (by decide +kernel)

def box13283_1_gram17 : Tree 12 := .split 2 0x429661a4 4 6 (-62142239410325) box13283_1_gram18 box13283_1_gram31
private theorem box13283_1_gram17_checked : box13283_1_gram17.checkToFrom row13283Orientation.signs (fun _ => false) box13283_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box13283_1_gram17_run box13283_1_gram17_left_eq box13283_1_gram17_right_eq box13283_1_gram18_checked box13283_1_gram31_checked

def box13283_1_gram1 : Tree 12 := .split 0 0x0 4 6 (-109603744591010) box13283_1_gram2 box13283_1_gram17
private theorem box13283_1_gram1_checked : box13283_1_gram1.checkToFrom row13283Orientation.signs (fun _ => false) box13283_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box13283_1_gram1_run box13283_1_gram1_left_eq box13283_1_gram1_right_eq box13283_1_gram2_checked box13283_1_gram17_checked

private def box13283_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_1_gram0_right.bind (run row13283Orientation.signs 32 0x108551a4813221308120321021a881a2a24142802130321021a884a5a854a2414031428021304320321054a821a884a5a2414031428021304320a89684a5a964a85464523241428054a8a89684a5a954403154a8a89643a54285a954a8548654))).map Grid.toRows)
private def box13283_1_gram32_run0 : Option (Grid 12) := box13283_1_gram32_run0Rows.map Grid.ofRows
private theorem box13283_1_gram32_run0_eq : (box13283_1_gram0_right.bind (run row13283Orientation.signs 32 0x108551a4813221308120321021a881a2a24142802130321021a884a5a854a2414031428021304320321054a821a884a5a2414031428021304320a89684a5a964a85464523241428054a8a89684a5a954403154a8a89643a54285a954a8548654)) = box13283_1_gram32_run0 := by decide +kernel

private def box13283_1_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_1_gram32_run0.bind (run row13283Orientation.signs 16 0x108551a4813221308120321021a881a2a24142802130321021a884a5a854a241))).map Grid.toRows)
private def box13283_1_gram32_run32 : Option (Grid 12) := box13283_1_gram32_run32Rows.map Grid.ofRows
private theorem box13283_1_gram32_run32_eq : (box13283_1_gram32_run0.bind (run row13283Orientation.signs 16 0x108551a4813221308120321021a881a2a24142802130321021a884a5a854a241)) = box13283_1_gram32_run32 := by decide +kernel

private theorem box13283_1_gram32_run : box13283_1_gram0_right.bind (run row13283Orientation.signs 48 0x108551a4813221308120321021a881a2a24142802130321021a884a5a854a2414031428021304320321054a821a884a5a2414031428021304320a89684a5a964a85464523241428054a8a89684a5a954403154a8a89643a54285a954a8548654) = box13283_1_gram32_run32 :=
  run_from_eq row13283Orientation.signs 32 16 0x108551a4813221308120321021a881a2a24142802130321021a884a5a854a2414031428021304320321054a821a884a5a2414031428021304320a89684a5a964a85464523241428054a8a89684a5a954403154a8a89643a54285a954a8548654 box13283_1_gram32_run0_eq (box13283_1_gram32_run32_eq)

def box13283_1_gram32 : Tree 12 := .close 48 0x108551a4813221308120321021a881a2a24142802130321021a884a5a854a2414031428021304320321054a821a884a5a2414031428021304320a89684a5a964a85464523241428054a8a89684a5a954403154a8a89643a54285a954a8548654
private theorem box13283_1_gram32_checked : box13283_1_gram32.checkToFrom row13283Orientation.signs (fun _ => false) box13283_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box13283_1_gram32_run (by decide +kernel)

def box13283_1_gram0 : Tree 12 := .split 11 0x61202130321060522130321050626052869295825062 4 5 (109603744591009) box13283_1_gram1 box13283_1_gram32
private theorem box13283_1_gram0_checked : box13283_1_gram0.checkToFrom row13283Orientation.signs (fun _ => false) box13283_1_start = true :=
  Tree.checkToFrom_split_eq box13283_1_gram0_run box13283_1_gram0_left_eq box13283_1_gram0_right_eq box13283_1_gram1_checked box13283_1_gram32_checked

def box13283_1 : CoherenceTree 12 := .box box13283_1_gram0

theorem box13283_1_checked : box13283_1.withAngles row13283Pattern row13283Orientation.signs row13283Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13283Pattern) (s := row13283Orientation.signs) (cuts := row13283Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box13283_1_gram0)
    box13283_1_start_eq box13283_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
