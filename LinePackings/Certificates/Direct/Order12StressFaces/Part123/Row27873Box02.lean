module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27873Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27873Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27873 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27873_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27873Pattern row27873Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box27873_2_start : Option (Grid 12) := box27873_2_startRows.map Grid.ofRows
private theorem box27873_2_start_eq : (some (angleStart row27873Pattern row27873Cuts (204526754952379, 204896190859312))) = box27873_2_start := by decide +kernel

private def box27873_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_2_start.bind (run row27873Orientation.signs 15 0x21303210b18484b121303210b1842130321084b77094b781a04121303210))).map Grid.toRows)
private def box27873_2_gram0_run0 : Option (Grid 12) := box27873_2_gram0_run0Rows.map Grid.ofRows
private theorem box27873_2_gram0_run0_eq : (box27873_2_start.bind (run row27873Orientation.signs 15 0x21303210b18484b121303210b1842130321084b77094b781a04121303210)) = box27873_2_gram0_run0 := by decide +kernel

private theorem box27873_2_gram0_run : box27873_2_start.bind (run row27873Orientation.signs 15 0x21303210b18484b121303210b1842130321084b77094b781a04121303210) = box27873_2_gram0_run0 :=
  box27873_2_gram0_run0_eq

private def box27873_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_2_gram0_run0 0 0 3 4 (128901610584125) false).map Grid.toRows)
private def box27873_2_gram0_left : Option (Grid 12) := box27873_2_gram0_leftRows.map Grid.ofRows
private theorem box27873_2_gram0_left_eq : splitChild? row27873Orientation.signs box27873_2_gram0_run0 0 0 3 4 (128901610584125) false = box27873_2_gram0_left := by decide +kernel

private def box27873_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_2_gram0_run0 0 0 3 4 (128901610584125) true).map Grid.toRows)
private def box27873_2_gram0_right : Option (Grid 12) := box27873_2_gram0_rightRows.map Grid.ofRows
private theorem box27873_2_gram0_right_eq : splitChild? row27873Orientation.signs box27873_2_gram0_run0 0 0 3 4 (128901610584125) true = box27873_2_gram0_right := by decide +kernel

private def box27873_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_2_gram0_left.bind (run row27873Orientation.signs 7 0x54b143517594b18484b154b15431))).map Grid.toRows)
private def box27873_2_gram1_run0 : Option (Grid 12) := box27873_2_gram1_run0Rows.map Grid.ofRows
private theorem box27873_2_gram1_run0_eq : (box27873_2_gram0_left.bind (run row27873Orientation.signs 7 0x54b143517594b18484b154b15431)) = box27873_2_gram1_run0 := by decide +kernel

private theorem box27873_2_gram1_run : box27873_2_gram0_left.bind (run row27873Orientation.signs 7 0x54b143517594b18484b154b15431) = box27873_2_gram1_run0 :=
  box27873_2_gram1_run0_eq

private def box27873_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_2_gram1_run0 0 0 1 7 (-79356984746541) false).map Grid.toRows)
private def box27873_2_gram1_left : Option (Grid 12) := box27873_2_gram1_leftRows.map Grid.ofRows
private theorem box27873_2_gram1_left_eq : splitChild? row27873Orientation.signs box27873_2_gram1_run0 0 0 1 7 (-79356984746541) false = box27873_2_gram1_left := by decide +kernel

private def box27873_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_2_gram1_run0 0 0 1 7 (-79356984746541) true).map Grid.toRows)
private def box27873_2_gram1_right : Option (Grid 12) := box27873_2_gram1_rightRows.map Grid.ofRows
private theorem box27873_2_gram1_right_eq : splitChild? row27873Orientation.signs box27873_2_gram1_run0 0 0 1 7 (-79356984746541) true = box27873_2_gram1_right := by decide +kernel

private theorem box27873_2_gram2_run : box27873_2_gram1_left.bind (run row27873Orientation.signs 0 0x0) = box27873_2_gram1_left :=
  run_from_zero row27873Orientation.signs 0 box27873_2_gram1_left

private def box27873_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_2_gram1_left 0 0 3 4 (90904331112217) false).map Grid.toRows)
private def box27873_2_gram2_left : Option (Grid 12) := box27873_2_gram2_leftRows.map Grid.ofRows
private theorem box27873_2_gram2_left_eq : splitChild? row27873Orientation.signs box27873_2_gram1_left 0 0 3 4 (90904331112217) false = box27873_2_gram2_left := by decide +kernel

private def box27873_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_2_gram1_left 0 0 3 4 (90904331112217) true).map Grid.toRows)
private def box27873_2_gram2_right : Option (Grid 12) := box27873_2_gram2_rightRows.map Grid.ofRows
private theorem box27873_2_gram2_right_eq : splitChild? row27873Orientation.signs box27873_2_gram1_left 0 0 3 4 (90904331112217) true = box27873_2_gram2_right := by decide +kernel

private def box27873_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_2_gram2_left.bind (run row27873Orientation.signs 18 0xa0626052503152a6a25352a6a394a253a5434395a394a094527450437541534154314031))).map Grid.toRows)
private def box27873_2_gram3_run0 : Option (Grid 12) := box27873_2_gram3_run0Rows.map Grid.ofRows
private theorem box27873_2_gram3_run0_eq : (box27873_2_gram2_left.bind (run row27873Orientation.signs 18 0xa0626052503152a6a25352a6a394a253a5434395a394a094527450437541534154314031)) = box27873_2_gram3_run0 := by decide +kernel

private theorem box27873_2_gram3_run : box27873_2_gram2_left.bind (run row27873Orientation.signs 18 0xa0626052503152a6a25352a6a394a253a5434395a394a094527450437541534154314031) = box27873_2_gram3_run0 :=
  box27873_2_gram3_run0_eq

def box27873_2_gram3 : Tree 12 := .close 18 0xa0626052503152a6a25352a6a394a253a5434395a394a094527450437541534154314031
private theorem box27873_2_gram3_checked : box27873_2_gram3.checkToFrom row27873Orientation.signs (fun _ => false) box27873_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box27873_2_gram3_run (by decide +kernel)

private def box27873_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_2_gram2_right.bind (run row27873Orientation.signs 4 0xa231a394a1949143))).map Grid.toRows)
private def box27873_2_gram4_run0 : Option (Grid 12) := box27873_2_gram4_run0Rows.map Grid.ofRows
private theorem box27873_2_gram4_run0_eq : (box27873_2_gram2_right.bind (run row27873Orientation.signs 4 0xa231a394a1949143)) = box27873_2_gram4_run0 := by decide +kernel

private theorem box27873_2_gram4_run : box27873_2_gram2_right.bind (run row27873Orientation.signs 4 0xa231a394a1949143) = box27873_2_gram4_run0 :=
  box27873_2_gram4_run0_eq

private def box27873_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_2_gram4_run0 0 0 1 7 (-108792618441341) false).map Grid.toRows)
private def box27873_2_gram4_left : Option (Grid 12) := box27873_2_gram4_leftRows.map Grid.ofRows
private theorem box27873_2_gram4_left_eq : splitChild? row27873Orientation.signs box27873_2_gram4_run0 0 0 1 7 (-108792618441341) false = box27873_2_gram4_left := by decide +kernel

private def box27873_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_2_gram4_run0 0 0 1 7 (-108792618441341) true).map Grid.toRows)
private def box27873_2_gram4_right : Option (Grid 12) := box27873_2_gram4_rightRows.map Grid.ofRows
private theorem box27873_2_gram4_right_eq : splitChild? row27873Orientation.signs box27873_2_gram4_run0 0 0 1 7 (-108792618441341) true = box27873_2_gram4_right := by decide +kernel

private def box27873_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_2_gram4_left.bind (run row27873Orientation.signs 5 0xb7848471718484717184))).map Grid.toRows)
private def box27873_2_gram5_run0 : Option (Grid 12) := box27873_2_gram5_run0Rows.map Grid.ofRows
private theorem box27873_2_gram5_run0_eq : (box27873_2_gram4_left.bind (run row27873Orientation.signs 5 0xb7848471718484717184)) = box27873_2_gram5_run0 := by decide +kernel

private theorem box27873_2_gram5_run : box27873_2_gram4_left.bind (run row27873Orientation.signs 5 0xb7848471718484717184) = box27873_2_gram5_run0 :=
  box27873_2_gram5_run0_eq

private def box27873_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_2_gram5_run0 0 0 3 4 (109902970848171) false).map Grid.toRows)
private def box27873_2_gram5_left : Option (Grid 12) := box27873_2_gram5_leftRows.map Grid.ofRows
private theorem box27873_2_gram5_left_eq : splitChild? row27873Orientation.signs box27873_2_gram5_run0 0 0 3 4 (109902970848171) false = box27873_2_gram5_left := by decide +kernel

private def box27873_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_2_gram5_run0 0 0 3 4 (109902970848171) true).map Grid.toRows)
private def box27873_2_gram5_right : Option (Grid 12) := box27873_2_gram5_rightRows.map Grid.ofRows
private theorem box27873_2_gram5_right_eq : splitChild? row27873Orientation.signs box27873_2_gram5_run0 0 0 3 4 (109902970848171) true = box27873_2_gram5_right := by decide +kernel

private def box27873_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_2_gram5_left.bind (run row27873Orientation.signs 19 0xa062a231a03121303210609776b5a394a194b654217391439043327175417341704154314031))).map Grid.toRows)
private def box27873_2_gram6_run0 : Option (Grid 12) := box27873_2_gram6_run0Rows.map Grid.ofRows
private theorem box27873_2_gram6_run0_eq : (box27873_2_gram5_left.bind (run row27873Orientation.signs 19 0xa062a231a03121303210609776b5a394a194b654217391439043327175417341704154314031)) = box27873_2_gram6_run0 := by decide +kernel

private theorem box27873_2_gram6_run : box27873_2_gram5_left.bind (run row27873Orientation.signs 19 0xa062a231a03121303210609776b5a394a194b654217391439043327175417341704154314031) = box27873_2_gram6_run0 :=
  box27873_2_gram6_run0_eq

def box27873_2_gram6 : Tree 12 := .close 19 0xa062a231a03121303210609776b5a394a194b654217391439043327175417341704154314031
private theorem box27873_2_gram6_checked : box27873_2_gram6.checkToFrom row27873Orientation.signs (fun _ => false) box27873_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box27873_2_gram6_run (by decide +kernel)

private def box27873_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_2_gram5_right.bind (run row27873Orientation.signs 10 0xa06260a1a231a0312130a394a194914332717341))).map Grid.toRows)
private def box27873_2_gram7_run0 : Option (Grid 12) := box27873_2_gram7_run0Rows.map Grid.ofRows
private theorem box27873_2_gram7_run0_eq : (box27873_2_gram5_right.bind (run row27873Orientation.signs 10 0xa06260a1a231a0312130a394a194914332717341)) = box27873_2_gram7_run0 := by decide +kernel

private theorem box27873_2_gram7_run : box27873_2_gram5_right.bind (run row27873Orientation.signs 10 0xa06260a1a231a0312130a394a194914332717341) = box27873_2_gram7_run0 :=
  box27873_2_gram7_run0_eq

def box27873_2_gram7 : Tree 12 := .close 10 0xa06260a1a231a0312130a394a194914332717341
private theorem box27873_2_gram7_checked : box27873_2_gram7.checkToFrom row27873Orientation.signs (fun _ => false) box27873_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box27873_2_gram7_run (by decide +kernel)

def box27873_2_gram5 : Tree 12 := .split 5 0xb7848471718484717184 3 4 (109902970848171) box27873_2_gram6 box27873_2_gram7
private theorem box27873_2_gram5_checked : box27873_2_gram5.checkToFrom row27873Orientation.signs (fun _ => false) box27873_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box27873_2_gram5_run box27873_2_gram5_left_eq box27873_2_gram5_right_eq box27873_2_gram6_checked box27873_2_gram7_checked

private def box27873_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_2_gram4_right.bind (run row27873Orientation.signs 4 0x534154b1b1848471))).map Grid.toRows)
private def box27873_2_gram8_run0 : Option (Grid 12) := box27873_2_gram8_run0Rows.map Grid.ofRows
private theorem box27873_2_gram8_run0_eq : (box27873_2_gram4_right.bind (run row27873Orientation.signs 4 0x534154b1b1848471)) = box27873_2_gram8_run0 := by decide +kernel

private theorem box27873_2_gram8_run : box27873_2_gram4_right.bind (run row27873Orientation.signs 4 0x534154b1b1848471) = box27873_2_gram8_run0 :=
  box27873_2_gram8_run0_eq

private def box27873_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_2_gram8_run0 0 0 3 4 (109902970848171) false).map Grid.toRows)
private def box27873_2_gram8_left : Option (Grid 12) := box27873_2_gram8_leftRows.map Grid.ofRows
private theorem box27873_2_gram8_left_eq : splitChild? row27873Orientation.signs box27873_2_gram8_run0 0 0 3 4 (109902970848171) false = box27873_2_gram8_left := by decide +kernel

private def box27873_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_2_gram8_run0 0 0 3 4 (109902970848171) true).map Grid.toRows)
private def box27873_2_gram8_right : Option (Grid 12) := box27873_2_gram8_rightRows.map Grid.ofRows
private theorem box27873_2_gram8_right_eq : splitChild? row27873Orientation.signs box27873_2_gram8_run0 0 0 3 4 (109902970848171) true = box27873_2_gram8_right := by decide +kernel

private def box27873_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_2_gram8_left.bind (run row27873Orientation.signs 19 0xa062605252a052a6a253a543a06260a1a531a231a031503152a6a394a194a543914350435341))).map Grid.toRows)
private def box27873_2_gram9_run0 : Option (Grid 12) := box27873_2_gram9_run0Rows.map Grid.ofRows
private theorem box27873_2_gram9_run0_eq : (box27873_2_gram8_left.bind (run row27873Orientation.signs 19 0xa062605252a052a6a253a543a06260a1a531a231a031503152a6a394a194a543914350435341)) = box27873_2_gram9_run0 := by decide +kernel

private theorem box27873_2_gram9_run : box27873_2_gram8_left.bind (run row27873Orientation.signs 19 0xa062605252a052a6a253a543a06260a1a531a231a031503152a6a394a194a543914350435341) = box27873_2_gram9_run0 :=
  box27873_2_gram9_run0_eq

def box27873_2_gram9 : Tree 12 := .close 19 0xa062605252a052a6a253a543a06260a1a531a231a031503152a6a394a194a543914350435341
private theorem box27873_2_gram9_checked : box27873_2_gram9.checkToFrom row27873Orientation.signs (fun _ => false) box27873_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box27873_2_gram9_run (by decide +kernel)

private def box27873_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_2_gram8_right.bind (run row27873Orientation.signs 27 0x90a4a062a25352a6a25352a6a25352a6a25352a6a25352a6a25352a6a25352a6a25352a6a54360a1a531a231a031a394a19491434031))).map Grid.toRows)
private def box27873_2_gram10_run0 : Option (Grid 12) := box27873_2_gram10_run0Rows.map Grid.ofRows
private theorem box27873_2_gram10_run0_eq : (box27873_2_gram8_right.bind (run row27873Orientation.signs 27 0x90a4a062a25352a6a25352a6a25352a6a25352a6a25352a6a25352a6a25352a6a25352a6a54360a1a531a231a031a394a19491434031)) = box27873_2_gram10_run0 := by decide +kernel

private theorem box27873_2_gram10_run : box27873_2_gram8_right.bind (run row27873Orientation.signs 27 0x90a4a062a25352a6a25352a6a25352a6a25352a6a25352a6a25352a6a25352a6a25352a6a54360a1a531a231a031a394a19491434031) = box27873_2_gram10_run0 :=
  box27873_2_gram10_run0_eq

private def box27873_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_2_gram10_run0 0 0 1 7 (-94074801593941) false).map Grid.toRows)
private def box27873_2_gram10_left : Option (Grid 12) := box27873_2_gram10_leftRows.map Grid.ofRows
private theorem box27873_2_gram10_left_eq : splitChild? row27873Orientation.signs box27873_2_gram10_run0 0 0 1 7 (-94074801593941) false = box27873_2_gram10_left := by decide +kernel

private def box27873_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_2_gram10_run0 0 0 1 7 (-94074801593941) true).map Grid.toRows)
private def box27873_2_gram10_right : Option (Grid 12) := box27873_2_gram10_rightRows.map Grid.ofRows
private theorem box27873_2_gram10_right_eq : splitChild? row27873Orientation.signs box27873_2_gram10_run0 0 0 1 7 (-94074801593941) true = box27873_2_gram10_right := by decide +kernel

private def box27873_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_2_gram10_left.bind (run row27873Orientation.signs 5 0xa062a231213032717341))).map Grid.toRows)
private def box27873_2_gram11_run0 : Option (Grid 12) := box27873_2_gram11_run0Rows.map Grid.ofRows
private theorem box27873_2_gram11_run0_eq : (box27873_2_gram10_left.bind (run row27873Orientation.signs 5 0xa062a231213032717341)) = box27873_2_gram11_run0 := by decide +kernel

private theorem box27873_2_gram11_run : box27873_2_gram10_left.bind (run row27873Orientation.signs 5 0xa062a231213032717341) = box27873_2_gram11_run0 :=
  box27873_2_gram11_run0_eq

def box27873_2_gram11 : Tree 12 := .close 5 0xa062a231213032717341
private theorem box27873_2_gram11_checked : box27873_2_gram11.checkToFrom row27873Orientation.signs (fun _ => false) box27873_2_gram10_left = true :=
  Tree.checkToFrom_close_eq box27873_2_gram11_run (by decide +kernel)

private def box27873_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_2_gram10_right.bind (run row27873Orientation.signs 7 0x913090a4a0727091a74170419031))).map Grid.toRows)
private def box27873_2_gram12_run0 : Option (Grid 12) := box27873_2_gram12_run0Rows.map Grid.ofRows
private theorem box27873_2_gram12_run0_eq : (box27873_2_gram10_right.bind (run row27873Orientation.signs 7 0x913090a4a0727091a74170419031)) = box27873_2_gram12_run0 := by decide +kernel

private theorem box27873_2_gram12_run : box27873_2_gram10_right.bind (run row27873Orientation.signs 7 0x913090a4a0727091a74170419031) = box27873_2_gram12_run0 :=
  box27873_2_gram12_run0_eq

def box27873_2_gram12 : Tree 12 := .close 7 0x913090a4a0727091a74170419031
private theorem box27873_2_gram12_checked : box27873_2_gram12.checkToFrom row27873Orientation.signs (fun _ => false) box27873_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box27873_2_gram12_run (by decide +kernel)

def box27873_2_gram10 : Tree 12 := .split 27 0x90a4a062a25352a6a25352a6a25352a6a25352a6a25352a6a25352a6a25352a6a25352a6a54360a1a531a231a031a394a19491434031 1 7 (-94074801593941) box27873_2_gram11 box27873_2_gram12
private theorem box27873_2_gram10_checked : box27873_2_gram10.checkToFrom row27873Orientation.signs (fun _ => false) box27873_2_gram8_right = true :=
  Tree.checkToFrom_split_eq box27873_2_gram10_run box27873_2_gram10_left_eq box27873_2_gram10_right_eq box27873_2_gram11_checked box27873_2_gram12_checked

def box27873_2_gram8 : Tree 12 := .split 4 0x534154b1b1848471 3 4 (109902970848171) box27873_2_gram9 box27873_2_gram10
private theorem box27873_2_gram8_checked : box27873_2_gram8.checkToFrom row27873Orientation.signs (fun _ => false) box27873_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box27873_2_gram8_run box27873_2_gram8_left_eq box27873_2_gram8_right_eq box27873_2_gram9_checked box27873_2_gram10_checked

def box27873_2_gram4 : Tree 12 := .split 4 0xa231a394a1949143 1 7 (-108792618441341) box27873_2_gram5 box27873_2_gram8
private theorem box27873_2_gram4_checked : box27873_2_gram4.checkToFrom row27873Orientation.signs (fun _ => false) box27873_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box27873_2_gram4_run box27873_2_gram4_left_eq box27873_2_gram4_right_eq box27873_2_gram5_checked box27873_2_gram8_checked

def box27873_2_gram2 : Tree 12 := .split 0 0x0 3 4 (90904331112217) box27873_2_gram3 box27873_2_gram4
private theorem box27873_2_gram2_checked : box27873_2_gram2.checkToFrom row27873Orientation.signs (fun _ => false) box27873_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box27873_2_gram2_run box27873_2_gram2_left_eq box27873_2_gram2_right_eq box27873_2_gram3_checked box27873_2_gram4_checked

private theorem box27873_2_gram13_run : box27873_2_gram1_right.bind (run row27873Orientation.signs 0 0x0) = box27873_2_gram1_right :=
  run_from_zero row27873Orientation.signs 0 box27873_2_gram1_right

private def box27873_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_2_gram1_right 0 0 3 4 (90904331112217) false).map Grid.toRows)
private def box27873_2_gram13_left : Option (Grid 12) := box27873_2_gram13_leftRows.map Grid.ofRows
private theorem box27873_2_gram13_left_eq : splitChild? row27873Orientation.signs box27873_2_gram1_right 0 0 3 4 (90904331112217) false = box27873_2_gram13_left := by decide +kernel

private def box27873_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_2_gram1_right 0 0 3 4 (90904331112217) true).map Grid.toRows)
private def box27873_2_gram13_right : Option (Grid 12) := box27873_2_gram13_rightRows.map Grid.ofRows
private theorem box27873_2_gram13_right_eq : splitChild? row27873Orientation.signs box27873_2_gram1_right 0 0 3 4 (90904331112217) true = box27873_2_gram13_right := by decide +kernel

private def box27873_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_2_gram13_left.bind (run row27873Orientation.signs 28 0xa0626052503152a6a253a54354b15341521052a6a394a094b193a54354b1a231503140314395b394a394b194a19491539143504353415431))).map Grid.toRows)
private def box27873_2_gram14_run0 : Option (Grid 12) := box27873_2_gram14_run0Rows.map Grid.ofRows
private theorem box27873_2_gram14_run0_eq : (box27873_2_gram13_left.bind (run row27873Orientation.signs 28 0xa0626052503152a6a253a54354b15341521052a6a394a094b193a54354b1a231503140314395b394a394b194a19491539143504353415431)) = box27873_2_gram14_run0 := by decide +kernel

private theorem box27873_2_gram14_run : box27873_2_gram13_left.bind (run row27873Orientation.signs 28 0xa0626052503152a6a253a54354b15341521052a6a394a094b193a54354b1a231503140314395b394a394b194a19491539143504353415431) = box27873_2_gram14_run0 :=
  box27873_2_gram14_run0_eq

def box27873_2_gram14 : Tree 12 := .close 28 0xa0626052503152a6a253a54354b15341521052a6a394a094b193a54354b1a231503140314395b394a394b194a19491539143504353415431
private theorem box27873_2_gram14_checked : box27873_2_gram14.checkToFrom row27873Orientation.signs (fun _ => false) box27873_2_gram13_left = true :=
  Tree.checkToFrom_close_eq box27873_2_gram14_run (by decide +kernel)

private def box27873_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_2_gram13_right.bind (run row27873Orientation.signs 6 0xa231a394a194914350434031))).map Grid.toRows)
private def box27873_2_gram15_run0 : Option (Grid 12) := box27873_2_gram15_run0Rows.map Grid.ofRows
private theorem box27873_2_gram15_run0_eq : (box27873_2_gram13_right.bind (run row27873Orientation.signs 6 0xa231a394a194914350434031)) = box27873_2_gram15_run0 := by decide +kernel

private theorem box27873_2_gram15_run : box27873_2_gram13_right.bind (run row27873Orientation.signs 6 0xa231a394a194914350434031) = box27873_2_gram15_run0 :=
  box27873_2_gram15_run0_eq

private def box27873_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_2_gram15_run0 0 0 1 7 (-49921351051741) false).map Grid.toRows)
private def box27873_2_gram15_left : Option (Grid 12) := box27873_2_gram15_leftRows.map Grid.ofRows
private theorem box27873_2_gram15_left_eq : splitChild? row27873Orientation.signs box27873_2_gram15_run0 0 0 1 7 (-49921351051741) false = box27873_2_gram15_left := by decide +kernel

private def box27873_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_2_gram15_run0 0 0 1 7 (-49921351051741) true).map Grid.toRows)
private def box27873_2_gram15_right : Option (Grid 12) := box27873_2_gram15_rightRows.map Grid.ofRows
private theorem box27873_2_gram15_right_eq : splitChild? row27873Orientation.signs box27873_2_gram15_run0 0 0 1 7 (-49921351051741) true = box27873_2_gram15_right := by decide +kernel

private theorem box27873_2_gram16_run : box27873_2_gram15_left.bind (run row27873Orientation.signs 0 0x0) = box27873_2_gram15_left :=
  run_from_zero row27873Orientation.signs 0 box27873_2_gram15_left

private def box27873_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_2_gram15_left 0 0 3 4 (109902970848171) false).map Grid.toRows)
private def box27873_2_gram16_left : Option (Grid 12) := box27873_2_gram16_leftRows.map Grid.ofRows
private theorem box27873_2_gram16_left_eq : splitChild? row27873Orientation.signs box27873_2_gram15_left 0 0 3 4 (109902970848171) false = box27873_2_gram16_left := by decide +kernel

private def box27873_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_2_gram15_left 0 0 3 4 (109902970848171) true).map Grid.toRows)
private def box27873_2_gram16_right : Option (Grid 12) := box27873_2_gram16_rightRows.map Grid.ofRows
private theorem box27873_2_gram16_right_eq : splitChild? row27873Orientation.signs box27873_2_gram15_left 0 0 3 4 (109902970848171) true = box27873_2_gram16_right := by decide +kernel

private def box27873_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_2_gram16_left.bind (run row27873Orientation.signs 20 0xa062605252a052a6a253a543a06254b160a1a531a231a0315031b1a952a6a394a194a54391435341))).map Grid.toRows)
private def box27873_2_gram17_run0 : Option (Grid 12) := box27873_2_gram17_run0Rows.map Grid.ofRows
private theorem box27873_2_gram17_run0_eq : (box27873_2_gram16_left.bind (run row27873Orientation.signs 20 0xa062605252a052a6a253a543a06254b160a1a531a231a0315031b1a952a6a394a194a54391435341)) = box27873_2_gram17_run0 := by decide +kernel

private theorem box27873_2_gram17_run : box27873_2_gram16_left.bind (run row27873Orientation.signs 20 0xa062605252a052a6a253a543a06254b160a1a531a231a0315031b1a952a6a394a194a54391435341) = box27873_2_gram17_run0 :=
  box27873_2_gram17_run0_eq

def box27873_2_gram17 : Tree 12 := .close 20 0xa062605252a052a6a253a543a06254b160a1a531a231a0315031b1a952a6a394a194a54391435341
private theorem box27873_2_gram17_checked : box27873_2_gram17.checkToFrom row27873Orientation.signs (fun _ => false) box27873_2_gram16_left = true :=
  Tree.checkToFrom_close_eq box27873_2_gram17_run (by decide +kernel)

private def box27873_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_2_gram16_right.bind (run row27873Orientation.signs 9 0xa0727091a741a031a394a194709491439043))).map Grid.toRows)
private def box27873_2_gram18_run0 : Option (Grid 12) := box27873_2_gram18_run0Rows.map Grid.ofRows
private theorem box27873_2_gram18_run0_eq : (box27873_2_gram16_right.bind (run row27873Orientation.signs 9 0xa0727091a741a031a394a194709491439043)) = box27873_2_gram18_run0 := by decide +kernel

private theorem box27873_2_gram18_run : box27873_2_gram16_right.bind (run row27873Orientation.signs 9 0xa0727091a741a031a394a194709491439043) = box27873_2_gram18_run0 :=
  box27873_2_gram18_run0_eq

def box27873_2_gram18 : Tree 12 := .close 9 0xa0727091a741a031a394a194709491439043
private theorem box27873_2_gram18_checked : box27873_2_gram18.checkToFrom row27873Orientation.signs (fun _ => false) box27873_2_gram16_right = true :=
  Tree.checkToFrom_close_eq box27873_2_gram18_run (by decide +kernel)

def box27873_2_gram16 : Tree 12 := .split 0 0x0 3 4 (109902970848171) box27873_2_gram17 box27873_2_gram18
private theorem box27873_2_gram16_checked : box27873_2_gram16.checkToFrom row27873Orientation.signs (fun _ => false) box27873_2_gram15_left = true :=
  Tree.checkToFrom_split_eq box27873_2_gram16_run box27873_2_gram16_left_eq box27873_2_gram16_right_eq box27873_2_gram17_checked box27873_2_gram18_checked

private def box27873_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_2_gram15_right.bind (run row27873Orientation.signs 7 0x431040a990a4a0727051a7417541))).map Grid.toRows)
private def box27873_2_gram19_run0 : Option (Grid 12) := box27873_2_gram19_run0Rows.map Grid.ofRows
private theorem box27873_2_gram19_run0_eq : (box27873_2_gram15_right.bind (run row27873Orientation.signs 7 0x431040a990a4a0727051a7417541)) = box27873_2_gram19_run0 := by decide +kernel

private theorem box27873_2_gram19_run : box27873_2_gram15_right.bind (run row27873Orientation.signs 7 0x431040a990a4a0727051a7417541) = box27873_2_gram19_run0 :=
  box27873_2_gram19_run0_eq

def box27873_2_gram19 : Tree 12 := .close 7 0x431040a990a4a0727051a7417541
private theorem box27873_2_gram19_checked : box27873_2_gram19.checkToFrom row27873Orientation.signs (fun _ => false) box27873_2_gram15_right = true :=
  Tree.checkToFrom_close_eq box27873_2_gram19_run (by decide +kernel)

def box27873_2_gram15 : Tree 12 := .split 6 0xa231a394a194914350434031 1 7 (-49921351051741) box27873_2_gram16 box27873_2_gram19
private theorem box27873_2_gram15_checked : box27873_2_gram15.checkToFrom row27873Orientation.signs (fun _ => false) box27873_2_gram13_right = true :=
  Tree.checkToFrom_split_eq box27873_2_gram15_run box27873_2_gram15_left_eq box27873_2_gram15_right_eq box27873_2_gram16_checked box27873_2_gram19_checked

def box27873_2_gram13 : Tree 12 := .split 0 0x0 3 4 (90904331112217) box27873_2_gram14 box27873_2_gram15
private theorem box27873_2_gram13_checked : box27873_2_gram13.checkToFrom row27873Orientation.signs (fun _ => false) box27873_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box27873_2_gram13_run box27873_2_gram13_left_eq box27873_2_gram13_right_eq box27873_2_gram14_checked box27873_2_gram15_checked

def box27873_2_gram1 : Tree 12 := .split 7 0x54b143517594b18484b154b15431 1 7 (-79356984746541) box27873_2_gram2 box27873_2_gram13
private theorem box27873_2_gram1_checked : box27873_2_gram1.checkToFrom row27873Orientation.signs (fun _ => false) box27873_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27873_2_gram1_run box27873_2_gram1_left_eq box27873_2_gram1_right_eq box27873_2_gram2_checked box27873_2_gram13_checked

private def box27873_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_2_gram0_right.bind (run row27873Orientation.signs 2 0x70944031))).map Grid.toRows)
private def box27873_2_gram20_run0 : Option (Grid 12) := box27873_2_gram20_run0Rows.map Grid.ofRows
private theorem box27873_2_gram20_run0_eq : (box27873_2_gram0_right.bind (run row27873Orientation.signs 2 0x70944031)) = box27873_2_gram20_run0 := by decide +kernel

private theorem box27873_2_gram20_run : box27873_2_gram0_right.bind (run row27873Orientation.signs 2 0x70944031) = box27873_2_gram20_run0 :=
  box27873_2_gram20_run0_eq

private def box27873_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_2_gram20_run0 0 0 1 7 (-79168794842436) false).map Grid.toRows)
private def box27873_2_gram20_left : Option (Grid 12) := box27873_2_gram20_leftRows.map Grid.ofRows
private theorem box27873_2_gram20_left_eq : splitChild? row27873Orientation.signs box27873_2_gram20_run0 0 0 1 7 (-79168794842436) false = box27873_2_gram20_left := by decide +kernel

private def box27873_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_2_gram20_run0 0 0 1 7 (-79168794842436) true).map Grid.toRows)
private def box27873_2_gram20_right : Option (Grid 12) := box27873_2_gram20_rightRows.map Grid.ofRows
private theorem box27873_2_gram20_right_eq : splitChild? row27873Orientation.signs box27873_2_gram20_run0 0 0 1 7 (-79168794842436) true = box27873_2_gram20_right := by decide +kernel

private theorem box27873_2_gram21_run : box27873_2_gram20_left.bind (run row27873Orientation.signs 0 0x0) = box27873_2_gram20_left :=
  run_from_zero row27873Orientation.signs 0 box27873_2_gram20_left

private def box27873_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_2_gram20_left 0 0 3 4 (166898900721718) false).map Grid.toRows)
private def box27873_2_gram21_left : Option (Grid 12) := box27873_2_gram21_leftRows.map Grid.ofRows
private theorem box27873_2_gram21_left_eq : splitChild? row27873Orientation.signs box27873_2_gram20_left 0 0 3 4 (166898900721718) false = box27873_2_gram21_left := by decide +kernel

private def box27873_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_2_gram20_left 0 0 3 4 (166898900721718) true).map Grid.toRows)
private def box27873_2_gram21_right : Option (Grid 12) := box27873_2_gram21_rightRows.map Grid.ofRows
private theorem box27873_2_gram21_right_eq : splitChild? row27873Orientation.signs box27873_2_gram20_left 0 0 3 4 (166898900721718) true = box27873_2_gram21_right := by decide +kernel

private def box27873_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_2_gram21_left.bind (run row27873Orientation.signs 1 0xa394))).map Grid.toRows)
private def box27873_2_gram22_run0 : Option (Grid 12) := box27873_2_gram22_run0Rows.map Grid.ofRows
private theorem box27873_2_gram22_run0_eq : (box27873_2_gram21_left.bind (run row27873Orientation.signs 1 0xa394)) = box27873_2_gram22_run0 := by decide +kernel

private theorem box27873_2_gram22_run : box27873_2_gram21_left.bind (run row27873Orientation.signs 1 0xa394) = box27873_2_gram22_run0 :=
  box27873_2_gram22_run0_eq

private def box27873_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_2_gram22_run0 0 0 1 7 (-108389738647511) false).map Grid.toRows)
private def box27873_2_gram22_left : Option (Grid 12) := box27873_2_gram22_leftRows.map Grid.ofRows
private theorem box27873_2_gram22_left_eq : splitChild? row27873Orientation.signs box27873_2_gram22_run0 0 0 1 7 (-108389738647511) false = box27873_2_gram22_left := by decide +kernel

private def box27873_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_2_gram22_run0 0 0 1 7 (-108389738647511) true).map Grid.toRows)
private def box27873_2_gram22_right : Option (Grid 12) := box27873_2_gram22_rightRows.map Grid.ofRows
private theorem box27873_2_gram22_right_eq : splitChild? row27873Orientation.signs box27873_2_gram22_run0 0 0 1 7 (-108389738647511) true = box27873_2_gram22_right := by decide +kernel

private def box27873_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_2_gram22_left.bind (run row27873Orientation.signs 5 0xa2313210218771848174))).map Grid.toRows)
private def box27873_2_gram23_run0 : Option (Grid 12) := box27873_2_gram23_run0Rows.map Grid.ofRows
private theorem box27873_2_gram23_run0_eq : (box27873_2_gram22_left.bind (run row27873Orientation.signs 5 0xa2313210218771848174)) = box27873_2_gram23_run0 := by decide +kernel

private theorem box27873_2_gram23_run : box27873_2_gram22_left.bind (run row27873Orientation.signs 5 0xa2313210218771848174) = box27873_2_gram23_run0 :=
  box27873_2_gram23_run0_eq

private def box27873_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_2_gram23_run0 0 0 3 4 (147900255652921) false).map Grid.toRows)
private def box27873_2_gram23_left : Option (Grid 12) := box27873_2_gram23_leftRows.map Grid.ofRows
private theorem box27873_2_gram23_left_eq : splitChild? row27873Orientation.signs box27873_2_gram23_run0 0 0 3 4 (147900255652921) false = box27873_2_gram23_left := by decide +kernel

private def box27873_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_2_gram23_run0 0 0 3 4 (147900255652921) true).map Grid.toRows)
private def box27873_2_gram23_right : Option (Grid 12) := box27873_2_gram23_rightRows.map Grid.ofRows
private theorem box27873_2_gram23_right_eq : splitChild? row27873Orientation.signs box27873_2_gram23_run0 0 0 3 4 (147900255652921) true = box27873_2_gram23_right := by decide +kernel

private def box27873_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_2_gram23_left.bind (run row27873Orientation.signs 14 0x913090a4a06260a1a2313210a394a194a09421739143904373414031))).map Grid.toRows)
private def box27873_2_gram24_run0 : Option (Grid 12) := box27873_2_gram24_run0Rows.map Grid.ofRows
private theorem box27873_2_gram24_run0_eq : (box27873_2_gram23_left.bind (run row27873Orientation.signs 14 0x913090a4a06260a1a2313210a394a194a09421739143904373414031)) = box27873_2_gram24_run0 := by decide +kernel

private theorem box27873_2_gram24_run : box27873_2_gram23_left.bind (run row27873Orientation.signs 14 0x913090a4a06260a1a2313210a394a194a09421739143904373414031) = box27873_2_gram24_run0 :=
  box27873_2_gram24_run0_eq

def box27873_2_gram24 : Tree 12 := .close 14 0x913090a4a06260a1a2313210a394a194a09421739143904373414031
private theorem box27873_2_gram24_checked : box27873_2_gram24.checkToFrom row27873Orientation.signs (fun _ => false) box27873_2_gram23_left = true :=
  Tree.checkToFrom_close_eq box27873_2_gram24_run (by decide +kernel)

private def box27873_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_2_gram23_right.bind (run row27873Orientation.signs 12 0xa06260a1a194a094a273a7919140a3949143904373414031))).map Grid.toRows)
private def box27873_2_gram25_run0 : Option (Grid 12) := box27873_2_gram25_run0Rows.map Grid.ofRows
private theorem box27873_2_gram25_run0_eq : (box27873_2_gram23_right.bind (run row27873Orientation.signs 12 0xa06260a1a194a094a273a7919140a3949143904373414031)) = box27873_2_gram25_run0 := by decide +kernel

private theorem box27873_2_gram25_run : box27873_2_gram23_right.bind (run row27873Orientation.signs 12 0xa06260a1a194a094a273a7919140a3949143904373414031) = box27873_2_gram25_run0 :=
  box27873_2_gram25_run0_eq

private def box27873_2_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_2_gram25_run0 0 0 1 7 (-121552407270144) false).map Grid.toRows)
private def box27873_2_gram25_left : Option (Grid 12) := box27873_2_gram25_leftRows.map Grid.ofRows
private theorem box27873_2_gram25_left_eq : splitChild? row27873Orientation.signs box27873_2_gram25_run0 0 0 1 7 (-121552407270144) false = box27873_2_gram25_left := by decide +kernel

private def box27873_2_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_2_gram25_run0 0 0 1 7 (-121552407270144) true).map Grid.toRows)
private def box27873_2_gram25_right : Option (Grid 12) := box27873_2_gram25_rightRows.map Grid.ofRows
private theorem box27873_2_gram25_right_eq : splitChild? row27873Orientation.signs box27873_2_gram25_run0 0 0 1 7 (-121552407270144) true = box27873_2_gram25_right := by decide +kernel

private def box27873_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_2_gram25_left.bind (run row27873Orientation.signs 12 0xa0727041a231a7403210218771848174a791847132717041))).map Grid.toRows)
private def box27873_2_gram26_run0 : Option (Grid 12) := box27873_2_gram26_run0Rows.map Grid.ofRows
private theorem box27873_2_gram26_run0_eq : (box27873_2_gram25_left.bind (run row27873Orientation.signs 12 0xa0727041a231a7403210218771848174a791847132717041)) = box27873_2_gram26_run0 := by decide +kernel

private theorem box27873_2_gram26_run : box27873_2_gram25_left.bind (run row27873Orientation.signs 12 0xa0727041a231a7403210218771848174a791847132717041) = box27873_2_gram26_run0 :=
  box27873_2_gram26_run0_eq

def box27873_2_gram26 : Tree 12 := .close 12 0xa0727041a231a7403210218771848174a791847132717041
private theorem box27873_2_gram26_checked : box27873_2_gram26.checkToFrom row27873Orientation.signs (fun _ => false) box27873_2_gram25_left = true :=
  Tree.checkToFrom_close_eq box27873_2_gram26_run (by decide +kernel)

private def box27873_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_2_gram25_right.bind (run row27873Orientation.signs 3 0xa072a7917041))).map Grid.toRows)
private def box27873_2_gram27_run0 : Option (Grid 12) := box27873_2_gram27_run0Rows.map Grid.ofRows
private theorem box27873_2_gram27_run0_eq : (box27873_2_gram25_right.bind (run row27873Orientation.signs 3 0xa072a7917041)) = box27873_2_gram27_run0 := by decide +kernel

private theorem box27873_2_gram27_run : box27873_2_gram25_right.bind (run row27873Orientation.signs 3 0xa072a7917041) = box27873_2_gram27_run0 :=
  box27873_2_gram27_run0_eq

def box27873_2_gram27 : Tree 12 := .close 3 0xa072a7917041
private theorem box27873_2_gram27_checked : box27873_2_gram27.checkToFrom row27873Orientation.signs (fun _ => false) box27873_2_gram25_right = true :=
  Tree.checkToFrom_close_eq box27873_2_gram27_run (by decide +kernel)

def box27873_2_gram25 : Tree 12 := .split 12 0xa06260a1a194a094a273a7919140a3949143904373414031 1 7 (-121552407270144) box27873_2_gram26 box27873_2_gram27
private theorem box27873_2_gram25_checked : box27873_2_gram25.checkToFrom row27873Orientation.signs (fun _ => false) box27873_2_gram23_right = true :=
  Tree.checkToFrom_split_eq box27873_2_gram25_run box27873_2_gram25_left_eq box27873_2_gram25_right_eq box27873_2_gram26_checked box27873_2_gram27_checked

def box27873_2_gram23 : Tree 12 := .split 5 0xa2313210218771848174 3 4 (147900255652921) box27873_2_gram24 box27873_2_gram25
private theorem box27873_2_gram23_checked : box27873_2_gram23.checkToFrom row27873Orientation.signs (fun _ => false) box27873_2_gram22_left = true :=
  Tree.checkToFrom_split_eq box27873_2_gram23_run box27873_2_gram23_left_eq box27873_2_gram23_right_eq box27873_2_gram24_checked box27873_2_gram25_checked

private theorem box27873_2_gram28_run : box27873_2_gram22_right.bind (run row27873Orientation.signs 0 0x0) = box27873_2_gram22_right :=
  run_from_zero row27873Orientation.signs 0 box27873_2_gram22_right

private def box27873_2_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_2_gram22_right 0 0 3 4 (147900255652921) false).map Grid.toRows)
private def box27873_2_gram28_left : Option (Grid 12) := box27873_2_gram28_leftRows.map Grid.ofRows
private theorem box27873_2_gram28_left_eq : splitChild? row27873Orientation.signs box27873_2_gram22_right 0 0 3 4 (147900255652921) false = box27873_2_gram28_left := by decide +kernel

private def box27873_2_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_2_gram22_right 0 0 3 4 (147900255652921) true).map Grid.toRows)
private def box27873_2_gram28_right : Option (Grid 12) := box27873_2_gram28_rightRows.map Grid.ofRows
private theorem box27873_2_gram28_right_eq : splitChild? row27873Orientation.signs box27873_2_gram22_right 0 0 3 4 (147900255652921) true = box27873_2_gram28_right := by decide +kernel

private def box27873_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_2_gram28_left.bind (run row27873Orientation.signs 7 0x60a1a231a031a394a19491434031))).map Grid.toRows)
private def box27873_2_gram29_run0 : Option (Grid 12) := box27873_2_gram29_run0Rows.map Grid.ofRows
private theorem box27873_2_gram29_run0_eq : (box27873_2_gram28_left.bind (run row27873Orientation.signs 7 0x60a1a231a031a394a19491434031)) = box27873_2_gram29_run0 := by decide +kernel

private theorem box27873_2_gram29_run : box27873_2_gram28_left.bind (run row27873Orientation.signs 7 0x60a1a231a031a394a19491434031) = box27873_2_gram29_run0 :=
  box27873_2_gram29_run0_eq

private def box27873_2_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_2_gram29_run0 0 0 1 7 (-93779266744974) false).map Grid.toRows)
private def box27873_2_gram29_left : Option (Grid 12) := box27873_2_gram29_leftRows.map Grid.ofRows
private theorem box27873_2_gram29_left_eq : splitChild? row27873Orientation.signs box27873_2_gram29_run0 0 0 1 7 (-93779266744974) false = box27873_2_gram29_left := by decide +kernel

private def box27873_2_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_2_gram29_run0 0 0 1 7 (-93779266744974) true).map Grid.toRows)
private def box27873_2_gram29_right : Option (Grid 12) := box27873_2_gram29_rightRows.map Grid.ofRows
private theorem box27873_2_gram29_right_eq : splitChild? row27873Orientation.signs box27873_2_gram29_run0 0 0 1 7 (-93779266744974) true = box27873_2_gram29_right := by decide +kernel

private def box27873_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_2_gram29_left.bind (run row27873Orientation.signs 8 0x913090a4a062a273a2312173a7417341))).map Grid.toRows)
private def box27873_2_gram30_run0 : Option (Grid 12) := box27873_2_gram30_run0Rows.map Grid.ofRows
private theorem box27873_2_gram30_run0_eq : (box27873_2_gram29_left.bind (run row27873Orientation.signs 8 0x913090a4a062a273a2312173a7417341)) = box27873_2_gram30_run0 := by decide +kernel

private theorem box27873_2_gram30_run : box27873_2_gram29_left.bind (run row27873Orientation.signs 8 0x913090a4a062a273a2312173a7417341) = box27873_2_gram30_run0 :=
  box27873_2_gram30_run0_eq

def box27873_2_gram30 : Tree 12 := .close 8 0x913090a4a062a273a2312173a7417341
private theorem box27873_2_gram30_checked : box27873_2_gram30.checkToFrom row27873Orientation.signs (fun _ => false) box27873_2_gram29_left = true :=
  Tree.checkToFrom_close_eq box27873_2_gram30_run (by decide +kernel)

private def box27873_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_2_gram29_right.bind (run row27873Orientation.signs 3 0xa0727091a741))).map Grid.toRows)
private def box27873_2_gram31_run0 : Option (Grid 12) := box27873_2_gram31_run0Rows.map Grid.ofRows
private theorem box27873_2_gram31_run0_eq : (box27873_2_gram29_right.bind (run row27873Orientation.signs 3 0xa0727091a741)) = box27873_2_gram31_run0 := by decide +kernel

private theorem box27873_2_gram31_run : box27873_2_gram29_right.bind (run row27873Orientation.signs 3 0xa0727091a741) = box27873_2_gram31_run0 :=
  box27873_2_gram31_run0_eq

def box27873_2_gram31 : Tree 12 := .close 3 0xa0727091a741
private theorem box27873_2_gram31_checked : box27873_2_gram31.checkToFrom row27873Orientation.signs (fun _ => false) box27873_2_gram29_right = true :=
  Tree.checkToFrom_close_eq box27873_2_gram31_run (by decide +kernel)

def box27873_2_gram29 : Tree 12 := .split 7 0x60a1a231a031a394a19491434031 1 7 (-93779266744974) box27873_2_gram30 box27873_2_gram31
private theorem box27873_2_gram29_checked : box27873_2_gram29.checkToFrom row27873Orientation.signs (fun _ => false) box27873_2_gram28_left = true :=
  Tree.checkToFrom_split_eq box27873_2_gram29_run box27873_2_gram29_left_eq box27873_2_gram29_right_eq box27873_2_gram30_checked box27873_2_gram31_checked

private def box27873_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_2_gram28_right.bind (run row27873Orientation.signs 10 0xa072a7917041a2317031a0949143904373414031))).map Grid.toRows)
private def box27873_2_gram32_run0 : Option (Grid 12) := box27873_2_gram32_run0Rows.map Grid.ofRows
private theorem box27873_2_gram32_run0_eq : (box27873_2_gram28_right.bind (run row27873Orientation.signs 10 0xa072a7917041a2317031a0949143904373414031)) = box27873_2_gram32_run0 := by decide +kernel

private theorem box27873_2_gram32_run : box27873_2_gram28_right.bind (run row27873Orientation.signs 10 0xa072a7917041a2317031a0949143904373414031) = box27873_2_gram32_run0 :=
  box27873_2_gram32_run0_eq

def box27873_2_gram32 : Tree 12 := .close 10 0xa072a7917041a2317031a0949143904373414031
private theorem box27873_2_gram32_checked : box27873_2_gram32.checkToFrom row27873Orientation.signs (fun _ => false) box27873_2_gram28_right = true :=
  Tree.checkToFrom_close_eq box27873_2_gram32_run (by decide +kernel)

def box27873_2_gram28 : Tree 12 := .split 0 0x0 3 4 (147900255652921) box27873_2_gram29 box27873_2_gram32
private theorem box27873_2_gram28_checked : box27873_2_gram28.checkToFrom row27873Orientation.signs (fun _ => false) box27873_2_gram22_right = true :=
  Tree.checkToFrom_split_eq box27873_2_gram28_run box27873_2_gram28_left_eq box27873_2_gram28_right_eq box27873_2_gram29_checked box27873_2_gram32_checked

def box27873_2_gram22 : Tree 12 := .split 1 0xa394 1 7 (-108389738647511) box27873_2_gram23 box27873_2_gram28
private theorem box27873_2_gram22_checked : box27873_2_gram22.checkToFrom row27873Orientation.signs (fun _ => false) box27873_2_gram21_left = true :=
  Tree.checkToFrom_split_eq box27873_2_gram22_run box27873_2_gram22_left_eq box27873_2_gram22_right_eq box27873_2_gram23_checked box27873_2_gram28_checked

private def box27873_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_2_gram21_right.bind (run row27873Orientation.signs 3 0xa874a8438431))).map Grid.toRows)
private def box27873_2_gram33_run0 : Option (Grid 12) := box27873_2_gram33_run0Rows.map Grid.ofRows
private theorem box27873_2_gram33_run0_eq : (box27873_2_gram21_right.bind (run row27873Orientation.signs 3 0xa874a8438431)) = box27873_2_gram33_run0 := by decide +kernel

private theorem box27873_2_gram33_run : box27873_2_gram21_right.bind (run row27873Orientation.signs 3 0xa874a8438431) = box27873_2_gram33_run0 :=
  box27873_2_gram33_run0_eq

private def box27873_2_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_2_gram33_run0 0 0 1 7 (-106685250641957) false).map Grid.toRows)
private def box27873_2_gram33_left : Option (Grid 12) := box27873_2_gram33_leftRows.map Grid.ofRows
private theorem box27873_2_gram33_left_eq : splitChild? row27873Orientation.signs box27873_2_gram33_run0 0 0 1 7 (-106685250641957) false = box27873_2_gram33_left := by decide +kernel

private def box27873_2_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_2_gram33_run0 0 0 1 7 (-106685250641957) true).map Grid.toRows)
private def box27873_2_gram33_right : Option (Grid 12) := box27873_2_gram33_rightRows.map Grid.ofRows
private theorem box27873_2_gram33_right_eq : splitChild? row27873Orientation.signs box27873_2_gram33_run0 0 0 1 7 (-106685250641957) true = box27873_2_gram33_right := by decide +kernel

private def box27873_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_2_gram33_left.bind (run row27873Orientation.signs 18 0xa273321021733210a39471842173a7434381a28173418431321071848174217382717341))).map Grid.toRows)
private def box27873_2_gram34_run0 : Option (Grid 12) := box27873_2_gram34_run0Rows.map Grid.ofRows
private theorem box27873_2_gram34_run0_eq : (box27873_2_gram33_left.bind (run row27873Orientation.signs 18 0xa273321021733210a39471842173a7434381a28173418431321071848174217382717341)) = box27873_2_gram34_run0 := by decide +kernel

private theorem box27873_2_gram34_run : box27873_2_gram33_left.bind (run row27873Orientation.signs 18 0xa273321021733210a39471842173a7434381a28173418431321071848174217382717341) = box27873_2_gram34_run0 :=
  box27873_2_gram34_run0_eq

private def box27873_2_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_2_gram34_run0 0 0 3 4 (183252603641877) false).map Grid.toRows)
private def box27873_2_gram34_left : Option (Grid 12) := box27873_2_gram34_leftRows.map Grid.ofRows
private theorem box27873_2_gram34_left_eq : splitChild? row27873Orientation.signs box27873_2_gram34_run0 0 0 3 4 (183252603641877) false = box27873_2_gram34_left := by decide +kernel

private def box27873_2_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_2_gram34_run0 0 0 3 4 (183252603641877) true).map Grid.toRows)
private def box27873_2_gram34_right : Option (Grid 12) := box27873_2_gram34_rightRows.map Grid.ofRows
private theorem box27873_2_gram34_right_eq : splitChild? row27873Orientation.signs box27873_2_gram34_run0 0 0 3 4 (183252603641877) true = box27873_2_gram34_right := by decide +kernel

private def box27873_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_2_gram34_left.bind (run row27873Orientation.signs 5 0xa0949043a07270414031))).map Grid.toRows)
private def box27873_2_gram35_run0 : Option (Grid 12) := box27873_2_gram35_run0Rows.map Grid.ofRows
private theorem box27873_2_gram35_run0_eq : (box27873_2_gram34_left.bind (run row27873Orientation.signs 5 0xa0949043a07270414031)) = box27873_2_gram35_run0 := by decide +kernel

private theorem box27873_2_gram35_run : box27873_2_gram34_left.bind (run row27873Orientation.signs 5 0xa0949043a07270414031) = box27873_2_gram35_run0 :=
  box27873_2_gram35_run0_eq

def box27873_2_gram35 : Tree 12 := .close 5 0xa0949043a07270414031
private theorem box27873_2_gram35_checked : box27873_2_gram35.checkToFrom row27873Orientation.signs (fun _ => false) box27873_2_gram34_left = true :=
  Tree.checkToFrom_close_eq box27873_2_gram35_run (by decide +kernel)

private def box27873_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_2_gram34_right.bind (run row27873Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27873_2_gram36_run0 : Option (Grid 12) := box27873_2_gram36_run0Rows.map Grid.ofRows
private theorem box27873_2_gram36_run0_eq : (box27873_2_gram34_right.bind (run row27873Orientation.signs 1 0x7043)) = box27873_2_gram36_run0 := by decide +kernel

private theorem box27873_2_gram36_run : box27873_2_gram34_right.bind (run row27873Orientation.signs 1 0x7043) = box27873_2_gram36_run0 :=
  box27873_2_gram36_run0_eq

def box27873_2_gram36 : Tree 12 := .close 1 0x7043
private theorem box27873_2_gram36_checked : box27873_2_gram36.checkToFrom row27873Orientation.signs (fun _ => false) box27873_2_gram34_right = true :=
  Tree.checkToFrom_close_eq box27873_2_gram36_run (by decide +kernel)

def box27873_2_gram34 : Tree 12 := .split 18 0xa273321021733210a39471842173a7434381a28173418431321071848174217382717341 3 4 (183252603641877) box27873_2_gram35 box27873_2_gram36
private theorem box27873_2_gram34_checked : box27873_2_gram34.checkToFrom row27873Orientation.signs (fun _ => false) box27873_2_gram33_left = true :=
  Tree.checkToFrom_split_eq box27873_2_gram34_run box27873_2_gram34_left_eq box27873_2_gram34_right_eq box27873_2_gram35_checked box27873_2_gram36_checked

private def box27873_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_2_gram33_right.bind (run row27873Orientation.signs 9 0xa072a281a731a0317031a194917491737341))).map Grid.toRows)
private def box27873_2_gram37_run0 : Option (Grid 12) := box27873_2_gram37_run0Rows.map Grid.ofRows
private theorem box27873_2_gram37_run0_eq : (box27873_2_gram33_right.bind (run row27873Orientation.signs 9 0xa072a281a731a0317031a194917491737341)) = box27873_2_gram37_run0 := by decide +kernel

private theorem box27873_2_gram37_run : box27873_2_gram33_right.bind (run row27873Orientation.signs 9 0xa072a281a731a0317031a194917491737341) = box27873_2_gram37_run0 :=
  box27873_2_gram37_run0_eq

def box27873_2_gram37 : Tree 12 := .close 9 0xa072a281a731a0317031a194917491737341
private theorem box27873_2_gram37_checked : box27873_2_gram37.checkToFrom row27873Orientation.signs (fun _ => false) box27873_2_gram33_right = true :=
  Tree.checkToFrom_close_eq box27873_2_gram37_run (by decide +kernel)

def box27873_2_gram33 : Tree 12 := .split 3 0xa874a8438431 1 7 (-106685250641957) box27873_2_gram34 box27873_2_gram37
private theorem box27873_2_gram33_checked : box27873_2_gram33.checkToFrom row27873Orientation.signs (fun _ => false) box27873_2_gram21_right = true :=
  Tree.checkToFrom_split_eq box27873_2_gram33_run box27873_2_gram33_left_eq box27873_2_gram33_right_eq box27873_2_gram34_checked box27873_2_gram37_checked

def box27873_2_gram21 : Tree 12 := .split 0 0x0 3 4 (166898900721718) box27873_2_gram22 box27873_2_gram33
private theorem box27873_2_gram21_checked : box27873_2_gram21.checkToFrom row27873Orientation.signs (fun _ => false) box27873_2_gram20_left = true :=
  Tree.checkToFrom_split_eq box27873_2_gram21_run box27873_2_gram21_left_eq box27873_2_gram21_right_eq box27873_2_gram22_checked box27873_2_gram33_checked

private def box27873_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_2_gram20_right.bind (run row27873Orientation.signs 1 0x9174))).map Grid.toRows)
private def box27873_2_gram38_run0 : Option (Grid 12) := box27873_2_gram38_run0Rows.map Grid.ofRows
private theorem box27873_2_gram38_run0_eq : (box27873_2_gram20_right.bind (run row27873Orientation.signs 1 0x9174)) = box27873_2_gram38_run0 := by decide +kernel

private theorem box27873_2_gram38_run : box27873_2_gram20_right.bind (run row27873Orientation.signs 1 0x9174) = box27873_2_gram38_run0 :=
  box27873_2_gram38_run0_eq

private def box27873_2_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_2_gram38_run0 0 0 3 4 (166898900721718) false).map Grid.toRows)
private def box27873_2_gram38_left : Option (Grid 12) := box27873_2_gram38_leftRows.map Grid.ofRows
private theorem box27873_2_gram38_left_eq : splitChild? row27873Orientation.signs box27873_2_gram38_run0 0 0 3 4 (166898900721718) false = box27873_2_gram38_left := by decide +kernel

private def box27873_2_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_2_gram38_run0 0 0 3 4 (166898900721718) true).map Grid.toRows)
private def box27873_2_gram38_right : Option (Grid 12) := box27873_2_gram38_rightRows.map Grid.ofRows
private theorem box27873_2_gram38_right_eq : splitChild? row27873Orientation.signs box27873_2_gram38_run0 0 0 3 4 (166898900721718) true = box27873_2_gram38_right := by decide +kernel

private def box27873_2_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_2_gram38_left.bind (run row27873Orientation.signs 16 0xa072709197a490a47094a0727091a741a231a0319031a394a194719491434031))).map Grid.toRows)
private def box27873_2_gram39_run0 : Option (Grid 12) := box27873_2_gram39_run0Rows.map Grid.ofRows
private theorem box27873_2_gram39_run0_eq : (box27873_2_gram38_left.bind (run row27873Orientation.signs 16 0xa072709197a490a47094a0727091a741a231a0319031a394a194719491434031)) = box27873_2_gram39_run0 := by decide +kernel

private theorem box27873_2_gram39_run : box27873_2_gram38_left.bind (run row27873Orientation.signs 16 0xa072709197a490a47094a0727091a741a231a0319031a394a194719491434031) = box27873_2_gram39_run0 :=
  box27873_2_gram39_run0_eq

def box27873_2_gram39 : Tree 12 := .close 16 0xa072709197a490a47094a0727091a741a231a0319031a394a194719491434031
private theorem box27873_2_gram39_checked : box27873_2_gram39.checkToFrom row27873Orientation.signs (fun _ => false) box27873_2_gram38_left = true :=
  Tree.checkToFrom_close_eq box27873_2_gram39_run (by decide +kernel)

private def box27873_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_2_gram38_right.bind (run row27873Orientation.signs 2 0x41939143))).map Grid.toRows)
private def box27873_2_gram40_run0 : Option (Grid 12) := box27873_2_gram40_run0Rows.map Grid.ofRows
private theorem box27873_2_gram40_run0_eq : (box27873_2_gram38_right.bind (run row27873Orientation.signs 2 0x41939143)) = box27873_2_gram40_run0 := by decide +kernel

private theorem box27873_2_gram40_run : box27873_2_gram38_right.bind (run row27873Orientation.signs 2 0x41939143) = box27873_2_gram40_run0 :=
  box27873_2_gram40_run0_eq

def box27873_2_gram40 : Tree 12 := .close 2 0x41939143
private theorem box27873_2_gram40_checked : box27873_2_gram40.checkToFrom row27873Orientation.signs (fun _ => false) box27873_2_gram38_right = true :=
  Tree.checkToFrom_close_eq box27873_2_gram40_run (by decide +kernel)

def box27873_2_gram38 : Tree 12 := .split 1 0x9174 3 4 (166898900721718) box27873_2_gram39 box27873_2_gram40
private theorem box27873_2_gram38_checked : box27873_2_gram38.checkToFrom row27873Orientation.signs (fun _ => false) box27873_2_gram20_right = true :=
  Tree.checkToFrom_split_eq box27873_2_gram38_run box27873_2_gram38_left_eq box27873_2_gram38_right_eq box27873_2_gram39_checked box27873_2_gram40_checked

def box27873_2_gram20 : Tree 12 := .split 2 0x70944031 1 7 (-79168794842436) box27873_2_gram21 box27873_2_gram38
private theorem box27873_2_gram20_checked : box27873_2_gram20.checkToFrom row27873Orientation.signs (fun _ => false) box27873_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27873_2_gram20_run box27873_2_gram20_left_eq box27873_2_gram20_right_eq box27873_2_gram21_checked box27873_2_gram38_checked

def box27873_2_gram0 : Tree 12 := .split 15 0x21303210b18484b121303210b1842130321084b77094b781a04121303210 3 4 (128901610584125) box27873_2_gram1 box27873_2_gram20
private theorem box27873_2_gram0_checked : box27873_2_gram0.checkToFrom row27873Orientation.signs (fun _ => false) box27873_2_start = true :=
  Tree.checkToFrom_split_eq box27873_2_gram0_run box27873_2_gram0_left_eq box27873_2_gram0_right_eq box27873_2_gram1_checked box27873_2_gram20_checked

def box27873_2 : CoherenceTree 12 := .box box27873_2_gram0

theorem box27873_2_checked : box27873_2.withAngles row27873Pattern row27873Orientation.signs row27873Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27873Pattern) (s := row27873Orientation.signs) (cuts := row27873Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27873_2_gram0)
    box27873_2_start_eq box27873_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
