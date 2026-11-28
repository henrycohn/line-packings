module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27873Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27873Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27873 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27873_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27873Pattern row27873Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box27873_13_start : Option (Grid 12) := box27873_13_startRows.map Grid.ofRows
private theorem box27873_13_start_eq : (some (angleStart row27873Pattern row27873Cuts (208590549928640, 208959985835573))) = box27873_13_start := by decide +kernel

private def box27873_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_13_start.bind (run row27873Orientation.signs 26 0x3210b384b1847184a87484b154b1438143512130321081b4b18484b154b1b48121303210b18484b121303210b184a04121303210))).map Grid.toRows)
private def box27873_13_gram0_run0 : Option (Grid 12) := box27873_13_gram0_run0Rows.map Grid.ofRows
private theorem box27873_13_gram0_run0_eq : (box27873_13_start.bind (run row27873Orientation.signs 26 0x3210b384b1847184a87484b154b1438143512130321081b4b18484b154b1b48121303210b18484b121303210b184a04121303210)) = box27873_13_gram0_run0 := by decide +kernel

private theorem box27873_13_gram0_run : box27873_13_start.bind (run row27873Orientation.signs 26 0x3210b384b1847184a87484b154b1438143512130321081b4b18484b154b1b48121303210b18484b121303210b184a04121303210) = box27873_13_gram0_run0 :=
  box27873_13_gram0_run0_eq

private def box27873_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_13_gram0_run0 0 0 3 4 (134297093670458) false).map Grid.toRows)
private def box27873_13_gram0_left : Option (Grid 12) := box27873_13_gram0_leftRows.map Grid.ofRows
private theorem box27873_13_gram0_left_eq : splitChild? row27873Orientation.signs box27873_13_gram0_run0 0 0 3 4 (134297093670458) false = box27873_13_gram0_left := by decide +kernel

private def box27873_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_13_gram0_run0 0 0 3 4 (134297093670458) true).map Grid.toRows)
private def box27873_13_gram0_right : Option (Grid 12) := box27873_13_gram0_rightRows.map Grid.ofRows
private theorem box27873_13_gram0_right_eq : splitChild? row27873Orientation.signs box27873_13_gram0_run0 0 0 3 4 (134297093670458) true = box27873_13_gram0_right := by decide +kernel

private def box27873_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_13_gram0_left.bind (run row27873Orientation.signs 4 0x5043b341b0415431))).map Grid.toRows)
private def box27873_13_gram1_run0 : Option (Grid 12) := box27873_13_gram1_run0Rows.map Grid.ofRows
private theorem box27873_13_gram1_run0_eq : (box27873_13_gram0_left.bind (run row27873Orientation.signs 4 0x5043b341b0415431)) = box27873_13_gram1_run0 := by decide +kernel

private theorem box27873_13_gram1_run : box27873_13_gram0_left.bind (run row27873Orientation.signs 4 0x5043b341b0415431) = box27873_13_gram1_run0 :=
  box27873_13_gram1_run0_eq

private def box27873_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_13_gram1_run0 0 0 1 7 (-88556500583527) false).map Grid.toRows)
private def box27873_13_gram1_left : Option (Grid 12) := box27873_13_gram1_leftRows.map Grid.ofRows
private theorem box27873_13_gram1_left_eq : splitChild? row27873Orientation.signs box27873_13_gram1_run0 0 0 1 7 (-88556500583527) false = box27873_13_gram1_left := by decide +kernel

private def box27873_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_13_gram1_run0 0 0 1 7 (-88556500583527) true).map Grid.toRows)
private def box27873_13_gram1_right : Option (Grid 12) := box27873_13_gram1_rightRows.map Grid.ofRows
private theorem box27873_13_gram1_right_eq : splitChild? row27873Orientation.signs box27873_13_gram1_run0 0 0 1 7 (-88556500583527) true = box27873_13_gram1_right := by decide +kernel

private theorem box27873_13_gram2_run : box27873_13_gram1_left.bind (run row27873Orientation.signs 0 0x0) = box27873_13_gram1_left :=
  run_from_zero row27873Orientation.signs 0 box27873_13_gram1_left

private def box27873_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_13_gram1_left 0 0 3 4 (104668636587947) false).map Grid.toRows)
private def box27873_13_gram2_left : Option (Grid 12) := box27873_13_gram2_leftRows.map Grid.ofRows
private theorem box27873_13_gram2_left_eq : splitChild? row27873Orientation.signs box27873_13_gram1_left 0 0 3 4 (104668636587947) false = box27873_13_gram2_left := by decide +kernel

private def box27873_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_13_gram1_left 0 0 3 4 (104668636587947) true).map Grid.toRows)
private def box27873_13_gram2_right : Option (Grid 12) := box27873_13_gram2_rightRows.map Grid.ofRows
private theorem box27873_13_gram2_right_eq : splitChild? row27873Orientation.signs box27873_13_gram1_left 0 0 3 4 (104668636587947) true = box27873_13_gram2_right := by decide +kernel

private def box27873_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_13_gram2_left.bind (run row27873Orientation.signs 32 0xa062a231a031321060ba2187b065a065a594a394a194a094608481939153ba439843a54395439143b0438043b34150314031b4a986b564b5439585b4b394a394b65498b35493ba43b34153415431))).map Grid.toRows)
private def box27873_13_gram3_run0 : Option (Grid 12) := box27873_13_gram3_run0Rows.map Grid.ofRows
private theorem box27873_13_gram3_run0_eq : (box27873_13_gram2_left.bind (run row27873Orientation.signs 32 0xa062a231a031321060ba2187b065a065a594a394a194a094608481939153ba439843a54395439143b0438043b34150314031b4a986b564b5439585b4b394a394b65498b35493ba43b34153415431)) = box27873_13_gram3_run0 := by decide +kernel

private def box27873_13_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_13_gram3_run0.bind (run row27873Orientation.signs 7 0xa062a231a031321060ba2187b065))).map Grid.toRows)
private def box27873_13_gram3_run32 : Option (Grid 12) := box27873_13_gram3_run32Rows.map Grid.ofRows
private theorem box27873_13_gram3_run32_eq : (box27873_13_gram3_run0.bind (run row27873Orientation.signs 7 0xa062a231a031321060ba2187b065)) = box27873_13_gram3_run32 := by decide +kernel

private theorem box27873_13_gram3_run : box27873_13_gram2_left.bind (run row27873Orientation.signs 39 0xa062a231a031321060ba2187b065a065a594a394a194a094608481939153ba439843a54395439143b0438043b34150314031b4a986b564b5439585b4b394a394b65498b35493ba43b34153415431) = box27873_13_gram3_run32 :=
  run_from_eq row27873Orientation.signs 32 7 0xa062a231a031321060ba2187b065a065a594a394a194a094608481939153ba439843a54395439143b0438043b34150314031b4a986b564b5439585b4b394a394b65498b35493ba43b34153415431 box27873_13_gram3_run0_eq (box27873_13_gram3_run32_eq)

def box27873_13_gram3 : Tree 12 := .close 39 0xa062a231a031321060ba2187b065a065a594a394a194a094608481939153ba439843a54395439143b0438043b34150314031b4a986b564b5439585b4b394a394b65498b35493ba43b34153415431
private theorem box27873_13_gram3_checked : box27873_13_gram3.checkToFrom row27873Orientation.signs (fun _ => false) box27873_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box27873_13_gram3_run (by decide +kernel)

private def box27873_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_13_gram2_right.bind (run row27873Orientation.signs 5 0x6140a394a19491434031))).map Grid.toRows)
private def box27873_13_gram4_run0 : Option (Grid 12) := box27873_13_gram4_run0Rows.map Grid.ofRows
private theorem box27873_13_gram4_run0_eq : (box27873_13_gram2_right.bind (run row27873Orientation.signs 5 0x6140a394a19491434031)) = box27873_13_gram4_run0 := by decide +kernel

private theorem box27873_13_gram4_run : box27873_13_gram2_right.bind (run row27873Orientation.signs 5 0x6140a394a19491434031) = box27873_13_gram4_run0 :=
  box27873_13_gram4_run0_eq

private def box27873_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_13_gram4_run0 0 0 1 7 (-108002701225349) false).map Grid.toRows)
private def box27873_13_gram4_left : Option (Grid 12) := box27873_13_gram4_leftRows.map Grid.ofRows
private theorem box27873_13_gram4_left_eq : splitChild? row27873Orientation.signs box27873_13_gram4_run0 0 0 1 7 (-108002701225349) false = box27873_13_gram4_left := by decide +kernel

private def box27873_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_13_gram4_run0 0 0 1 7 (-108002701225349) true).map Grid.toRows)
private def box27873_13_gram4_right : Option (Grid 12) := box27873_13_gram4_rightRows.map Grid.ofRows
private theorem box27873_13_gram4_right_eq : splitChild? row27873Orientation.signs box27873_13_gram4_run0 0 0 1 7 (-108002701225349) true = box27873_13_gram4_right := by decide +kernel

private def box27873_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_13_gram4_left.bind (run row27873Orientation.signs 15 0x431040a990a4a062a23160212130321032a1213032102187817432717341))).map Grid.toRows)
private def box27873_13_gram5_run0 : Option (Grid 12) := box27873_13_gram5_run0Rows.map Grid.ofRows
private theorem box27873_13_gram5_run0_eq : (box27873_13_gram4_left.bind (run row27873Orientation.signs 15 0x431040a990a4a062a23160212130321032a1213032102187817432717341)) = box27873_13_gram5_run0 := by decide +kernel

private theorem box27873_13_gram5_run : box27873_13_gram4_left.bind (run row27873Orientation.signs 15 0x431040a990a4a062a23160212130321032a1213032102187817432717341) = box27873_13_gram5_run0 :=
  box27873_13_gram5_run0_eq

def box27873_13_gram5 : Tree 12 := .close 15 0x431040a990a4a062a23160212130321032a1213032102187817432717341
private theorem box27873_13_gram5_checked : box27873_13_gram5.checkToFrom row27873Orientation.signs (fun _ => false) box27873_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box27873_13_gram5_run (by decide +kernel)

private theorem box27873_13_gram6_run : box27873_13_gram4_right.bind (run row27873Orientation.signs 0 0x0) = box27873_13_gram4_right :=
  run_from_zero row27873Orientation.signs 0 box27873_13_gram4_right

private def box27873_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_13_gram4_right 0 0 3 4 (119482865129202) false).map Grid.toRows)
private def box27873_13_gram6_left : Option (Grid 12) := box27873_13_gram6_leftRows.map Grid.ofRows
private theorem box27873_13_gram6_left_eq : splitChild? row27873Orientation.signs box27873_13_gram4_right 0 0 3 4 (119482865129202) false = box27873_13_gram6_left := by decide +kernel

private def box27873_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_13_gram4_right 0 0 3 4 (119482865129202) true).map Grid.toRows)
private def box27873_13_gram6_right : Option (Grid 12) := box27873_13_gram6_rightRows.map Grid.ofRows
private theorem box27873_13_gram6_right_eq : splitChild? row27873Orientation.signs box27873_13_gram4_right 0 0 3 4 (119482865129202) true = box27873_13_gram6_right := by decide +kernel

private def box27873_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_13_gram6_left.bind (run row27873Orientation.signs 17 0x431040a990a4a06260a1a231a03121303210a394a194217391439043327173414031))).map Grid.toRows)
private def box27873_13_gram7_run0 : Option (Grid 12) := box27873_13_gram7_run0Rows.map Grid.ofRows
private theorem box27873_13_gram7_run0_eq : (box27873_13_gram6_left.bind (run row27873Orientation.signs 17 0x431040a990a4a06260a1a231a03121303210a394a194217391439043327173414031)) = box27873_13_gram7_run0 := by decide +kernel

private theorem box27873_13_gram7_run : box27873_13_gram6_left.bind (run row27873Orientation.signs 17 0x431040a990a4a06260a1a231a03121303210a394a194217391439043327173414031) = box27873_13_gram7_run0 :=
  box27873_13_gram7_run0_eq

def box27873_13_gram7 : Tree 12 := .close 17 0x431040a990a4a06260a1a231a03121303210a394a194217391439043327173414031
private theorem box27873_13_gram7_checked : box27873_13_gram7.checkToFrom row27873Orientation.signs (fun _ => false) box27873_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box27873_13_gram7_run (by decide +kernel)

private def box27873_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_13_gram6_right.bind (run row27873Orientation.signs 9 0x217360a1a0313210a394a194217391437341))).map Grid.toRows)
private def box27873_13_gram8_run0 : Option (Grid 12) := box27873_13_gram8_run0Rows.map Grid.ofRows
private theorem box27873_13_gram8_run0_eq : (box27873_13_gram6_right.bind (run row27873Orientation.signs 9 0x217360a1a0313210a394a194217391437341)) = box27873_13_gram8_run0 := by decide +kernel

private theorem box27873_13_gram8_run : box27873_13_gram6_right.bind (run row27873Orientation.signs 9 0x217360a1a0313210a394a194217391437341) = box27873_13_gram8_run0 :=
  box27873_13_gram8_run0_eq

private def box27873_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_13_gram8_run0 0 0 1 7 (-98279600904438) false).map Grid.toRows)
private def box27873_13_gram8_left : Option (Grid 12) := box27873_13_gram8_leftRows.map Grid.ofRows
private theorem box27873_13_gram8_left_eq : splitChild? row27873Orientation.signs box27873_13_gram8_run0 0 0 1 7 (-98279600904438) false = box27873_13_gram8_left := by decide +kernel

private def box27873_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_13_gram8_run0 0 0 1 7 (-98279600904438) true).map Grid.toRows)
private def box27873_13_gram8_right : Option (Grid 12) := box27873_13_gram8_rightRows.map Grid.ofRows
private theorem box27873_13_gram8_right_eq : splitChild? row27873Orientation.signs box27873_13_gram8_run0 0 0 1 7 (-98279600904438) true = box27873_13_gram8_right := by decide +kernel

private def box27873_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_13_gram8_left.bind (run row27873Orientation.signs 11 0xa065a54360a2a062a231213032102173327173413210))).map Grid.toRows)
private def box27873_13_gram9_run0 : Option (Grid 12) := box27873_13_gram9_run0Rows.map Grid.ofRows
private theorem box27873_13_gram9_run0_eq : (box27873_13_gram8_left.bind (run row27873Orientation.signs 11 0xa065a54360a2a062a231213032102173327173413210)) = box27873_13_gram9_run0 := by decide +kernel

private theorem box27873_13_gram9_run : box27873_13_gram8_left.bind (run row27873Orientation.signs 11 0xa065a54360a2a062a231213032102173327173413210) = box27873_13_gram9_run0 :=
  box27873_13_gram9_run0_eq

def box27873_13_gram9 : Tree 12 := .close 11 0xa065a54360a2a062a231213032102173327173413210
private theorem box27873_13_gram9_checked : box27873_13_gram9.checkToFrom row27873Orientation.signs (fun _ => false) box27873_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box27873_13_gram9_run (by decide +kernel)

private def box27873_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_13_gram8_right.bind (run row27873Orientation.signs 11 0xa721a23021303210a06232a1a23121303271a7417341))).map Grid.toRows)
private def box27873_13_gram10_run0 : Option (Grid 12) := box27873_13_gram10_run0Rows.map Grid.ofRows
private theorem box27873_13_gram10_run0_eq : (box27873_13_gram8_right.bind (run row27873Orientation.signs 11 0xa721a23021303210a06232a1a23121303271a7417341)) = box27873_13_gram10_run0 := by decide +kernel

private theorem box27873_13_gram10_run : box27873_13_gram8_right.bind (run row27873Orientation.signs 11 0xa721a23021303210a06232a1a23121303271a7417341) = box27873_13_gram10_run0 :=
  box27873_13_gram10_run0_eq

def box27873_13_gram10 : Tree 12 := .close 11 0xa721a23021303210a06232a1a23121303271a7417341
private theorem box27873_13_gram10_checked : box27873_13_gram10.checkToFrom row27873Orientation.signs (fun _ => false) box27873_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box27873_13_gram10_run (by decide +kernel)

def box27873_13_gram8 : Tree 12 := .split 9 0x217360a1a0313210a394a194217391437341 1 7 (-98279600904438) box27873_13_gram9 box27873_13_gram10
private theorem box27873_13_gram8_checked : box27873_13_gram8.checkToFrom row27873Orientation.signs (fun _ => false) box27873_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box27873_13_gram8_run box27873_13_gram8_left_eq box27873_13_gram8_right_eq box27873_13_gram9_checked box27873_13_gram10_checked

def box27873_13_gram6 : Tree 12 := .split 0 0x0 3 4 (119482865129202) box27873_13_gram7 box27873_13_gram8
private theorem box27873_13_gram6_checked : box27873_13_gram6.checkToFrom row27873Orientation.signs (fun _ => false) box27873_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box27873_13_gram6_run box27873_13_gram6_left_eq box27873_13_gram6_right_eq box27873_13_gram7_checked box27873_13_gram8_checked

def box27873_13_gram4 : Tree 12 := .split 5 0x6140a394a19491434031 1 7 (-108002701225349) box27873_13_gram5 box27873_13_gram6
private theorem box27873_13_gram4_checked : box27873_13_gram4.checkToFrom row27873Orientation.signs (fun _ => false) box27873_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box27873_13_gram4_run box27873_13_gram4_left_eq box27873_13_gram4_right_eq box27873_13_gram5_checked box27873_13_gram6_checked

def box27873_13_gram2 : Tree 12 := .split 0 0x0 3 4 (104668636587947) box27873_13_gram3 box27873_13_gram4
private theorem box27873_13_gram2_checked : box27873_13_gram2.checkToFrom row27873Orientation.signs (fun _ => false) box27873_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box27873_13_gram2_run box27873_13_gram2_left_eq box27873_13_gram2_right_eq box27873_13_gram3_checked box27873_13_gram4_checked

private def box27873_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_13_gram1_right.bind (run row27873Orientation.signs 1 0xb741))).map Grid.toRows)
private def box27873_13_gram11_run0 : Option (Grid 12) := box27873_13_gram11_run0Rows.map Grid.ofRows
private theorem box27873_13_gram11_run0_eq : (box27873_13_gram1_right.bind (run row27873Orientation.signs 1 0xb741)) = box27873_13_gram11_run0 := by decide +kernel

private theorem box27873_13_gram11_run : box27873_13_gram1_right.bind (run row27873Orientation.signs 1 0xb741) = box27873_13_gram11_run0 :=
  box27873_13_gram11_run0_eq

private def box27873_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_13_gram11_run0 0 0 3 4 (104668636587947) false).map Grid.toRows)
private def box27873_13_gram11_left : Option (Grid 12) := box27873_13_gram11_leftRows.map Grid.ofRows
private theorem box27873_13_gram11_left_eq : splitChild? row27873Orientation.signs box27873_13_gram11_run0 0 0 3 4 (104668636587947) false = box27873_13_gram11_left := by decide +kernel

private def box27873_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_13_gram11_run0 0 0 3 4 (104668636587947) true).map Grid.toRows)
private def box27873_13_gram11_right : Option (Grid 12) := box27873_13_gram11_rightRows.map Grid.ofRows
private theorem box27873_13_gram11_right_eq : splitChild? row27873Orientation.signs box27873_13_gram11_run0 0 0 3 4 (104668636587947) true = box27873_13_gram11_right := by decide +kernel

private def box27873_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_13_gram11_left.bind (run row27873Orientation.signs 32 0xa062a2312150521060ba52a6b065a065a394a0946084ba43a543b0438043b3415341a23150314031b4a986b564b5439585b4b394a394a194b65454939153ba439143b34153415431))).map Grid.toRows)
private def box27873_13_gram12_run0 : Option (Grid 12) := box27873_13_gram12_run0Rows.map Grid.ofRows
private theorem box27873_13_gram12_run0_eq : (box27873_13_gram11_left.bind (run row27873Orientation.signs 32 0xa062a2312150521060ba52a6b065a065a394a0946084ba43a543b0438043b3415341a23150314031b4a986b564b5439585b4b394a394a194b65454939153ba439143b34153415431)) = box27873_13_gram12_run0 := by decide +kernel

private def box27873_13_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_13_gram12_run0.bind (run row27873Orientation.signs 4 0xa062a23121505210))).map Grid.toRows)
private def box27873_13_gram12_run32 : Option (Grid 12) := box27873_13_gram12_run32Rows.map Grid.ofRows
private theorem box27873_13_gram12_run32_eq : (box27873_13_gram12_run0.bind (run row27873Orientation.signs 4 0xa062a23121505210)) = box27873_13_gram12_run32 := by decide +kernel

private theorem box27873_13_gram12_run : box27873_13_gram11_left.bind (run row27873Orientation.signs 36 0xa062a2312150521060ba52a6b065a065a394a0946084ba43a543b0438043b3415341a23150314031b4a986b564b5439585b4b394a394a194b65454939153ba439143b34153415431) = box27873_13_gram12_run32 :=
  run_from_eq row27873Orientation.signs 32 4 0xa062a2312150521060ba52a6b065a065a394a0946084ba43a543b0438043b3415341a23150314031b4a986b564b5439585b4b394a394a194b65454939153ba439143b34153415431 box27873_13_gram12_run0_eq (box27873_13_gram12_run32_eq)

def box27873_13_gram12 : Tree 12 := .close 36 0xa062a2312150521060ba52a6b065a065a394a0946084ba43a543b0438043b3415341a23150314031b4a986b564b5439585b4b394a394a194b65454939153ba439143b34153415431
private theorem box27873_13_gram12_checked : box27873_13_gram12.checkToFrom row27873Orientation.signs (fun _ => false) box27873_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box27873_13_gram12_run (by decide +kernel)

private def box27873_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_13_gram11_right.bind (run row27873Orientation.signs 19 0x75b471b470b4b78171b4b78171b4b78171b4b481819398b1a231a394a194b3849143b0434031))).map Grid.toRows)
private def box27873_13_gram13_run0 : Option (Grid 12) := box27873_13_gram13_run0Rows.map Grid.ofRows
private theorem box27873_13_gram13_run0_eq : (box27873_13_gram11_right.bind (run row27873Orientation.signs 19 0x75b471b470b4b78171b4b78171b4b78171b4b481819398b1a231a394a194b3849143b0434031)) = box27873_13_gram13_run0 := by decide +kernel

private theorem box27873_13_gram13_run : box27873_13_gram11_right.bind (run row27873Orientation.signs 19 0x75b471b470b4b78171b4b78171b4b78171b4b481819398b1a231a394a194b3849143b0434031) = box27873_13_gram13_run0 :=
  box27873_13_gram13_run0_eq

private def box27873_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_13_gram13_run0 0 0 1 7 (-69185355202700) false).map Grid.toRows)
private def box27873_13_gram13_left : Option (Grid 12) := box27873_13_gram13_leftRows.map Grid.ofRows
private theorem box27873_13_gram13_left_eq : splitChild? row27873Orientation.signs box27873_13_gram13_run0 0 0 1 7 (-69185355202700) false = box27873_13_gram13_left := by decide +kernel

private def box27873_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_13_gram13_run0 0 0 1 7 (-69185355202700) true).map Grid.toRows)
private def box27873_13_gram13_right : Option (Grid 12) := box27873_13_gram13_rightRows.map Grid.ofRows
private theorem box27873_13_gram13_right_eq : splitChild? row27873Orientation.signs box27873_13_gram13_run0 0 0 1 7 (-69185355202700) true = box27873_13_gram13_right := by decide +kernel

private def box27873_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_13_gram13_left.bind (run row27873Orientation.signs 4 0xb271b287b7818271))).map Grid.toRows)
private def box27873_13_gram14_run0 : Option (Grid 12) := box27873_13_gram14_run0Rows.map Grid.ofRows
private theorem box27873_13_gram14_run0_eq : (box27873_13_gram13_left.bind (run row27873Orientation.signs 4 0xb271b287b7818271)) = box27873_13_gram14_run0 := by decide +kernel

private theorem box27873_13_gram14_run : box27873_13_gram13_left.bind (run row27873Orientation.signs 4 0xb271b287b7818271) = box27873_13_gram14_run0 :=
  box27873_13_gram14_run0_eq

private def box27873_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_13_gram14_run0 0 0 3 4 (119482865129202) false).map Grid.toRows)
private def box27873_13_gram14_left : Option (Grid 12) := box27873_13_gram14_leftRows.map Grid.ofRows
private theorem box27873_13_gram14_left_eq : splitChild? row27873Orientation.signs box27873_13_gram14_run0 0 0 3 4 (119482865129202) false = box27873_13_gram14_left := by decide +kernel

private def box27873_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_13_gram14_run0 0 0 3 4 (119482865129202) true).map Grid.toRows)
private def box27873_13_gram14_right : Option (Grid 12) := box27873_13_gram14_rightRows.map Grid.ofRows
private theorem box27873_13_gram14_right_eq : splitChild? row27873Orientation.signs box27873_13_gram14_run0 0 0 3 4 (119482865129202) true = box27873_13_gram14_right := by decide +kernel

private def box27873_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_13_gram14_left.bind (run row27873Orientation.signs 32 0x10a3a0626052a23121b052a0b2a652a6ba94b273a253a062b781b481a23121b0321052a660b48193b273ba43a54398b1b781b481a531a231a031503121b064b5a394a194b084b6548193b27398439143b0438043b3417341534154314031))).map Grid.toRows)
private def box27873_13_gram15_run0 : Option (Grid 12) := box27873_13_gram15_run0Rows.map Grid.ofRows
private theorem box27873_13_gram15_run0_eq : (box27873_13_gram14_left.bind (run row27873Orientation.signs 32 0x10a3a0626052a23121b052a0b2a652a6ba94b273a253a062b781b481a23121b0321052a660b48193b273ba43a54398b1b781b481a531a231a031503121b064b5a394a194b084b6548193b27398439143b0438043b3417341534154314031)) = box27873_13_gram15_run0 := by decide +kernel

private def box27873_13_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_13_gram15_run0.bind (run row27873Orientation.signs 15 0x10a3a0626052a23121b052a0b2a652a6ba94b273a253a062b781b481a231))).map Grid.toRows)
private def box27873_13_gram15_run32 : Option (Grid 12) := box27873_13_gram15_run32Rows.map Grid.ofRows
private theorem box27873_13_gram15_run32_eq : (box27873_13_gram15_run0.bind (run row27873Orientation.signs 15 0x10a3a0626052a23121b052a0b2a652a6ba94b273a253a062b781b481a231)) = box27873_13_gram15_run32 := by decide +kernel

private theorem box27873_13_gram15_run : box27873_13_gram14_left.bind (run row27873Orientation.signs 47 0x10a3a0626052a23121b052a0b2a652a6ba94b273a253a062b781b481a23121b0321052a660b48193b273ba43a54398b1b781b481a531a231a031503121b064b5a394a194b084b6548193b27398439143b0438043b3417341534154314031) = box27873_13_gram15_run32 :=
  run_from_eq row27873Orientation.signs 32 15 0x10a3a0626052a23121b052a0b2a652a6ba94b273a253a062b781b481a23121b0321052a660b48193b273ba43a54398b1b781b481a531a231a031503121b064b5a394a194b084b6548193b27398439143b0438043b3417341534154314031 box27873_13_gram15_run0_eq (box27873_13_gram15_run32_eq)

def box27873_13_gram15 : Tree 12 := .close 47 0x10a3a0626052a23121b052a0b2a652a6ba94b273a253a062b781b481a23121b0321052a660b48193b273ba43a54398b1b781b481a531a231a031503121b064b5a394a194b084b6548193b27398439143b0438043b3417341534154314031
private theorem box27873_13_gram15_checked : box27873_13_gram15.checkToFrom row27873Orientation.signs (fun _ => false) box27873_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box27873_13_gram15_run (by decide +kernel)

private def box27873_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_13_gram14_right.bind (run row27873Orientation.signs 12 0xa072709190a4a0727091a741a231a031a394a19491434031))).map Grid.toRows)
private def box27873_13_gram16_run0 : Option (Grid 12) := box27873_13_gram16_run0Rows.map Grid.ofRows
private theorem box27873_13_gram16_run0_eq : (box27873_13_gram14_right.bind (run row27873Orientation.signs 12 0xa072709190a4a0727091a741a231a031a394a19491434031)) = box27873_13_gram16_run0 := by decide +kernel

private theorem box27873_13_gram16_run : box27873_13_gram14_right.bind (run row27873Orientation.signs 12 0xa072709190a4a0727091a741a231a031a394a19491434031) = box27873_13_gram16_run0 :=
  box27873_13_gram16_run0_eq

def box27873_13_gram16 : Tree 12 := .close 12 0xa072709190a4a0727091a741a231a031a394a19491434031
private theorem box27873_13_gram16_checked : box27873_13_gram16.checkToFrom row27873Orientation.signs (fun _ => false) box27873_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box27873_13_gram16_run (by decide +kernel)

def box27873_13_gram14 : Tree 12 := .split 4 0xb271b287b7818271 3 4 (119482865129202) box27873_13_gram15 box27873_13_gram16
private theorem box27873_13_gram14_checked : box27873_13_gram14.checkToFrom row27873Orientation.signs (fun _ => false) box27873_13_gram13_left = true :=
  Tree.checkToFrom_split_eq box27873_13_gram14_run box27873_13_gram14_left_eq box27873_13_gram14_right_eq box27873_13_gram15_checked box27873_13_gram16_checked

private def box27873_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_13_gram13_right.bind (run row27873Orientation.signs 7 0x431040a990a4a0727051a7417541))).map Grid.toRows)
private def box27873_13_gram17_run0 : Option (Grid 12) := box27873_13_gram17_run0Rows.map Grid.ofRows
private theorem box27873_13_gram17_run0_eq : (box27873_13_gram13_right.bind (run row27873Orientation.signs 7 0x431040a990a4a0727051a7417541)) = box27873_13_gram17_run0 := by decide +kernel

private theorem box27873_13_gram17_run : box27873_13_gram13_right.bind (run row27873Orientation.signs 7 0x431040a990a4a0727051a7417541) = box27873_13_gram17_run0 :=
  box27873_13_gram17_run0_eq

def box27873_13_gram17 : Tree 12 := .close 7 0x431040a990a4a0727051a7417541
private theorem box27873_13_gram17_checked : box27873_13_gram17.checkToFrom row27873Orientation.signs (fun _ => false) box27873_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box27873_13_gram17_run (by decide +kernel)

def box27873_13_gram13 : Tree 12 := .split 19 0x75b471b470b4b78171b4b78171b4b78171b4b481819398b1a231a394a194b3849143b0434031 1 7 (-69185355202700) box27873_13_gram14 box27873_13_gram17
private theorem box27873_13_gram13_checked : box27873_13_gram13.checkToFrom row27873Orientation.signs (fun _ => false) box27873_13_gram11_right = true :=
  Tree.checkToFrom_split_eq box27873_13_gram13_run box27873_13_gram13_left_eq box27873_13_gram13_right_eq box27873_13_gram14_checked box27873_13_gram17_checked

def box27873_13_gram11 : Tree 12 := .split 1 0xb741 3 4 (104668636587947) box27873_13_gram12 box27873_13_gram13
private theorem box27873_13_gram11_checked : box27873_13_gram11.checkToFrom row27873Orientation.signs (fun _ => false) box27873_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box27873_13_gram11_run box27873_13_gram11_left_eq box27873_13_gram11_right_eq box27873_13_gram12_checked box27873_13_gram13_checked

def box27873_13_gram1 : Tree 12 := .split 4 0x5043b341b0415431 1 7 (-88556500583527) box27873_13_gram2 box27873_13_gram11
private theorem box27873_13_gram1_checked : box27873_13_gram1.checkToFrom row27873Orientation.signs (fun _ => false) box27873_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box27873_13_gram1_run box27873_13_gram1_left_eq box27873_13_gram1_right_eq box27873_13_gram2_checked box27873_13_gram11_checked

private theorem box27873_13_gram18_run : box27873_13_gram0_right.bind (run row27873Orientation.signs 0 0x0) = box27873_13_gram0_right :=
  run_from_zero row27873Orientation.signs 0 box27873_13_gram0_right

private def box27873_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_13_gram0_right 0 0 1 7 (-88556500583527) false).map Grid.toRows)
private def box27873_13_gram18_left : Option (Grid 12) := box27873_13_gram18_leftRows.map Grid.ofRows
private theorem box27873_13_gram18_left_eq : splitChild? row27873Orientation.signs box27873_13_gram0_right 0 0 1 7 (-88556500583527) false = box27873_13_gram18_left := by decide +kernel

private def box27873_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_13_gram0_right 0 0 1 7 (-88556500583527) true).map Grid.toRows)
private def box27873_13_gram18_right : Option (Grid 12) := box27873_13_gram18_rightRows.map Grid.ofRows
private theorem box27873_13_gram18_right_eq : splitChild? row27873Orientation.signs box27873_13_gram0_right 0 0 1 7 (-88556500583527) true = box27873_13_gram18_right := by decide +kernel

private theorem box27873_13_gram19_run : box27873_13_gram18_left.bind (run row27873Orientation.signs 0 0x0) = box27873_13_gram18_left :=
  run_from_zero row27873Orientation.signs 0 box27873_13_gram18_left

private def box27873_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_13_gram18_left 0 0 3 4 (163925550752969) false).map Grid.toRows)
private def box27873_13_gram19_left : Option (Grid 12) := box27873_13_gram19_leftRows.map Grid.ofRows
private theorem box27873_13_gram19_left_eq : splitChild? row27873Orientation.signs box27873_13_gram18_left 0 0 3 4 (163925550752969) false = box27873_13_gram19_left := by decide +kernel

private def box27873_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_13_gram18_left 0 0 3 4 (163925550752969) true).map Grid.toRows)
private def box27873_13_gram19_right : Option (Grid 12) := box27873_13_gram19_rightRows.map Grid.ofRows
private theorem box27873_13_gram19_right_eq : splitChild? row27873Orientation.signs box27873_13_gram18_left 0 0 3 4 (163925550752969) true = box27873_13_gram19_right := by decide +kernel

private def box27873_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_13_gram19_left.bind (run row27873Orientation.signs 3 0xa394a1949143))).map Grid.toRows)
private def box27873_13_gram20_run0 : Option (Grid 12) := box27873_13_gram20_run0Rows.map Grid.ofRows
private theorem box27873_13_gram20_run0_eq : (box27873_13_gram19_left.bind (run row27873Orientation.signs 3 0xa394a1949143)) = box27873_13_gram20_run0 := by decide +kernel

private theorem box27873_13_gram20_run : box27873_13_gram19_left.bind (run row27873Orientation.signs 3 0xa394a1949143) = box27873_13_gram20_run0 :=
  box27873_13_gram20_run0_eq

private def box27873_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_13_gram20_run0 0 0 1 7 (-108002701225349) false).map Grid.toRows)
private def box27873_13_gram20_left : Option (Grid 12) := box27873_13_gram20_leftRows.map Grid.ofRows
private theorem box27873_13_gram20_left_eq : splitChild? row27873Orientation.signs box27873_13_gram20_run0 0 0 1 7 (-108002701225349) false = box27873_13_gram20_left := by decide +kernel

private def box27873_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_13_gram20_run0 0 0 1 7 (-108002701225349) true).map Grid.toRows)
private def box27873_13_gram20_right : Option (Grid 12) := box27873_13_gram20_rightRows.map Grid.ofRows
private theorem box27873_13_gram20_right_eq : splitChild? row27873Orientation.signs box27873_13_gram20_run0 0 0 1 7 (-108002701225349) true = box27873_13_gram20_right := by decide +kernel

private def box27873_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_13_gram20_left.bind (run row27873Orientation.signs 12 0xa062a231a03160212130321032a12130321032a121303271))).map Grid.toRows)
private def box27873_13_gram21_run0 : Option (Grid 12) := box27873_13_gram21_run0Rows.map Grid.ofRows
private theorem box27873_13_gram21_run0_eq : (box27873_13_gram20_left.bind (run row27873Orientation.signs 12 0xa062a231a03160212130321032a12130321032a121303271)) = box27873_13_gram21_run0 := by decide +kernel

private theorem box27873_13_gram21_run : box27873_13_gram20_left.bind (run row27873Orientation.signs 12 0xa062a231a03160212130321032a12130321032a121303271) = box27873_13_gram21_run0 :=
  box27873_13_gram21_run0_eq

def box27873_13_gram21 : Tree 12 := .close 12 0xa062a231a03160212130321032a12130321032a121303271
private theorem box27873_13_gram21_checked : box27873_13_gram21.checkToFrom row27873Orientation.signs (fun _ => false) box27873_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box27873_13_gram21_run (by decide +kernel)

private theorem box27873_13_gram22_run : box27873_13_gram20_right.bind (run row27873Orientation.signs 0 0x0) = box27873_13_gram20_right :=
  run_from_zero row27873Orientation.signs 0 box27873_13_gram20_right

private def box27873_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_13_gram20_right 0 0 3 4 (149111322211713) false).map Grid.toRows)
private def box27873_13_gram22_left : Option (Grid 12) := box27873_13_gram22_leftRows.map Grid.ofRows
private theorem box27873_13_gram22_left_eq : splitChild? row27873Orientation.signs box27873_13_gram20_right 0 0 3 4 (149111322211713) false = box27873_13_gram22_left := by decide +kernel

private def box27873_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_13_gram20_right 0 0 3 4 (149111322211713) true).map Grid.toRows)
private def box27873_13_gram22_right : Option (Grid 12) := box27873_13_gram22_rightRows.map Grid.ofRows
private theorem box27873_13_gram22_right_eq : splitChild? row27873Orientation.signs box27873_13_gram20_right 0 0 3 4 (149111322211713) true = box27873_13_gram22_right := by decide +kernel

private def box27873_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_13_gram22_left.bind (run row27873Orientation.signs 8 0xa231a031a394a1949143904373414031))).map Grid.toRows)
private def box27873_13_gram23_run0 : Option (Grid 12) := box27873_13_gram23_run0Rows.map Grid.ofRows
private theorem box27873_13_gram23_run0_eq : (box27873_13_gram22_left.bind (run row27873Orientation.signs 8 0xa231a031a394a1949143904373414031)) = box27873_13_gram23_run0 := by decide +kernel

private theorem box27873_13_gram23_run : box27873_13_gram22_left.bind (run row27873Orientation.signs 8 0xa231a031a394a1949143904373414031) = box27873_13_gram23_run0 :=
  box27873_13_gram23_run0_eq

private def box27873_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_13_gram23_run0 0 0 1 7 (-98279600904438) false).map Grid.toRows)
private def box27873_13_gram23_left : Option (Grid 12) := box27873_13_gram23_leftRows.map Grid.ofRows
private theorem box27873_13_gram23_left_eq : splitChild? row27873Orientation.signs box27873_13_gram23_run0 0 0 1 7 (-98279600904438) false = box27873_13_gram23_left := by decide +kernel

private def box27873_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_13_gram23_run0 0 0 1 7 (-98279600904438) true).map Grid.toRows)
private def box27873_13_gram23_right : Option (Grid 12) := box27873_13_gram23_rightRows.map Grid.ofRows
private theorem box27873_13_gram23_right_eq : splitChild? row27873Orientation.signs box27873_13_gram23_run0 0 0 1 7 (-98279600904438) true = box27873_13_gram23_right := by decide +kernel

private def box27873_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_13_gram23_left.bind (run row27873Orientation.signs 18 0xa0727041a231403143a021303210a07232a17041a23170312130321021733271a7417341))).map Grid.toRows)
private def box27873_13_gram24_run0 : Option (Grid 12) := box27873_13_gram24_run0Rows.map Grid.ofRows
private theorem box27873_13_gram24_run0_eq : (box27873_13_gram23_left.bind (run row27873Orientation.signs 18 0xa0727041a231403143a021303210a07232a17041a23170312130321021733271a7417341)) = box27873_13_gram24_run0 := by decide +kernel

private theorem box27873_13_gram24_run : box27873_13_gram23_left.bind (run row27873Orientation.signs 18 0xa0727041a231403143a021303210a07232a17041a23170312130321021733271a7417341) = box27873_13_gram24_run0 :=
  box27873_13_gram24_run0_eq

def box27873_13_gram24 : Tree 12 := .close 18 0xa0727041a231403143a021303210a07232a17041a23170312130321021733271a7417341
private theorem box27873_13_gram24_checked : box27873_13_gram24.checkToFrom row27873Orientation.signs (fun _ => false) box27873_13_gram23_left = true :=
  Tree.checkToFrom_close_eq box27873_13_gram24_run (by decide +kernel)

private def box27873_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_13_gram23_right.bind (run row27873Orientation.signs 5 0x913090a4a072a7417031))).map Grid.toRows)
private def box27873_13_gram25_run0 : Option (Grid 12) := box27873_13_gram25_run0Rows.map Grid.ofRows
private theorem box27873_13_gram25_run0_eq : (box27873_13_gram23_right.bind (run row27873Orientation.signs 5 0x913090a4a072a7417031)) = box27873_13_gram25_run0 := by decide +kernel

private theorem box27873_13_gram25_run : box27873_13_gram23_right.bind (run row27873Orientation.signs 5 0x913090a4a072a7417031) = box27873_13_gram25_run0 :=
  box27873_13_gram25_run0_eq

def box27873_13_gram25 : Tree 12 := .close 5 0x913090a4a072a7417031
private theorem box27873_13_gram25_checked : box27873_13_gram25.checkToFrom row27873Orientation.signs (fun _ => false) box27873_13_gram23_right = true :=
  Tree.checkToFrom_close_eq box27873_13_gram25_run (by decide +kernel)

def box27873_13_gram23 : Tree 12 := .split 8 0xa231a031a394a1949143904373414031 1 7 (-98279600904438) box27873_13_gram24 box27873_13_gram25
private theorem box27873_13_gram23_checked : box27873_13_gram23.checkToFrom row27873Orientation.signs (fun _ => false) box27873_13_gram22_left = true :=
  Tree.checkToFrom_split_eq box27873_13_gram23_run box27873_13_gram23_left_eq box27873_13_gram23_right_eq box27873_13_gram24_checked box27873_13_gram25_checked

private def box27873_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_13_gram22_right.bind (run row27873Orientation.signs 11 0x40a990a4a072a231a7407041a394a094904370434031))).map Grid.toRows)
private def box27873_13_gram26_run0 : Option (Grid 12) := box27873_13_gram26_run0Rows.map Grid.ofRows
private theorem box27873_13_gram26_run0_eq : (box27873_13_gram22_right.bind (run row27873Orientation.signs 11 0x40a990a4a072a231a7407041a394a094904370434031)) = box27873_13_gram26_run0 := by decide +kernel

private theorem box27873_13_gram26_run : box27873_13_gram22_right.bind (run row27873Orientation.signs 11 0x40a990a4a072a231a7407041a394a094904370434031) = box27873_13_gram26_run0 :=
  box27873_13_gram26_run0_eq

def box27873_13_gram26 : Tree 12 := .close 11 0x40a990a4a072a231a7407041a394a094904370434031
private theorem box27873_13_gram26_checked : box27873_13_gram26.checkToFrom row27873Orientation.signs (fun _ => false) box27873_13_gram22_right = true :=
  Tree.checkToFrom_close_eq box27873_13_gram26_run (by decide +kernel)

def box27873_13_gram22 : Tree 12 := .split 0 0x0 3 4 (149111322211713) box27873_13_gram23 box27873_13_gram26
private theorem box27873_13_gram22_checked : box27873_13_gram22.checkToFrom row27873Orientation.signs (fun _ => false) box27873_13_gram20_right = true :=
  Tree.checkToFrom_split_eq box27873_13_gram22_run box27873_13_gram22_left_eq box27873_13_gram22_right_eq box27873_13_gram23_checked box27873_13_gram26_checked

def box27873_13_gram20 : Tree 12 := .split 3 0xa394a1949143 1 7 (-108002701225349) box27873_13_gram21 box27873_13_gram22
private theorem box27873_13_gram20_checked : box27873_13_gram20.checkToFrom row27873Orientation.signs (fun _ => false) box27873_13_gram19_left = true :=
  Tree.checkToFrom_split_eq box27873_13_gram20_run box27873_13_gram20_left_eq box27873_13_gram20_right_eq box27873_13_gram21_checked box27873_13_gram22_checked

private def box27873_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_13_gram19_right.bind (run row27873Orientation.signs 14 0x913090a491839143a072a2818271a8439843a7437043734170414031))).map Grid.toRows)
private def box27873_13_gram27_run0 : Option (Grid 12) := box27873_13_gram27_run0Rows.map Grid.ofRows
private theorem box27873_13_gram27_run0_eq : (box27873_13_gram19_right.bind (run row27873Orientation.signs 14 0x913090a491839143a072a2818271a8439843a7437043734170414031)) = box27873_13_gram27_run0 := by decide +kernel

private theorem box27873_13_gram27_run : box27873_13_gram19_right.bind (run row27873Orientation.signs 14 0x913090a491839143a072a2818271a8439843a7437043734170414031) = box27873_13_gram27_run0 :=
  box27873_13_gram27_run0_eq

def box27873_13_gram27 : Tree 12 := .close 14 0x913090a491839143a072a2818271a8439843a7437043734170414031
private theorem box27873_13_gram27_checked : box27873_13_gram27.checkToFrom row27873Orientation.signs (fun _ => false) box27873_13_gram19_right = true :=
  Tree.checkToFrom_close_eq box27873_13_gram27_run (by decide +kernel)

def box27873_13_gram19 : Tree 12 := .split 0 0x0 3 4 (163925550752969) box27873_13_gram20 box27873_13_gram27
private theorem box27873_13_gram19_checked : box27873_13_gram19.checkToFrom row27873Orientation.signs (fun _ => false) box27873_13_gram18_left = true :=
  Tree.checkToFrom_split_eq box27873_13_gram19_run box27873_13_gram19_left_eq box27873_13_gram19_right_eq box27873_13_gram20_checked box27873_13_gram27_checked

private def box27873_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_13_gram18_right.bind (run row27873Orientation.signs 1 0x9174))).map Grid.toRows)
private def box27873_13_gram28_run0 : Option (Grid 12) := box27873_13_gram28_run0Rows.map Grid.ofRows
private theorem box27873_13_gram28_run0_eq : (box27873_13_gram18_right.bind (run row27873Orientation.signs 1 0x9174)) = box27873_13_gram28_run0 := by decide +kernel

private theorem box27873_13_gram28_run : box27873_13_gram18_right.bind (run row27873Orientation.signs 1 0x9174) = box27873_13_gram28_run0 :=
  box27873_13_gram28_run0_eq

private def box27873_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_13_gram28_run0 0 0 3 4 (163925550752969) false).map Grid.toRows)
private def box27873_13_gram28_left : Option (Grid 12) := box27873_13_gram28_leftRows.map Grid.ofRows
private theorem box27873_13_gram28_left_eq : splitChild? row27873Orientation.signs box27873_13_gram28_run0 0 0 3 4 (163925550752969) false = box27873_13_gram28_left := by decide +kernel

private def box27873_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_13_gram28_run0 0 0 3 4 (163925550752969) true).map Grid.toRows)
private def box27873_13_gram28_right : Option (Grid 12) := box27873_13_gram28_rightRows.map Grid.ofRows
private theorem box27873_13_gram28_right_eq : splitChild? row27873Orientation.signs box27873_13_gram28_run0 0 0 3 4 (163925550752969) true = box27873_13_gram28_right := by decide +kernel

private def box27873_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_13_gram28_left.bind (run row27873Orientation.signs 13 0x7094a8438271a0319031a394a1947194b08491438043b0414031))).map Grid.toRows)
private def box27873_13_gram29_run0 : Option (Grid 12) := box27873_13_gram29_run0Rows.map Grid.ofRows
private theorem box27873_13_gram29_run0_eq : (box27873_13_gram28_left.bind (run row27873Orientation.signs 13 0x7094a8438271a0319031a394a1947194b08491438043b0414031)) = box27873_13_gram29_run0 := by decide +kernel

private theorem box27873_13_gram29_run : box27873_13_gram28_left.bind (run row27873Orientation.signs 13 0x7094a8438271a0319031a394a1947194b08491438043b0414031) = box27873_13_gram29_run0 :=
  box27873_13_gram29_run0_eq

private def box27873_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_13_gram29_run0 0 0 1 7 (-70616164860650) false).map Grid.toRows)
private def box27873_13_gram29_left : Option (Grid 12) := box27873_13_gram29_leftRows.map Grid.ofRows
private theorem box27873_13_gram29_left_eq : splitChild? row27873Orientation.signs box27873_13_gram29_run0 0 0 1 7 (-70616164860650) false = box27873_13_gram29_left := by decide +kernel

private def box27873_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_13_gram29_run0 0 0 1 7 (-70616164860650) true).map Grid.toRows)
private def box27873_13_gram29_right : Option (Grid 12) := box27873_13_gram29_rightRows.map Grid.ofRows
private theorem box27873_13_gram29_right_eq : splitChild? row27873Orientation.signs box27873_13_gram29_run0 0 0 1 7 (-70616164860650) true = box27873_13_gram29_right := by decide +kernel

private def box27873_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_13_gram29_left.bind (run row27873Orientation.signs 8 0x9431913090a4a0727031a281a7417341))).map Grid.toRows)
private def box27873_13_gram30_run0 : Option (Grid 12) := box27873_13_gram30_run0Rows.map Grid.ofRows
private theorem box27873_13_gram30_run0_eq : (box27873_13_gram29_left.bind (run row27873Orientation.signs 8 0x9431913090a4a0727031a281a7417341)) = box27873_13_gram30_run0 := by decide +kernel

private theorem box27873_13_gram30_run : box27873_13_gram29_left.bind (run row27873Orientation.signs 8 0x9431913090a4a0727031a281a7417341) = box27873_13_gram30_run0 :=
  box27873_13_gram30_run0_eq

def box27873_13_gram30 : Tree 12 := .close 8 0x9431913090a4a0727031a281a7417341
private theorem box27873_13_gram30_checked : box27873_13_gram30.checkToFrom row27873Orientation.signs (fun _ => false) box27873_13_gram29_left = true :=
  Tree.checkToFrom_close_eq box27873_13_gram30_run (by decide +kernel)

private def box27873_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_13_gram29_right.bind (run row27873Orientation.signs 6 0xa07270b1a281a871b741a741))).map Grid.toRows)
private def box27873_13_gram31_run0 : Option (Grid 12) := box27873_13_gram31_run0Rows.map Grid.ofRows
private theorem box27873_13_gram31_run0_eq : (box27873_13_gram29_right.bind (run row27873Orientation.signs 6 0xa07270b1a281a871b741a741)) = box27873_13_gram31_run0 := by decide +kernel

private theorem box27873_13_gram31_run : box27873_13_gram29_right.bind (run row27873Orientation.signs 6 0xa07270b1a281a871b741a741) = box27873_13_gram31_run0 :=
  box27873_13_gram31_run0_eq

def box27873_13_gram31 : Tree 12 := .close 6 0xa07270b1a281a871b741a741
private theorem box27873_13_gram31_checked : box27873_13_gram31.checkToFrom row27873Orientation.signs (fun _ => false) box27873_13_gram29_right = true :=
  Tree.checkToFrom_close_eq box27873_13_gram31_run (by decide +kernel)

def box27873_13_gram29 : Tree 12 := .split 13 0x7094a8438271a0319031a394a1947194b08491438043b0414031 1 7 (-70616164860650) box27873_13_gram30 box27873_13_gram31
private theorem box27873_13_gram29_checked : box27873_13_gram29.checkToFrom row27873Orientation.signs (fun _ => false) box27873_13_gram28_left = true :=
  Tree.checkToFrom_split_eq box27873_13_gram29_run box27873_13_gram29_left_eq box27873_13_gram29_right_eq box27873_13_gram30_checked box27873_13_gram31_checked

private def box27873_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_13_gram28_right.bind (run row27873Orientation.signs 13 0xa072a281a8718271a741a0317031a19471947094914373414031))).map Grid.toRows)
private def box27873_13_gram32_run0 : Option (Grid 12) := box27873_13_gram32_run0Rows.map Grid.ofRows
private theorem box27873_13_gram32_run0_eq : (box27873_13_gram28_right.bind (run row27873Orientation.signs 13 0xa072a281a8718271a741a0317031a19471947094914373414031)) = box27873_13_gram32_run0 := by decide +kernel

private theorem box27873_13_gram32_run : box27873_13_gram28_right.bind (run row27873Orientation.signs 13 0xa072a281a8718271a741a0317031a19471947094914373414031) = box27873_13_gram32_run0 :=
  box27873_13_gram32_run0_eq

def box27873_13_gram32 : Tree 12 := .close 13 0xa072a281a8718271a741a0317031a19471947094914373414031
private theorem box27873_13_gram32_checked : box27873_13_gram32.checkToFrom row27873Orientation.signs (fun _ => false) box27873_13_gram28_right = true :=
  Tree.checkToFrom_close_eq box27873_13_gram32_run (by decide +kernel)

def box27873_13_gram28 : Tree 12 := .split 1 0x9174 3 4 (163925550752969) box27873_13_gram29 box27873_13_gram32
private theorem box27873_13_gram28_checked : box27873_13_gram28.checkToFrom row27873Orientation.signs (fun _ => false) box27873_13_gram18_right = true :=
  Tree.checkToFrom_split_eq box27873_13_gram28_run box27873_13_gram28_left_eq box27873_13_gram28_right_eq box27873_13_gram29_checked box27873_13_gram32_checked

def box27873_13_gram18 : Tree 12 := .split 0 0x0 1 7 (-88556500583527) box27873_13_gram19 box27873_13_gram28
private theorem box27873_13_gram18_checked : box27873_13_gram18.checkToFrom row27873Orientation.signs (fun _ => false) box27873_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27873_13_gram18_run box27873_13_gram18_left_eq box27873_13_gram18_right_eq box27873_13_gram19_checked box27873_13_gram28_checked

def box27873_13_gram0 : Tree 12 := .split 26 0x3210b384b1847184a87484b154b1438143512130321081b4b18484b154b1b48121303210b18484b121303210b184a04121303210 3 4 (134297093670458) box27873_13_gram1 box27873_13_gram18
private theorem box27873_13_gram0_checked : box27873_13_gram0.checkToFrom row27873Orientation.signs (fun _ => false) box27873_13_start = true :=
  Tree.checkToFrom_split_eq box27873_13_gram0_run box27873_13_gram0_left_eq box27873_13_gram0_right_eq box27873_13_gram1_checked box27873_13_gram18_checked

def box27873_13 : CoherenceTree 12 := .box box27873_13_gram0

theorem box27873_13_checked : box27873_13.withAngles row27873Pattern row27873Orientation.signs row27873Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27873Pattern) (s := row27873Orientation.signs) (cuts := row27873Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27873_13_gram0)
    box27873_13_start_eq box27873_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
