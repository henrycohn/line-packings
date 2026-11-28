module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10541 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10541_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10541Pattern row10541Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box10541_0_start : Option (Grid 12) := box10541_0_startRows.map Grid.ofRows
private theorem box10541_0_start_eq : (some (angleStart row10541Pattern row10541Cuts (203787883138514, 204157319045446))) = box10541_0_start := by decide +kernel

private def box10541_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_start.bind (run row10541Orientation.signs 12 0x3210708321303210a38787a321303210a387a08321303210))).map Grid.toRows)
private def box10541_0_gram0_run0 : Option (Grid 12) := box10541_0_gram0_run0Rows.map Grid.ofRows
private theorem box10541_0_gram0_run0_eq : (box10541_0_start.bind (run row10541Orientation.signs 12 0x3210708321303210a38787a321303210a387a08321303210)) = box10541_0_gram0_run0 := by decide +kernel

private theorem box10541_0_gram0_run : box10541_0_start.bind (run row10541Orientation.signs 12 0x3210708321303210a38787a321303210a387a08321303210) = box10541_0_gram0_run0 :=
  box10541_0_gram0_run0_eq

private def box10541_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram0_run0 0 0 3 6 (108883598559678) false).map Grid.toRows)
private def box10541_0_gram0_left : Option (Grid 12) := box10541_0_gram0_leftRows.map Grid.ofRows
private theorem box10541_0_gram0_left_eq : splitChild? row10541Orientation.signs box10541_0_gram0_run0 0 0 3 6 (108883598559678) false = box10541_0_gram0_left := by decide +kernel

private def box10541_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram0_run0 0 0 3 6 (108883598559678) true).map Grid.toRows)
private def box10541_0_gram0_right : Option (Grid 12) := box10541_0_gram0_rightRows.map Grid.ofRows
private theorem box10541_0_gram0_right_eq : splitChild? row10541Orientation.signs box10541_0_gram0_run0 0 0 3 6 (108883598559678) true = box10541_0_gram0_right := by decide +kernel

private def box10541_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram0_left.bind (run row10541Orientation.signs 7 0x4380431040314310438040314380))).map Grid.toRows)
private def box10541_0_gram1_run0 : Option (Grid 12) := box10541_0_gram1_run0Rows.map Grid.ofRows
private theorem box10541_0_gram1_run0_eq : (box10541_0_gram0_left.bind (run row10541Orientation.signs 7 0x4380431040314310438040314380)) = box10541_0_gram1_run0 := by decide +kernel

private theorem box10541_0_gram1_run : box10541_0_gram0_left.bind (run row10541Orientation.signs 7 0x4380431040314310438040314380) = box10541_0_gram1_run0 :=
  box10541_0_gram1_run0_eq

private def box10541_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram1_run0 0 0 4 6 (-108883598559678) false).map Grid.toRows)
private def box10541_0_gram1_left : Option (Grid 12) := box10541_0_gram1_leftRows.map Grid.ofRows
private theorem box10541_0_gram1_left_eq : splitChild? row10541Orientation.signs box10541_0_gram1_run0 0 0 4 6 (-108883598559678) false = box10541_0_gram1_left := by decide +kernel

private def box10541_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram1_run0 0 0 4 6 (-108883598559678) true).map Grid.toRows)
private def box10541_0_gram1_right : Option (Grid 12) := box10541_0_gram1_rightRows.map Grid.ofRows
private theorem box10541_0_gram1_right_eq : splitChild? row10541Orientation.signs box10541_0_gram1_run0 0 0 4 6 (-108883598559678) true = box10541_0_gram1_right := by decide +kernel

private theorem box10541_0_gram2_run : box10541_0_gram1_left.bind (run row10541Orientation.signs 0 0x0) = box10541_0_gram1_left :=
  run_from_zero row10541Orientation.signs 0 box10541_0_gram1_left

private def box10541_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram1_left 0 0 3 4 (87560090829175) false).map Grid.toRows)
private def box10541_0_gram2_left : Option (Grid 12) := box10541_0_gram2_leftRows.map Grid.ofRows
private theorem box10541_0_gram2_left_eq : splitChild? row10541Orientation.signs box10541_0_gram1_left 0 0 3 4 (87560090829175) false = box10541_0_gram2_left := by decide +kernel

private def box10541_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram1_left 0 0 3 4 (87560090829175) true).map Grid.toRows)
private def box10541_0_gram2_right : Option (Grid 12) := box10541_0_gram2_rightRows.map Grid.ofRows
private theorem box10541_0_gram2_right_eq : splitChild? row10541Orientation.signs box10541_0_gram1_left 0 0 3 4 (87560090829175) true = box10541_0_gram2_right := by decide +kernel

private def box10541_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram2_left.bind (run row10541Orientation.signs 16 0x7430814390414031438042104031438080314031438081434031438093414031))).map Grid.toRows)
private def box10541_0_gram3_run0 : Option (Grid 12) := box10541_0_gram3_run0Rows.map Grid.ofRows
private theorem box10541_0_gram3_run0_eq : (box10541_0_gram2_left.bind (run row10541Orientation.signs 16 0x7430814390414031438042104031438080314031438081434031438093414031)) = box10541_0_gram3_run0 := by decide +kernel

private theorem box10541_0_gram3_run : box10541_0_gram2_left.bind (run row10541Orientation.signs 16 0x7430814390414031438042104031438080314031438081434031438093414031) = box10541_0_gram3_run0 :=
  box10541_0_gram3_run0_eq

private def box10541_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram3_run0 0 0 3 6 (61246738316794) false).map Grid.toRows)
private def box10541_0_gram3_left : Option (Grid 12) := box10541_0_gram3_leftRows.map Grid.ofRows
private theorem box10541_0_gram3_left_eq : splitChild? row10541Orientation.signs box10541_0_gram3_run0 0 0 3 6 (61246738316794) false = box10541_0_gram3_left := by decide +kernel

private def box10541_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram3_run0 0 0 3 6 (61246738316794) true).map Grid.toRows)
private def box10541_0_gram3_right : Option (Grid 12) := box10541_0_gram3_rightRows.map Grid.ofRows
private theorem box10541_0_gram3_right_eq : splitChild? row10541Orientation.signs box10541_0_gram3_run0 0 0 3 6 (61246738316794) true = box10541_0_gram3_right := by decide +kernel

private def box10541_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram3_left.bind (run row10541Orientation.signs 5 0x74306173726370636043))).map Grid.toRows)
private def box10541_0_gram4_run0 : Option (Grid 12) := box10541_0_gram4_run0Rows.map Grid.ofRows
private theorem box10541_0_gram4_run0_eq : (box10541_0_gram3_left.bind (run row10541Orientation.signs 5 0x74306173726370636043)) = box10541_0_gram4_run0 := by decide +kernel

private theorem box10541_0_gram4_run : box10541_0_gram3_left.bind (run row10541Orientation.signs 5 0x74306173726370636043) = box10541_0_gram4_run0 :=
  box10541_0_gram4_run0_eq

private def box10541_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram4_run0 0 0 4 6 (-156520458802562) false).map Grid.toRows)
private def box10541_0_gram4_left : Option (Grid 12) := box10541_0_gram4_leftRows.map Grid.ofRows
private theorem box10541_0_gram4_left_eq : splitChild? row10541Orientation.signs box10541_0_gram4_run0 0 0 4 6 (-156520458802562) false = box10541_0_gram4_left := by decide +kernel

private def box10541_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram4_run0 0 0 4 6 (-156520458802562) true).map Grid.toRows)
private def box10541_0_gram4_right : Option (Grid 12) := box10541_0_gram4_rightRows.map Grid.ofRows
private theorem box10541_0_gram4_right_eq : splitChild? row10541Orientation.signs box10541_0_gram4_run0 0 0 4 6 (-156520458802562) true = box10541_0_gram4_right := by decide +kernel

private def box10541_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram4_left.bind (run row10541Orientation.signs 5 0x869498a4a964a6949764))).map Grid.toRows)
private def box10541_0_gram5_run0 : Option (Grid 12) := box10541_0_gram5_run0Rows.map Grid.ofRows
private theorem box10541_0_gram5_run0_eq : (box10541_0_gram4_left.bind (run row10541Orientation.signs 5 0x869498a4a964a6949764)) = box10541_0_gram5_run0 := by decide +kernel

private theorem box10541_0_gram5_run : box10541_0_gram4_left.bind (run row10541Orientation.signs 5 0x869498a4a964a6949764) = box10541_0_gram5_run0 :=
  box10541_0_gram5_run0_eq

private def box10541_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram5_run0 0 0 3 6 (37428308195352) false).map Grid.toRows)
private def box10541_0_gram5_left : Option (Grid 12) := box10541_0_gram5_leftRows.map Grid.ofRows
private theorem box10541_0_gram5_left_eq : splitChild? row10541Orientation.signs box10541_0_gram5_run0 0 0 3 6 (37428308195352) false = box10541_0_gram5_left := by decide +kernel

private def box10541_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram5_run0 0 0 3 6 (37428308195352) true).map Grid.toRows)
private def box10541_0_gram5_right : Option (Grid 12) := box10541_0_gram5_rightRows.map Grid.ofRows
private theorem box10541_0_gram5_right_eq : splitChild? row10541Orientation.signs box10541_0_gram5_run0 0 0 3 6 (37428308195352) true = box10541_0_gram5_right := by decide +kernel

private def box10541_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram5_left.bind (run row10541Orientation.signs 8 0x10636143604340314396937661838673))).map Grid.toRows)
private def box10541_0_gram6_run0 : Option (Grid 12) := box10541_0_gram6_run0Rows.map Grid.ofRows
private theorem box10541_0_gram6_run0_eq : (box10541_0_gram5_left.bind (run row10541Orientation.signs 8 0x10636143604340314396937661838673)) = box10541_0_gram6_run0 := by decide +kernel

private theorem box10541_0_gram6_run : box10541_0_gram5_left.bind (run row10541Orientation.signs 8 0x10636143604340314396937661838673) = box10541_0_gram6_run0 :=
  box10541_0_gram6_run0_eq

def box10541_0_gram6 : Tree 12 := .close 8 0x10636143604340314396937661838673
private theorem box10541_0_gram6_checked : box10541_0_gram6.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box10541_0_gram6_run (by decide +kernel)

private def box10541_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram5_right.bind (run row10541Orientation.signs 22 0x1093936290629271976472633260743021306043403132604396937697646031743061306183867370636043))).map Grid.toRows)
private def box10541_0_gram7_run0 : Option (Grid 12) := box10541_0_gram7_run0Rows.map Grid.ofRows
private theorem box10541_0_gram7_run0_eq : (box10541_0_gram5_right.bind (run row10541Orientation.signs 22 0x1093936290629271976472633260743021306043403132604396937697646031743061306183867370636043)) = box10541_0_gram7_run0 := by decide +kernel

private theorem box10541_0_gram7_run : box10541_0_gram5_right.bind (run row10541Orientation.signs 22 0x1093936290629271976472633260743021306043403132604396937697646031743061306183867370636043) = box10541_0_gram7_run0 :=
  box10541_0_gram7_run0_eq

def box10541_0_gram7 : Tree 12 := .close 22 0x1093936290629271976472633260743021306043403132604396937697646031743061306183867370636043
private theorem box10541_0_gram7_checked : box10541_0_gram7.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box10541_0_gram7_run (by decide +kernel)

def box10541_0_gram5 : Tree 12 := .split 5 0x869498a4a964a6949764 3 6 (37428308195352) box10541_0_gram6 box10541_0_gram7
private theorem box10541_0_gram5_checked : box10541_0_gram5.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram4_left = true :=
  Tree.checkToFrom_split_eq box10541_0_gram5_run box10541_0_gram5_left_eq box10541_0_gram5_right_eq box10541_0_gram6_checked box10541_0_gram7_checked

private def box10541_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram4_right.bind (run row10541Orientation.signs 20 0x92639362927192312130321072a88231324021408230213093769764426332407430427670636043))).map Grid.toRows)
private def box10541_0_gram8_run0 : Option (Grid 12) := box10541_0_gram8_run0Rows.map Grid.ofRows
private theorem box10541_0_gram8_run0_eq : (box10541_0_gram4_right.bind (run row10541Orientation.signs 20 0x92639362927192312130321072a88231324021408230213093769764426332407430427670636043)) = box10541_0_gram8_run0 := by decide +kernel

private theorem box10541_0_gram8_run : box10541_0_gram4_right.bind (run row10541Orientation.signs 20 0x92639362927192312130321072a88231324021408230213093769764426332407430427670636043) = box10541_0_gram8_run0 :=
  box10541_0_gram8_run0_eq

def box10541_0_gram8 : Tree 12 := .close 20 0x92639362927192312130321072a88231324021408230213093769764426332407430427670636043
private theorem box10541_0_gram8_checked : box10541_0_gram8.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box10541_0_gram8_run (by decide +kernel)

def box10541_0_gram4 : Tree 12 := .split 5 0x74306173726370636043 4 6 (-156520458802562) box10541_0_gram5 box10541_0_gram8
private theorem box10541_0_gram4_checked : box10541_0_gram4.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box10541_0_gram4_run box10541_0_gram4_left_eq box10541_0_gram4_right_eq box10541_0_gram5_checked box10541_0_gram8_checked

private theorem box10541_0_gram9_run : box10541_0_gram3_right.bind (run row10541Orientation.signs 0 0x0) = box10541_0_gram3_right :=
  run_from_zero row10541Orientation.signs 0 box10541_0_gram3_right

private def box10541_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram3_right 0 0 4 6 (-156520458802562) false).map Grid.toRows)
private def box10541_0_gram9_left : Option (Grid 12) := box10541_0_gram9_leftRows.map Grid.ofRows
private theorem box10541_0_gram9_left_eq : splitChild? row10541Orientation.signs box10541_0_gram3_right 0 0 4 6 (-156520458802562) false = box10541_0_gram9_left := by decide +kernel

private def box10541_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram3_right 0 0 4 6 (-156520458802562) true).map Grid.toRows)
private def box10541_0_gram9_right : Option (Grid 12) := box10541_0_gram9_rightRows.map Grid.ofRows
private theorem box10541_0_gram9_right_eq : splitChild? row10541Orientation.signs box10541_0_gram3_right 0 0 4 6 (-156520458802562) true = box10541_0_gram9_right := by decide +kernel

private def box10541_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram9_left.bind (run row10541Orientation.signs 5 0x98a4a9647496a6946194))).map Grid.toRows)
private def box10541_0_gram10_run0 : Option (Grid 12) := box10541_0_gram10_run0Rows.map Grid.ofRows
private theorem box10541_0_gram10_run0_eq : (box10541_0_gram9_left.bind (run row10541Orientation.signs 5 0x98a4a9647496a6946194)) = box10541_0_gram10_run0 := by decide +kernel

private theorem box10541_0_gram10_run : box10541_0_gram9_left.bind (run row10541Orientation.signs 5 0x98a4a9647496a6946194) = box10541_0_gram10_run0 :=
  box10541_0_gram10_run0_eq

private def box10541_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram10_run0 0 0 3 6 (85065168438236) false).map Grid.toRows)
private def box10541_0_gram10_left : Option (Grid 12) := box10541_0_gram10_leftRows.map Grid.ofRows
private theorem box10541_0_gram10_left_eq : splitChild? row10541Orientation.signs box10541_0_gram10_run0 0 0 3 6 (85065168438236) false = box10541_0_gram10_left := by decide +kernel

private def box10541_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram10_run0 0 0 3 6 (85065168438236) true).map Grid.toRows)
private def box10541_0_gram10_right : Option (Grid 12) := box10541_0_gram10_rightRows.map Grid.ofRows
private theorem box10541_0_gram10_right_eq : splitChild? row10541Orientation.signs box10541_0_gram10_run0 0 0 3 6 (85065168438236) true = box10541_0_gram10_right := by decide +kernel

private def box10541_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram10_left.bind (run row10541Orientation.signs 2 0x86737263))).map Grid.toRows)
private def box10541_0_gram11_run0 : Option (Grid 12) := box10541_0_gram11_run0Rows.map Grid.ofRows
private theorem box10541_0_gram11_run0_eq : (box10541_0_gram10_left.bind (run row10541Orientation.signs 2 0x86737263)) = box10541_0_gram11_run0 := by decide +kernel

private theorem box10541_0_gram11_run : box10541_0_gram10_left.bind (run row10541Orientation.signs 2 0x86737263) = box10541_0_gram11_run0 :=
  box10541_0_gram11_run0_eq

private def box10541_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram11_run0 0 0 4 6 (-180338888924004) false).map Grid.toRows)
private def box10541_0_gram11_left : Option (Grid 12) := box10541_0_gram11_leftRows.map Grid.ofRows
private theorem box10541_0_gram11_left_eq : splitChild? row10541Orientation.signs box10541_0_gram11_run0 0 0 4 6 (-180338888924004) false = box10541_0_gram11_left := by decide +kernel

private def box10541_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram11_run0 0 0 4 6 (-180338888924004) true).map Grid.toRows)
private def box10541_0_gram11_right : Option (Grid 12) := box10541_0_gram11_rightRows.map Grid.ofRows
private theorem box10541_0_gram11_right_eq : splitChild? row10541Orientation.signs box10541_0_gram11_run0 0 0 4 6 (-180338888924004) true = box10541_0_gram11_right := by decide +kernel

private def box10541_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram11_left.bind (run row10541Orientation.signs 18 0x80949062987192719761603140314396937661a4a194a964976461837496a69486946194))).map Grid.toRows)
private def box10541_0_gram12_run0 : Option (Grid 12) := box10541_0_gram12_run0Rows.map Grid.ofRows
private theorem box10541_0_gram12_run0_eq : (box10541_0_gram11_left.bind (run row10541Orientation.signs 18 0x80949062987192719761603140314396937661a4a194a964976461837496a69486946194)) = box10541_0_gram12_run0 := by decide +kernel

private theorem box10541_0_gram12_run : box10541_0_gram11_left.bind (run row10541Orientation.signs 18 0x80949062987192719761603140314396937661a4a194a964976461837496a69486946194) = box10541_0_gram12_run0 :=
  box10541_0_gram12_run0_eq

def box10541_0_gram12 : Tree 12 := .close 18 0x80949062987192719761603140314396937661a4a194a964976461837496a69486946194
private theorem box10541_0_gram12_checked : box10541_0_gram12.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram11_left = true :=
  Tree.checkToFrom_close_eq box10541_0_gram12_run (by decide +kernel)

private def box10541_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram11_right.bind (run row10541Orientation.signs 11 0x64939362927197613260613061a4a194a96497646043))).map Grid.toRows)
private def box10541_0_gram13_run0 : Option (Grid 12) := box10541_0_gram13_run0Rows.map Grid.ofRows
private theorem box10541_0_gram13_run0_eq : (box10541_0_gram11_right.bind (run row10541Orientation.signs 11 0x64939362927197613260613061a4a194a96497646043)) = box10541_0_gram13_run0 := by decide +kernel

private theorem box10541_0_gram13_run : box10541_0_gram11_right.bind (run row10541Orientation.signs 11 0x64939362927197613260613061a4a194a96497646043) = box10541_0_gram13_run0 :=
  box10541_0_gram13_run0_eq

def box10541_0_gram13 : Tree 12 := .close 11 0x64939362927197613260613061a4a194a96497646043
private theorem box10541_0_gram13_checked : box10541_0_gram13.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram11_right = true :=
  Tree.checkToFrom_close_eq box10541_0_gram13_run (by decide +kernel)

def box10541_0_gram11 : Tree 12 := .split 2 0x86737263 4 6 (-180338888924004) box10541_0_gram12 box10541_0_gram13
private theorem box10541_0_gram11_checked : box10541_0_gram11.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram10_left = true :=
  Tree.checkToFrom_split_eq box10541_0_gram11_run box10541_0_gram11_left_eq box10541_0_gram11_right_eq box10541_0_gram12_checked box10541_0_gram13_checked

private def box10541_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram10_right.bind (run row10541Orientation.signs 1 0x7263))).map Grid.toRows)
private def box10541_0_gram14_run0 : Option (Grid 12) := box10541_0_gram14_run0Rows.map Grid.ofRows
private theorem box10541_0_gram14_run0_eq : (box10541_0_gram10_right.bind (run row10541Orientation.signs 1 0x7263)) = box10541_0_gram14_run0 := by decide +kernel

private theorem box10541_0_gram14_run : box10541_0_gram10_right.bind (run row10541Orientation.signs 1 0x7263) = box10541_0_gram14_run0 :=
  box10541_0_gram14_run0_eq

private def box10541_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram14_run0 0 0 4 6 (-180338888924004) false).map Grid.toRows)
private def box10541_0_gram14_left : Option (Grid 12) := box10541_0_gram14_leftRows.map Grid.ofRows
private theorem box10541_0_gram14_left_eq : splitChild? row10541Orientation.signs box10541_0_gram14_run0 0 0 4 6 (-180338888924004) false = box10541_0_gram14_left := by decide +kernel

private def box10541_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram14_run0 0 0 4 6 (-180338888924004) true).map Grid.toRows)
private def box10541_0_gram14_right : Option (Grid 12) := box10541_0_gram14_rightRows.map Grid.ofRows
private theorem box10541_0_gram14_right_eq : splitChild? row10541Orientation.signs box10541_0_gram14_run0 0 0 4 6 (-180338888924004) true = box10541_0_gram14_right := by decide +kernel

private def box10541_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram14_left.bind (run row10541Orientation.signs 14 0x906260323240429690849271976198a461a4a194a96497647496a694))).map Grid.toRows)
private def box10541_0_gram15_run0 : Option (Grid 12) := box10541_0_gram15_run0Rows.map Grid.ofRows
private theorem box10541_0_gram15_run0_eq : (box10541_0_gram14_left.bind (run row10541Orientation.signs 14 0x906260323240429690849271976198a461a4a194a96497647496a694)) = box10541_0_gram15_run0 := by decide +kernel

private theorem box10541_0_gram15_run : box10541_0_gram14_left.bind (run row10541Orientation.signs 14 0x906260323240429690849271976198a461a4a194a96497647496a694) = box10541_0_gram15_run0 :=
  box10541_0_gram15_run0_eq

def box10541_0_gram15 : Tree 12 := .close 14 0x906260323240429690849271976198a461a4a194a96497647496a694
private theorem box10541_0_gram15_checked : box10541_0_gram15.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram14_left = true :=
  Tree.checkToFrom_close_eq box10541_0_gram15_run (by decide +kernel)

private def box10541_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram14_right.bind (run row10541Orientation.signs 13 0x90849062603298313240429693769271976161a4a194a9649764))).map Grid.toRows)
private def box10541_0_gram16_run0 : Option (Grid 12) := box10541_0_gram16_run0Rows.map Grid.ofRows
private theorem box10541_0_gram16_run0_eq : (box10541_0_gram14_right.bind (run row10541Orientation.signs 13 0x90849062603298313240429693769271976161a4a194a9649764)) = box10541_0_gram16_run0 := by decide +kernel

private theorem box10541_0_gram16_run : box10541_0_gram14_right.bind (run row10541Orientation.signs 13 0x90849062603298313240429693769271976161a4a194a9649764) = box10541_0_gram16_run0 :=
  box10541_0_gram16_run0_eq

def box10541_0_gram16 : Tree 12 := .close 13 0x90849062603298313240429693769271976161a4a194a9649764
private theorem box10541_0_gram16_checked : box10541_0_gram16.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram14_right = true :=
  Tree.checkToFrom_close_eq box10541_0_gram16_run (by decide +kernel)

def box10541_0_gram14 : Tree 12 := .split 1 0x7263 4 6 (-180338888924004) box10541_0_gram15 box10541_0_gram16
private theorem box10541_0_gram14_checked : box10541_0_gram14.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram10_right = true :=
  Tree.checkToFrom_split_eq box10541_0_gram14_run box10541_0_gram14_left_eq box10541_0_gram14_right_eq box10541_0_gram15_checked box10541_0_gram16_checked

def box10541_0_gram10 : Tree 12 := .split 5 0x98a4a9647496a6946194 3 6 (85065168438236) box10541_0_gram11 box10541_0_gram14
private theorem box10541_0_gram10_checked : box10541_0_gram10.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram9_left = true :=
  Tree.checkToFrom_split_eq box10541_0_gram10_run box10541_0_gram10_left_eq box10541_0_gram10_right_eq box10541_0_gram11_checked box10541_0_gram14_checked

private def box10541_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram9_right.bind (run row10541Orientation.signs 1 0x6043))).map Grid.toRows)
private def box10541_0_gram17_run0 : Option (Grid 12) := box10541_0_gram17_run0Rows.map Grid.ofRows
private theorem box10541_0_gram17_run0_eq : (box10541_0_gram9_right.bind (run row10541Orientation.signs 1 0x6043)) = box10541_0_gram17_run0 := by decide +kernel

private theorem box10541_0_gram17_run : box10541_0_gram9_right.bind (run row10541Orientation.signs 1 0x6043) = box10541_0_gram17_run0 :=
  box10541_0_gram17_run0_eq

private def box10541_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram17_run0 0 0 3 6 (85065168438236) false).map Grid.toRows)
private def box10541_0_gram17_left : Option (Grid 12) := box10541_0_gram17_leftRows.map Grid.ofRows
private theorem box10541_0_gram17_left_eq : splitChild? row10541Orientation.signs box10541_0_gram17_run0 0 0 3 6 (85065168438236) false = box10541_0_gram17_left := by decide +kernel

private def box10541_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram17_run0 0 0 3 6 (85065168438236) true).map Grid.toRows)
private def box10541_0_gram17_right : Option (Grid 12) := box10541_0_gram17_rightRows.map Grid.ofRows
private theorem box10541_0_gram17_right_eq : splitChild? row10541Orientation.signs box10541_0_gram17_run0 0 0 3 6 (85065168438236) true = box10541_0_gram17_right := by decide +kernel

private def box10541_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram17_left.bind (run row10541Orientation.signs 5 0x64939362927172633260))).map Grid.toRows)
private def box10541_0_gram18_run0 : Option (Grid 12) := box10541_0_gram18_run0Rows.map Grid.ofRows
private theorem box10541_0_gram18_run0_eq : (box10541_0_gram17_left.bind (run row10541Orientation.signs 5 0x64939362927172633260)) = box10541_0_gram18_run0 := by decide +kernel

private theorem box10541_0_gram18_run : box10541_0_gram17_left.bind (run row10541Orientation.signs 5 0x64939362927172633260) = box10541_0_gram18_run0 :=
  box10541_0_gram18_run0_eq

def box10541_0_gram18 : Tree 12 := .close 5 0x64939362927172633260
private theorem box10541_0_gram18_checked : box10541_0_gram18.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram17_left = true :=
  Tree.checkToFrom_close_eq box10541_0_gram18_run (by decide +kernel)

private def box10541_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram17_right.bind (run row10541Orientation.signs 10 0x1093936290629271976132606130726360433260))).map Grid.toRows)
private def box10541_0_gram19_run0 : Option (Grid 12) := box10541_0_gram19_run0Rows.map Grid.ofRows
private theorem box10541_0_gram19_run0_eq : (box10541_0_gram17_right.bind (run row10541Orientation.signs 10 0x1093936290629271976132606130726360433260)) = box10541_0_gram19_run0 := by decide +kernel

private theorem box10541_0_gram19_run : box10541_0_gram17_right.bind (run row10541Orientation.signs 10 0x1093936290629271976132606130726360433260) = box10541_0_gram19_run0 :=
  box10541_0_gram19_run0_eq

def box10541_0_gram19 : Tree 12 := .close 10 0x1093936290629271976132606130726360433260
private theorem box10541_0_gram19_checked : box10541_0_gram19.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram17_right = true :=
  Tree.checkToFrom_close_eq box10541_0_gram19_run (by decide +kernel)

def box10541_0_gram17 : Tree 12 := .split 1 0x6043 3 6 (85065168438236) box10541_0_gram18 box10541_0_gram19
private theorem box10541_0_gram17_checked : box10541_0_gram17.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram9_right = true :=
  Tree.checkToFrom_split_eq box10541_0_gram17_run box10541_0_gram17_left_eq box10541_0_gram17_right_eq box10541_0_gram18_checked box10541_0_gram19_checked

def box10541_0_gram9 : Tree 12 := .split 0 0x0 4 6 (-156520458802562) box10541_0_gram10 box10541_0_gram17
private theorem box10541_0_gram9_checked : box10541_0_gram9.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box10541_0_gram9_run box10541_0_gram9_left_eq box10541_0_gram9_right_eq box10541_0_gram10_checked box10541_0_gram17_checked

def box10541_0_gram3 : Tree 12 := .split 16 0x7430814390414031438042104031438080314031438081434031438093414031 3 6 (61246738316794) box10541_0_gram4 box10541_0_gram9
private theorem box10541_0_gram3_checked : box10541_0_gram3.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box10541_0_gram3_run box10541_0_gram3_left_eq box10541_0_gram3_right_eq box10541_0_gram4_checked box10541_0_gram9_checked

private def box10541_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram2_right.bind (run row10541Orientation.signs 11 0x40314310403143104031431040314310403143104031))).map Grid.toRows)
private def box10541_0_gram20_run0 : Option (Grid 12) := box10541_0_gram20_run0Rows.map Grid.ofRows
private theorem box10541_0_gram20_run0_eq : (box10541_0_gram2_right.bind (run row10541Orientation.signs 11 0x40314310403143104031431040314310403143104031)) = box10541_0_gram20_run0 := by decide +kernel

private theorem box10541_0_gram20_run : box10541_0_gram2_right.bind (run row10541Orientation.signs 11 0x40314310403143104031431040314310403143104031) = box10541_0_gram20_run0 :=
  box10541_0_gram20_run0_eq

private def box10541_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram20_run0 0 0 3 6 (61246738316794) false).map Grid.toRows)
private def box10541_0_gram20_left : Option (Grid 12) := box10541_0_gram20_leftRows.map Grid.ofRows
private theorem box10541_0_gram20_left_eq : splitChild? row10541Orientation.signs box10541_0_gram20_run0 0 0 3 6 (61246738316794) false = box10541_0_gram20_left := by decide +kernel

private def box10541_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram20_run0 0 0 3 6 (61246738316794) true).map Grid.toRows)
private def box10541_0_gram20_right : Option (Grid 12) := box10541_0_gram20_rightRows.map Grid.ofRows
private theorem box10541_0_gram20_right_eq : splitChild? row10541Orientation.signs box10541_0_gram20_run0 0 0 3 6 (61246738316794) true = box10541_0_gram20_right := by decide +kernel

private def box10541_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram20_left.bind (run row10541Orientation.signs 17 0x42313240213042767263326074304310617370636043603293419041403143104210))).map Grid.toRows)
private def box10541_0_gram21_run0 : Option (Grid 12) := box10541_0_gram21_run0Rows.map Grid.ofRows
private theorem box10541_0_gram21_run0_eq : (box10541_0_gram20_left.bind (run row10541Orientation.signs 17 0x42313240213042767263326074304310617370636043603293419041403143104210)) = box10541_0_gram21_run0 := by decide +kernel

private theorem box10541_0_gram21_run : box10541_0_gram20_left.bind (run row10541Orientation.signs 17 0x42313240213042767263326074304310617370636043603293419041403143104210) = box10541_0_gram21_run0 :=
  box10541_0_gram21_run0_eq

private def box10541_0_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram21_run0 0 0 4 6 (-156520458802562) false).map Grid.toRows)
private def box10541_0_gram21_left : Option (Grid 12) := box10541_0_gram21_leftRows.map Grid.ofRows
private theorem box10541_0_gram21_left_eq : splitChild? row10541Orientation.signs box10541_0_gram21_run0 0 0 4 6 (-156520458802562) false = box10541_0_gram21_left := by decide +kernel

private def box10541_0_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram21_run0 0 0 4 6 (-156520458802562) true).map Grid.toRows)
private def box10541_0_gram21_right : Option (Grid 12) := box10541_0_gram21_rightRows.map Grid.ofRows
private theorem box10541_0_gram21_right_eq : splitChild? row10541Orientation.signs box10541_0_gram21_run0 0 0 4 6 (-156520458802562) true = box10541_0_gram21_right := by decide +kernel

private def box10541_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram21_left.bind (run row10541Orientation.signs 12 0x906292319031934021309376907697647063604360323240))).map Grid.toRows)
private def box10541_0_gram22_run0 : Option (Grid 12) := box10541_0_gram22_run0Rows.map Grid.ofRows
private theorem box10541_0_gram22_run0_eq : (box10541_0_gram21_left.bind (run row10541Orientation.signs 12 0x906292319031934021309376907697647063604360323240)) = box10541_0_gram22_run0 := by decide +kernel

private theorem box10541_0_gram22_run : box10541_0_gram21_left.bind (run row10541Orientation.signs 12 0x906292319031934021309376907697647063604360323240) = box10541_0_gram22_run0 :=
  box10541_0_gram22_run0_eq

def box10541_0_gram22 : Tree 12 := .close 12 0x906292319031934021309376907697647063604360323240
private theorem box10541_0_gram22_checked : box10541_0_gram22.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram21_left = true :=
  Tree.checkToFrom_close_eq box10541_0_gram22_run (by decide +kernel)

private def box10541_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram21_right.bind (run row10541Orientation.signs 6 0x906260329271976163406140))).map Grid.toRows)
private def box10541_0_gram23_run0 : Option (Grid 12) := box10541_0_gram23_run0Rows.map Grid.ofRows
private theorem box10541_0_gram23_run0_eq : (box10541_0_gram21_right.bind (run row10541Orientation.signs 6 0x906260329271976163406140)) = box10541_0_gram23_run0 := by decide +kernel

private theorem box10541_0_gram23_run : box10541_0_gram21_right.bind (run row10541Orientation.signs 6 0x906260329271976163406140) = box10541_0_gram23_run0 :=
  box10541_0_gram23_run0_eq

def box10541_0_gram23 : Tree 12 := .close 6 0x906260329271976163406140
private theorem box10541_0_gram23_checked : box10541_0_gram23.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram21_right = true :=
  Tree.checkToFrom_close_eq box10541_0_gram23_run (by decide +kernel)

def box10541_0_gram21 : Tree 12 := .split 17 0x42313240213042767263326074304310617370636043603293419041403143104210 4 6 (-156520458802562) box10541_0_gram22 box10541_0_gram23
private theorem box10541_0_gram21_checked : box10541_0_gram21.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram20_left = true :=
  Tree.checkToFrom_split_eq box10541_0_gram21_run box10541_0_gram21_left_eq box10541_0_gram21_right_eq box10541_0_gram22_checked box10541_0_gram23_checked

private def box10541_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram20_right.bind (run row10541Orientation.signs 6 0x607370838143a04380439041))).map Grid.toRows)
private def box10541_0_gram24_run0 : Option (Grid 12) := box10541_0_gram24_run0Rows.map Grid.ofRows
private theorem box10541_0_gram24_run0_eq : (box10541_0_gram20_right.bind (run row10541Orientation.signs 6 0x607370838143a04380439041)) = box10541_0_gram24_run0 := by decide +kernel

private theorem box10541_0_gram24_run : box10541_0_gram20_right.bind (run row10541Orientation.signs 6 0x607370838143a04380439041) = box10541_0_gram24_run0 :=
  box10541_0_gram24_run0_eq

private def box10541_0_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram24_run0 0 0 4 6 (-156520458802562) false).map Grid.toRows)
private def box10541_0_gram24_left : Option (Grid 12) := box10541_0_gram24_leftRows.map Grid.ofRows
private theorem box10541_0_gram24_left_eq : splitChild? row10541Orientation.signs box10541_0_gram24_run0 0 0 4 6 (-156520458802562) false = box10541_0_gram24_left := by decide +kernel

private def box10541_0_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram24_run0 0 0 4 6 (-156520458802562) true).map Grid.toRows)
private def box10541_0_gram24_right : Option (Grid 12) := box10541_0_gram24_rightRows.map Grid.ofRows
private theorem box10541_0_gram24_right_eq : splitChild? row10541Orientation.signs box10541_0_gram24_run0 0 0 4 6 (-156520458802562) true = box10541_0_gram24_right := by decide +kernel

private def box10541_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram24_left.bind (run row10541Orientation.signs 9 0x60a8867386949384a04198a4a194a964a694))).map Grid.toRows)
private def box10541_0_gram25_run0 : Option (Grid 12) := box10541_0_gram25_run0Rows.map Grid.ofRows
private theorem box10541_0_gram25_run0_eq : (box10541_0_gram24_left.bind (run row10541Orientation.signs 9 0x60a8867386949384a04198a4a194a964a694)) = box10541_0_gram25_run0 := by decide +kernel

private theorem box10541_0_gram25_run : box10541_0_gram24_left.bind (run row10541Orientation.signs 9 0x60a8867386949384a04198a4a194a964a694) = box10541_0_gram25_run0 :=
  box10541_0_gram25_run0_eq

private def box10541_0_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram25_run0 0 0 3 6 (85065168438236) false).map Grid.toRows)
private def box10541_0_gram25_left : Option (Grid 12) := box10541_0_gram25_leftRows.map Grid.ofRows
private theorem box10541_0_gram25_left_eq : splitChild? row10541Orientation.signs box10541_0_gram25_run0 0 0 3 6 (85065168438236) false = box10541_0_gram25_left := by decide +kernel

private def box10541_0_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram25_run0 0 0 3 6 (85065168438236) true).map Grid.toRows)
private def box10541_0_gram25_right : Option (Grid 12) := box10541_0_gram25_rightRows.map Grid.ofRows
private theorem box10541_0_gram25_right_eq : splitChild? row10541Orientation.signs box10541_0_gram25_run0 0 0 3 6 (85065168438236) true = box10541_0_gram25_right := by decide +kernel

private def box10541_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram25_left.bind (run row10541Orientation.signs 11 0x90439362906292719761326061406183726361436043))).map Grid.toRows)
private def box10541_0_gram26_run0 : Option (Grid 12) := box10541_0_gram26_run0Rows.map Grid.ofRows
private theorem box10541_0_gram26_run0_eq : (box10541_0_gram25_left.bind (run row10541Orientation.signs 11 0x90439362906292719761326061406183726361436043)) = box10541_0_gram26_run0 := by decide +kernel

private theorem box10541_0_gram26_run : box10541_0_gram25_left.bind (run row10541Orientation.signs 11 0x90439362906292719761326061406183726361436043) = box10541_0_gram26_run0 :=
  box10541_0_gram26_run0_eq

def box10541_0_gram26 : Tree 12 := .close 11 0x90439362906292719761326061406183726361436043
private theorem box10541_0_gram26_checked : box10541_0_gram26.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram25_left = true :=
  Tree.checkToFrom_close_eq box10541_0_gram26_run (by decide +kernel)

private def box10541_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram25_right.bind (run row10541Orientation.signs 4 0x7430607372637063))).map Grid.toRows)
private def box10541_0_gram27_run0 : Option (Grid 12) := box10541_0_gram27_run0Rows.map Grid.ofRows
private theorem box10541_0_gram27_run0_eq : (box10541_0_gram25_right.bind (run row10541Orientation.signs 4 0x7430607372637063)) = box10541_0_gram27_run0 := by decide +kernel

private theorem box10541_0_gram27_run : box10541_0_gram25_right.bind (run row10541Orientation.signs 4 0x7430607372637063) = box10541_0_gram27_run0 :=
  box10541_0_gram27_run0_eq

private def box10541_0_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram27_run0 0 0 4 6 (-180338888924004) false).map Grid.toRows)
private def box10541_0_gram27_left : Option (Grid 12) := box10541_0_gram27_leftRows.map Grid.ofRows
private theorem box10541_0_gram27_left_eq : splitChild? row10541Orientation.signs box10541_0_gram27_run0 0 0 4 6 (-180338888924004) false = box10541_0_gram27_left := by decide +kernel

private def box10541_0_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram27_run0 0 0 4 6 (-180338888924004) true).map Grid.toRows)
private def box10541_0_gram27_right : Option (Grid 12) := box10541_0_gram27_rightRows.map Grid.ofRows
private theorem box10541_0_gram27_right_eq : splitChild? row10541Orientation.signs box10541_0_gram27_run0 0 0 4 6 (-180338888924004) true = box10541_0_gram27_right := by decide +kernel

private def box10541_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram27_left.bind (run row10541Orientation.signs 11 0x9084906298719271976161a4a694a1946194a9649764))).map Grid.toRows)
private def box10541_0_gram28_run0 : Option (Grid 12) := box10541_0_gram28_run0Rows.map Grid.ofRows
private theorem box10541_0_gram28_run0_eq : (box10541_0_gram27_left.bind (run row10541Orientation.signs 11 0x9084906298719271976161a4a694a1946194a9649764)) = box10541_0_gram28_run0 := by decide +kernel

private theorem box10541_0_gram28_run : box10541_0_gram27_left.bind (run row10541Orientation.signs 11 0x9084906298719271976161a4a694a1946194a9649764) = box10541_0_gram28_run0 :=
  box10541_0_gram28_run0_eq

def box10541_0_gram28 : Tree 12 := .close 11 0x9084906298719271976161a4a694a1946194a9649764
private theorem box10541_0_gram28_checked : box10541_0_gram28.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram27_left = true :=
  Tree.checkToFrom_close_eq box10541_0_gram28_run (by decide +kernel)

private def box10541_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram27_right.bind (run row10541Orientation.signs 13 0x9062926192313260614061302130321021979376976474636043))).map Grid.toRows)
private def box10541_0_gram29_run0 : Option (Grid 12) := box10541_0_gram29_run0Rows.map Grid.ofRows
private theorem box10541_0_gram29_run0_eq : (box10541_0_gram27_right.bind (run row10541Orientation.signs 13 0x9062926192313260614061302130321021979376976474636043)) = box10541_0_gram29_run0 := by decide +kernel

private theorem box10541_0_gram29_run : box10541_0_gram27_right.bind (run row10541Orientation.signs 13 0x9062926192313260614061302130321021979376976474636043) = box10541_0_gram29_run0 :=
  box10541_0_gram29_run0_eq

def box10541_0_gram29 : Tree 12 := .close 13 0x9062926192313260614061302130321021979376976474636043
private theorem box10541_0_gram29_checked : box10541_0_gram29.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram27_right = true :=
  Tree.checkToFrom_close_eq box10541_0_gram29_run (by decide +kernel)

def box10541_0_gram27 : Tree 12 := .split 4 0x7430607372637063 4 6 (-180338888924004) box10541_0_gram28 box10541_0_gram29
private theorem box10541_0_gram27_checked : box10541_0_gram27.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram25_right = true :=
  Tree.checkToFrom_split_eq box10541_0_gram27_run box10541_0_gram27_left_eq box10541_0_gram27_right_eq box10541_0_gram28_checked box10541_0_gram29_checked

def box10541_0_gram25 : Tree 12 := .split 9 0x60a8867386949384a04198a4a194a964a694 3 6 (85065168438236) box10541_0_gram26 box10541_0_gram27
private theorem box10541_0_gram25_checked : box10541_0_gram25.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram24_left = true :=
  Tree.checkToFrom_split_eq box10541_0_gram25_run box10541_0_gram25_left_eq box10541_0_gram25_right_eq box10541_0_gram26_checked box10541_0_gram27_checked

private def box10541_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram24_right.bind (run row10541Orientation.signs 3 0x634064306043))).map Grid.toRows)
private def box10541_0_gram30_run0 : Option (Grid 12) := box10541_0_gram30_run0Rows.map Grid.ofRows
private theorem box10541_0_gram30_run0_eq : (box10541_0_gram24_right.bind (run row10541Orientation.signs 3 0x634064306043)) = box10541_0_gram30_run0 := by decide +kernel

private theorem box10541_0_gram30_run : box10541_0_gram24_right.bind (run row10541Orientation.signs 3 0x634064306043) = box10541_0_gram30_run0 :=
  box10541_0_gram30_run0_eq

def box10541_0_gram30 : Tree 12 := .close 3 0x634064306043
private theorem box10541_0_gram30_checked : box10541_0_gram30.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram24_right = true :=
  Tree.checkToFrom_close_eq box10541_0_gram30_run (by decide +kernel)

def box10541_0_gram24 : Tree 12 := .split 6 0x607370838143a04380439041 4 6 (-156520458802562) box10541_0_gram25 box10541_0_gram30
private theorem box10541_0_gram24_checked : box10541_0_gram24.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram20_right = true :=
  Tree.checkToFrom_split_eq box10541_0_gram24_run box10541_0_gram24_left_eq box10541_0_gram24_right_eq box10541_0_gram25_checked box10541_0_gram30_checked

def box10541_0_gram20 : Tree 12 := .split 11 0x40314310403143104031431040314310403143104031 3 6 (61246738316794) box10541_0_gram21 box10541_0_gram24
private theorem box10541_0_gram20_checked : box10541_0_gram20.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box10541_0_gram20_run box10541_0_gram20_left_eq box10541_0_gram20_right_eq box10541_0_gram21_checked box10541_0_gram24_checked

def box10541_0_gram2 : Tree 12 := .split 0 0x0 3 4 (87560090829175) box10541_0_gram3 box10541_0_gram20
private theorem box10541_0_gram2_checked : box10541_0_gram2.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box10541_0_gram2_run box10541_0_gram2_left_eq box10541_0_gram2_right_eq box10541_0_gram3_checked box10541_0_gram20_checked

private def box10541_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram1_right.bind (run row10541Orientation.signs 1 0x8694))).map Grid.toRows)
private def box10541_0_gram31_run0 : Option (Grid 12) := box10541_0_gram31_run0Rows.map Grid.ofRows
private theorem box10541_0_gram31_run0_eq : (box10541_0_gram1_right.bind (run row10541Orientation.signs 1 0x8694)) = box10541_0_gram31_run0 := by decide +kernel

private theorem box10541_0_gram31_run : box10541_0_gram1_right.bind (run row10541Orientation.signs 1 0x8694) = box10541_0_gram31_run0 :=
  box10541_0_gram31_run0_eq

private def box10541_0_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram31_run0 0 0 3 4 (87560090829175) false).map Grid.toRows)
private def box10541_0_gram31_left : Option (Grid 12) := box10541_0_gram31_leftRows.map Grid.ofRows
private theorem box10541_0_gram31_left_eq : splitChild? row10541Orientation.signs box10541_0_gram31_run0 0 0 3 4 (87560090829175) false = box10541_0_gram31_left := by decide +kernel

private def box10541_0_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram31_run0 0 0 3 4 (87560090829175) true).map Grid.toRows)
private def box10541_0_gram31_right : Option (Grid 12) := box10541_0_gram31_rightRows.map Grid.ofRows
private theorem box10541_0_gram31_right_eq : splitChild? row10541Orientation.signs box10541_0_gram31_run0 0 0 3 4 (87560090829175) true = box10541_0_gram31_right := by decide +kernel

private def box10541_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram31_left.bind (run row10541Orientation.signs 32 0x9362927197619361634164316184617386316340614061736043603240314380634032404210427686737263803140314380326063407430213070638143804360434031438032606340604393414031))).map Grid.toRows)
private def box10541_0_gram32_run0 : Option (Grid 12) := box10541_0_gram32_run0Rows.map Grid.ofRows
private theorem box10541_0_gram32_run0_eq : (box10541_0_gram31_left.bind (run row10541Orientation.signs 32 0x9362927197619361634164316184617386316340614061736043603240314380634032404210427686737263803140314380326063407430213070638143804360434031438032606340604393414031)) = box10541_0_gram32_run0 := by decide +kernel

private def box10541_0_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram32_run0.bind (run row10541Orientation.signs 8 0x93629271976193616341643161846173))).map Grid.toRows)
private def box10541_0_gram32_run32 : Option (Grid 12) := box10541_0_gram32_run32Rows.map Grid.ofRows
private theorem box10541_0_gram32_run32_eq : (box10541_0_gram32_run0.bind (run row10541Orientation.signs 8 0x93629271976193616341643161846173)) = box10541_0_gram32_run32 := by decide +kernel

private theorem box10541_0_gram32_run : box10541_0_gram31_left.bind (run row10541Orientation.signs 40 0x9362927197619361634164316184617386316340614061736043603240314380634032404210427686737263803140314380326063407430213070638143804360434031438032606340604393414031) = box10541_0_gram32_run32 :=
  run_from_eq row10541Orientation.signs 32 8 0x9362927197619361634164316184617386316340614061736043603240314380634032404210427686737263803140314380326063407430213070638143804360434031438032606340604393414031 box10541_0_gram32_run0_eq (box10541_0_gram32_run32_eq)

def box10541_0_gram32 : Tree 12 := .close 40 0x9362927197619361634164316184617386316340614061736043603240314380634032404210427686737263803140314380326063407430213070638143804360434031438032606340604393414031
private theorem box10541_0_gram32_checked : box10541_0_gram32.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram31_left = true :=
  Tree.checkToFrom_close_eq box10541_0_gram32_run (by decide +kernel)

private def box10541_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram31_right.bind (run row10541Orientation.signs 12 0x406360326340324043104210427660434031743043104031))).map Grid.toRows)
private def box10541_0_gram33_run0 : Option (Grid 12) := box10541_0_gram33_run0Rows.map Grid.ofRows
private theorem box10541_0_gram33_run0_eq : (box10541_0_gram31_right.bind (run row10541Orientation.signs 12 0x406360326340324043104210427660434031743043104031)) = box10541_0_gram33_run0 := by decide +kernel

private theorem box10541_0_gram33_run : box10541_0_gram31_right.bind (run row10541Orientation.signs 12 0x406360326340324043104210427660434031743043104031) = box10541_0_gram33_run0 :=
  box10541_0_gram33_run0_eq

def box10541_0_gram33 : Tree 12 := .close 12 0x406360326340324043104210427660434031743043104031
private theorem box10541_0_gram33_checked : box10541_0_gram33.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram31_right = true :=
  Tree.checkToFrom_close_eq box10541_0_gram33_run (by decide +kernel)

def box10541_0_gram31 : Tree 12 := .split 1 0x8694 3 4 (87560090829175) box10541_0_gram32 box10541_0_gram33
private theorem box10541_0_gram31_checked : box10541_0_gram31.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box10541_0_gram31_run box10541_0_gram31_left_eq box10541_0_gram31_right_eq box10541_0_gram32_checked box10541_0_gram33_checked

def box10541_0_gram1 : Tree 12 := .split 7 0x4380431040314310438040314380 4 6 (-108883598559678) box10541_0_gram2 box10541_0_gram31
private theorem box10541_0_gram1_checked : box10541_0_gram1.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box10541_0_gram1_run box10541_0_gram1_left_eq box10541_0_gram1_right_eq box10541_0_gram2_checked box10541_0_gram31_checked

private def box10541_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram0_right.bind (run row10541Orientation.signs 8 0x43104031438043104031438040316073))).map Grid.toRows)
private def box10541_0_gram34_run0 : Option (Grid 12) := box10541_0_gram34_run0Rows.map Grid.ofRows
private theorem box10541_0_gram34_run0_eq : (box10541_0_gram0_right.bind (run row10541Orientation.signs 8 0x43104031438043104031438040316073)) = box10541_0_gram34_run0 := by decide +kernel

private theorem box10541_0_gram34_run : box10541_0_gram0_right.bind (run row10541Orientation.signs 8 0x43104031438043104031438040316073) = box10541_0_gram34_run0 :=
  box10541_0_gram34_run0_eq

private def box10541_0_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram34_run0 0 0 4 6 (-108883598559678) false).map Grid.toRows)
private def box10541_0_gram34_left : Option (Grid 12) := box10541_0_gram34_leftRows.map Grid.ofRows
private theorem box10541_0_gram34_left_eq : splitChild? row10541Orientation.signs box10541_0_gram34_run0 0 0 4 6 (-108883598559678) false = box10541_0_gram34_left := by decide +kernel

private def box10541_0_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram34_run0 0 0 4 6 (-108883598559678) true).map Grid.toRows)
private def box10541_0_gram34_right : Option (Grid 12) := box10541_0_gram34_rightRows.map Grid.ofRows
private theorem box10541_0_gram34_right_eq : splitChild? row10541Orientation.signs box10541_0_gram34_run0 0 0 4 6 (-108883598559678) true = box10541_0_gram34_right := by decide +kernel

private theorem box10541_0_gram35_run : box10541_0_gram34_left.bind (run row10541Orientation.signs 0 0x0) = box10541_0_gram34_left :=
  run_from_zero row10541Orientation.signs 0 box10541_0_gram34_left

private def box10541_0_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram34_left 0 0 3 4 (87560090829175) false).map Grid.toRows)
private def box10541_0_gram35_left : Option (Grid 12) := box10541_0_gram35_leftRows.map Grid.ofRows
private theorem box10541_0_gram35_left_eq : splitChild? row10541Orientation.signs box10541_0_gram34_left 0 0 3 4 (87560090829175) false = box10541_0_gram35_left := by decide +kernel

private def box10541_0_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram34_left 0 0 3 4 (87560090829175) true).map Grid.toRows)
private def box10541_0_gram35_right : Option (Grid 12) := box10541_0_gram35_rightRows.map Grid.ofRows
private theorem box10541_0_gram35_right_eq : splitChild? row10541Orientation.signs box10541_0_gram34_left 0 0 3 4 (87560090829175) true = box10541_0_gram35_right := by decide +kernel

private def box10541_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram35_left.bind (run row10541Orientation.signs 11 0x80314031438040314380814390414031438093414031))).map Grid.toRows)
private def box10541_0_gram36_run0 : Option (Grid 12) := box10541_0_gram36_run0Rows.map Grid.ofRows
private theorem box10541_0_gram36_run0_eq : (box10541_0_gram35_left.bind (run row10541Orientation.signs 11 0x80314031438040314380814390414031438093414031)) = box10541_0_gram36_run0 := by decide +kernel

private theorem box10541_0_gram36_run : box10541_0_gram35_left.bind (run row10541Orientation.signs 11 0x80314031438040314380814390414031438093414031) = box10541_0_gram36_run0 :=
  box10541_0_gram36_run0_eq

private def box10541_0_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram36_run0 0 0 3 6 (156520458802562) false).map Grid.toRows)
private def box10541_0_gram36_left : Option (Grid 12) := box10541_0_gram36_leftRows.map Grid.ofRows
private theorem box10541_0_gram36_left_eq : splitChild? row10541Orientation.signs box10541_0_gram36_run0 0 0 3 6 (156520458802562) false = box10541_0_gram36_left := by decide +kernel

private def box10541_0_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram36_run0 0 0 3 6 (156520458802562) true).map Grid.toRows)
private def box10541_0_gram36_right : Option (Grid 12) := box10541_0_gram36_rightRows.map Grid.ofRows
private theorem box10541_0_gram36_right_eq : splitChild? row10541Orientation.signs box10541_0_gram36_run0 0 0 3 6 (156520458802562) true = box10541_0_gram36_right := by decide +kernel

private def box10541_0_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram36_left.bind (run row10541Orientation.signs 1 0x6073))).map Grid.toRows)
private def box10541_0_gram37_run0 : Option (Grid 12) := box10541_0_gram37_run0Rows.map Grid.ofRows
private theorem box10541_0_gram37_run0_eq : (box10541_0_gram36_left.bind (run row10541Orientation.signs 1 0x6073)) = box10541_0_gram37_run0 := by decide +kernel

private theorem box10541_0_gram37_run : box10541_0_gram36_left.bind (run row10541Orientation.signs 1 0x6073) = box10541_0_gram37_run0 :=
  box10541_0_gram37_run0_eq

private def box10541_0_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram37_run0 0 0 4 6 (-156520458802562) false).map Grid.toRows)
private def box10541_0_gram37_left : Option (Grid 12) := box10541_0_gram37_leftRows.map Grid.ofRows
private theorem box10541_0_gram37_left_eq : splitChild? row10541Orientation.signs box10541_0_gram37_run0 0 0 4 6 (-156520458802562) false = box10541_0_gram37_left := by decide +kernel

private def box10541_0_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram37_run0 0 0 4 6 (-156520458802562) true).map Grid.toRows)
private def box10541_0_gram37_right : Option (Grid 12) := box10541_0_gram37_rightRows.map Grid.ofRows
private theorem box10541_0_gram37_right_eq : splitChild? row10541Orientation.signs box10541_0_gram37_run0 0 0 4 6 (-156520458802562) true = box10541_0_gram37_right := by decide +kernel

private def box10541_0_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram37_left.bind (run row10541Orientation.signs 2 0xa964a694))).map Grid.toRows)
private def box10541_0_gram38_run0 : Option (Grid 12) := box10541_0_gram38_run0Rows.map Grid.ofRows
private theorem box10541_0_gram38_run0_eq : (box10541_0_gram37_left.bind (run row10541Orientation.signs 2 0xa964a694)) = box10541_0_gram38_run0 := by decide +kernel

private theorem box10541_0_gram38_run : box10541_0_gram37_left.bind (run row10541Orientation.signs 2 0xa964a694) = box10541_0_gram38_run0 :=
  box10541_0_gram38_run0_eq

private def box10541_0_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram38_run0 0 0 3 6 (132702028681120) false).map Grid.toRows)
private def box10541_0_gram38_left : Option (Grid 12) := box10541_0_gram38_leftRows.map Grid.ofRows
private theorem box10541_0_gram38_left_eq : splitChild? row10541Orientation.signs box10541_0_gram38_run0 0 0 3 6 (132702028681120) false = box10541_0_gram38_left := by decide +kernel

private def box10541_0_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram38_run0 0 0 3 6 (132702028681120) true).map Grid.toRows)
private def box10541_0_gram38_right : Option (Grid 12) := box10541_0_gram38_rightRows.map Grid.ofRows
private theorem box10541_0_gram38_right_eq : splitChild? row10541Orientation.signs box10541_0_gram38_run0 0 0 3 6 (132702028681120) true = box10541_0_gram38_right := by decide +kernel

private def box10541_0_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram38_left.bind (run row10541Orientation.signs 17 0x9062923190319310908493629062603298a032404296906292712170a07372637063))).map Grid.toRows)
private def box10541_0_gram39_run0 : Option (Grid 12) := box10541_0_gram39_run0Rows.map Grid.ofRows
private theorem box10541_0_gram39_run0_eq : (box10541_0_gram38_left.bind (run row10541Orientation.signs 17 0x9062923190319310908493629062603298a032404296906292712170a07372637063)) = box10541_0_gram39_run0 := by decide +kernel

private theorem box10541_0_gram39_run : box10541_0_gram38_left.bind (run row10541Orientation.signs 17 0x9062923190319310908493629062603298a032404296906292712170a07372637063) = box10541_0_gram39_run0 :=
  box10541_0_gram39_run0_eq

def box10541_0_gram39 : Tree 12 := .close 17 0x9062923190319310908493629062603298a032404296906292712170a07372637063
private theorem box10541_0_gram39_checked : box10541_0_gram39.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram38_left = true :=
  Tree.checkToFrom_close_eq box10541_0_gram39_run (by decide +kernel)

private def box10541_0_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram38_right.bind (run row10541Orientation.signs 9 0xa9809840906292712170a073607372637063))).map Grid.toRows)
private def box10541_0_gram40_run0 : Option (Grid 12) := box10541_0_gram40_run0Rows.map Grid.ofRows
private theorem box10541_0_gram40_run0_eq : (box10541_0_gram38_right.bind (run row10541Orientation.signs 9 0xa9809840906292712170a073607372637063)) = box10541_0_gram40_run0 := by decide +kernel

private theorem box10541_0_gram40_run : box10541_0_gram38_right.bind (run row10541Orientation.signs 9 0xa9809840906292712170a073607372637063) = box10541_0_gram40_run0 :=
  box10541_0_gram40_run0_eq

def box10541_0_gram40 : Tree 12 := .close 9 0xa9809840906292712170a073607372637063
private theorem box10541_0_gram40_checked : box10541_0_gram40.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram38_right = true :=
  Tree.checkToFrom_close_eq box10541_0_gram40_run (by decide +kernel)

def box10541_0_gram38 : Tree 12 := .split 2 0xa964a694 3 6 (132702028681120) box10541_0_gram39 box10541_0_gram40
private theorem box10541_0_gram38_checked : box10541_0_gram38.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram37_left = true :=
  Tree.checkToFrom_split_eq box10541_0_gram38_run box10541_0_gram38_left_eq box10541_0_gram38_right_eq box10541_0_gram39_checked box10541_0_gram40_checked

private theorem box10541_0_gram41_run : box10541_0_gram37_right.bind (run row10541Orientation.signs 0 0x0) = box10541_0_gram37_right :=
  run_from_zero row10541Orientation.signs 0 box10541_0_gram37_right

private def box10541_0_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram37_right 0 0 3 6 (132702028681120) false).map Grid.toRows)
private def box10541_0_gram41_left : Option (Grid 12) := box10541_0_gram41_leftRows.map Grid.ofRows
private theorem box10541_0_gram41_left_eq : splitChild? row10541Orientation.signs box10541_0_gram37_right 0 0 3 6 (132702028681120) false = box10541_0_gram41_left := by decide +kernel

private def box10541_0_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram37_right 0 0 3 6 (132702028681120) true).map Grid.toRows)
private def box10541_0_gram41_right : Option (Grid 12) := box10541_0_gram41_rightRows.map Grid.ofRows
private theorem box10541_0_gram41_right_eq : splitChild? row10541Orientation.signs box10541_0_gram37_right 0 0 3 6 (132702028681120) true = box10541_0_gram41_right := by decide +kernel

private def box10541_0_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram41_left.bind (run row10541Orientation.signs 8 0x90849062987192719761613072636043))).map Grid.toRows)
private def box10541_0_gram42_run0 : Option (Grid 12) := box10541_0_gram42_run0Rows.map Grid.ofRows
private theorem box10541_0_gram42_run0_eq : (box10541_0_gram41_left.bind (run row10541Orientation.signs 8 0x90849062987192719761613072636043)) = box10541_0_gram42_run0 := by decide +kernel

private theorem box10541_0_gram42_run : box10541_0_gram41_left.bind (run row10541Orientation.signs 8 0x90849062987192719761613072636043) = box10541_0_gram42_run0 :=
  box10541_0_gram42_run0_eq

def box10541_0_gram42 : Tree 12 := .close 8 0x90849062987192719761613072636043
private theorem box10541_0_gram42_checked : box10541_0_gram42.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram41_left = true :=
  Tree.checkToFrom_close_eq box10541_0_gram42_run (by decide +kernel)

private def box10541_0_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram41_right.bind (run row10541Orientation.signs 12 0x976161309710976460439062927121707430607372637063))).map Grid.toRows)
private def box10541_0_gram43_run0 : Option (Grid 12) := box10541_0_gram43_run0Rows.map Grid.ofRows
private theorem box10541_0_gram43_run0_eq : (box10541_0_gram41_right.bind (run row10541Orientation.signs 12 0x976161309710976460439062927121707430607372637063)) = box10541_0_gram43_run0 := by decide +kernel

private theorem box10541_0_gram43_run : box10541_0_gram41_right.bind (run row10541Orientation.signs 12 0x976161309710976460439062927121707430607372637063) = box10541_0_gram43_run0 :=
  box10541_0_gram43_run0_eq

def box10541_0_gram43 : Tree 12 := .close 12 0x976161309710976460439062927121707430607372637063
private theorem box10541_0_gram43_checked : box10541_0_gram43.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram41_right = true :=
  Tree.checkToFrom_close_eq box10541_0_gram43_run (by decide +kernel)

def box10541_0_gram41 : Tree 12 := .split 0 0x0 3 6 (132702028681120) box10541_0_gram42 box10541_0_gram43
private theorem box10541_0_gram41_checked : box10541_0_gram41.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram37_right = true :=
  Tree.checkToFrom_split_eq box10541_0_gram41_run box10541_0_gram41_left_eq box10541_0_gram41_right_eq box10541_0_gram42_checked box10541_0_gram43_checked

def box10541_0_gram37 : Tree 12 := .split 1 0x6073 4 6 (-156520458802562) box10541_0_gram38 box10541_0_gram41
private theorem box10541_0_gram37_checked : box10541_0_gram37.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram36_left = true :=
  Tree.checkToFrom_split_eq box10541_0_gram37_run box10541_0_gram37_left_eq box10541_0_gram37_right_eq box10541_0_gram38_checked box10541_0_gram41_checked

private def box10541_0_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram36_right.bind (run row10541Orientation.signs 8 0x72632130321074302130327660737063))).map Grid.toRows)
private def box10541_0_gram44_run0 : Option (Grid 12) := box10541_0_gram44_run0Rows.map Grid.ofRows
private theorem box10541_0_gram44_run0_eq : (box10541_0_gram36_right.bind (run row10541Orientation.signs 8 0x72632130321074302130327660737063)) = box10541_0_gram44_run0 := by decide +kernel

private theorem box10541_0_gram44_run : box10541_0_gram36_right.bind (run row10541Orientation.signs 8 0x72632130321074302130327660737063) = box10541_0_gram44_run0 :=
  box10541_0_gram44_run0_eq

private def box10541_0_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram44_run0 0 0 4 6 (-156520458802562) false).map Grid.toRows)
private def box10541_0_gram44_left : Option (Grid 12) := box10541_0_gram44_leftRows.map Grid.ofRows
private theorem box10541_0_gram44_left_eq : splitChild? row10541Orientation.signs box10541_0_gram44_run0 0 0 4 6 (-156520458802562) false = box10541_0_gram44_left := by decide +kernel

private def box10541_0_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram44_run0 0 0 4 6 (-156520458802562) true).map Grid.toRows)
private def box10541_0_gram44_right : Option (Grid 12) := box10541_0_gram44_rightRows.map Grid.ofRows
private theorem box10541_0_gram44_right_eq : splitChild? row10541Orientation.signs box10541_0_gram44_run0 0 0 4 6 (-156520458802562) true = box10541_0_gram44_right := by decide +kernel

private def box10541_0_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram44_left.bind (run row10541Orientation.signs 1 0x6194))).map Grid.toRows)
private def box10541_0_gram45_run0 : Option (Grid 12) := box10541_0_gram45_run0Rows.map Grid.ofRows
private theorem box10541_0_gram45_run0_eq : (box10541_0_gram44_left.bind (run row10541Orientation.signs 1 0x6194)) = box10541_0_gram45_run0 := by decide +kernel

private theorem box10541_0_gram45_run : box10541_0_gram44_left.bind (run row10541Orientation.signs 1 0x6194) = box10541_0_gram45_run0 :=
  box10541_0_gram45_run0_eq

private def box10541_0_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram45_run0 0 0 3 6 (180338888924004) false).map Grid.toRows)
private def box10541_0_gram45_left : Option (Grid 12) := box10541_0_gram45_leftRows.map Grid.ofRows
private theorem box10541_0_gram45_left_eq : splitChild? row10541Orientation.signs box10541_0_gram45_run0 0 0 3 6 (180338888924004) false = box10541_0_gram45_left := by decide +kernel

private def box10541_0_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram45_run0 0 0 3 6 (180338888924004) true).map Grid.toRows)
private def box10541_0_gram45_right : Option (Grid 12) := box10541_0_gram45_rightRows.map Grid.ofRows
private theorem box10541_0_gram45_right_eq : splitChild? row10541Orientation.signs box10541_0_gram45_run0 0 0 3 6 (180338888924004) true = box10541_0_gram45_right := by decide +kernel

private def box10541_0_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram45_left.bind (run row10541Orientation.signs 8 0x96719761972121706130607372637063))).map Grid.toRows)
private def box10541_0_gram46_run0 : Option (Grid 12) := box10541_0_gram46_run0Rows.map Grid.ofRows
private theorem box10541_0_gram46_run0_eq : (box10541_0_gram45_left.bind (run row10541Orientation.signs 8 0x96719761972121706130607372637063)) = box10541_0_gram46_run0 := by decide +kernel

private theorem box10541_0_gram46_run : box10541_0_gram45_left.bind (run row10541Orientation.signs 8 0x96719761972121706130607372637063) = box10541_0_gram46_run0 :=
  box10541_0_gram46_run0_eq

def box10541_0_gram46 : Tree 12 := .close 8 0x96719761972121706130607372637063
private theorem box10541_0_gram46_checked : box10541_0_gram46.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram45_left = true :=
  Tree.checkToFrom_close_eq box10541_0_gram46_run (by decide +kernel)

private def box10541_0_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram45_right.bind (run row10541Orientation.signs 6 0x321021963276927172616130))).map Grid.toRows)
private def box10541_0_gram47_run0 : Option (Grid 12) := box10541_0_gram47_run0Rows.map Grid.ofRows
private theorem box10541_0_gram47_run0_eq : (box10541_0_gram45_right.bind (run row10541Orientation.signs 6 0x321021963276927172616130)) = box10541_0_gram47_run0 := by decide +kernel

private theorem box10541_0_gram47_run : box10541_0_gram45_right.bind (run row10541Orientation.signs 6 0x321021963276927172616130) = box10541_0_gram47_run0 :=
  box10541_0_gram47_run0_eq

def box10541_0_gram47 : Tree 12 := .close 6 0x321021963276927172616130
private theorem box10541_0_gram47_checked : box10541_0_gram47.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram45_right = true :=
  Tree.checkToFrom_close_eq box10541_0_gram47_run (by decide +kernel)

def box10541_0_gram45 : Tree 12 := .split 1 0x6194 3 6 (180338888924004) box10541_0_gram46 box10541_0_gram47
private theorem box10541_0_gram45_checked : box10541_0_gram45.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram44_left = true :=
  Tree.checkToFrom_split_eq box10541_0_gram45_run box10541_0_gram45_left_eq box10541_0_gram45_right_eq box10541_0_gram46_checked box10541_0_gram47_checked

private def box10541_0_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram44_right.bind (run row10541Orientation.signs 1 0x9764))).map Grid.toRows)
private def box10541_0_gram48_run0 : Option (Grid 12) := box10541_0_gram48_run0Rows.map Grid.ofRows
private theorem box10541_0_gram48_run0_eq : (box10541_0_gram44_right.bind (run row10541Orientation.signs 1 0x9764)) = box10541_0_gram48_run0 := by decide +kernel

private theorem box10541_0_gram48_run : box10541_0_gram44_right.bind (run row10541Orientation.signs 1 0x9764) = box10541_0_gram48_run0 :=
  box10541_0_gram48_run0_eq

private def box10541_0_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram48_run0 0 0 3 6 (180338888924004) false).map Grid.toRows)
private def box10541_0_gram48_left : Option (Grid 12) := box10541_0_gram48_leftRows.map Grid.ofRows
private theorem box10541_0_gram48_left_eq : splitChild? row10541Orientation.signs box10541_0_gram48_run0 0 0 3 6 (180338888924004) false = box10541_0_gram48_left := by decide +kernel

private def box10541_0_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram48_run0 0 0 3 6 (180338888924004) true).map Grid.toRows)
private def box10541_0_gram48_right : Option (Grid 12) := box10541_0_gram48_rightRows.map Grid.ofRows
private theorem box10541_0_gram48_right_eq : splitChild? row10541Orientation.signs box10541_0_gram48_run0 0 0 3 6 (180338888924004) true = box10541_0_gram48_right := by decide +kernel

private def box10541_0_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram48_left.bind (run row10541Orientation.signs 7 0x9671976197212170613072637063))).map Grid.toRows)
private def box10541_0_gram49_run0 : Option (Grid 12) := box10541_0_gram49_run0Rows.map Grid.ofRows
private theorem box10541_0_gram49_run0_eq : (box10541_0_gram48_left.bind (run row10541Orientation.signs 7 0x9671976197212170613072637063)) = box10541_0_gram49_run0 := by decide +kernel

private theorem box10541_0_gram49_run : box10541_0_gram48_left.bind (run row10541Orientation.signs 7 0x9671976197212170613072637063) = box10541_0_gram49_run0 :=
  box10541_0_gram49_run0_eq

def box10541_0_gram49 : Tree 12 := .close 7 0x9671976197212170613072637063
private theorem box10541_0_gram49_checked : box10541_0_gram49.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram48_left = true :=
  Tree.checkToFrom_close_eq box10541_0_gram49_run (by decide +kernel)

private def box10541_0_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram48_right.bind (run row10541Orientation.signs 7 0x9761972172606130213032766073))).map Grid.toRows)
private def box10541_0_gram50_run0 : Option (Grid 12) := box10541_0_gram50_run0Rows.map Grid.ofRows
private theorem box10541_0_gram50_run0_eq : (box10541_0_gram48_right.bind (run row10541Orientation.signs 7 0x9761972172606130213032766073)) = box10541_0_gram50_run0 := by decide +kernel

private theorem box10541_0_gram50_run : box10541_0_gram48_right.bind (run row10541Orientation.signs 7 0x9761972172606130213032766073) = box10541_0_gram50_run0 :=
  box10541_0_gram50_run0_eq

def box10541_0_gram50 : Tree 12 := .close 7 0x9761972172606130213032766073
private theorem box10541_0_gram50_checked : box10541_0_gram50.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram48_right = true :=
  Tree.checkToFrom_close_eq box10541_0_gram50_run (by decide +kernel)

def box10541_0_gram48 : Tree 12 := .split 1 0x9764 3 6 (180338888924004) box10541_0_gram49 box10541_0_gram50
private theorem box10541_0_gram48_checked : box10541_0_gram48.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram44_right = true :=
  Tree.checkToFrom_split_eq box10541_0_gram48_run box10541_0_gram48_left_eq box10541_0_gram48_right_eq box10541_0_gram49_checked box10541_0_gram50_checked

def box10541_0_gram44 : Tree 12 := .split 8 0x72632130321074302130327660737063 4 6 (-156520458802562) box10541_0_gram45 box10541_0_gram48
private theorem box10541_0_gram44_checked : box10541_0_gram44.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram36_right = true :=
  Tree.checkToFrom_split_eq box10541_0_gram44_run box10541_0_gram44_left_eq box10541_0_gram44_right_eq box10541_0_gram45_checked box10541_0_gram48_checked

def box10541_0_gram36 : Tree 12 := .split 11 0x80314031438040314380814390414031438093414031 3 6 (156520458802562) box10541_0_gram37 box10541_0_gram44
private theorem box10541_0_gram36_checked : box10541_0_gram36.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram35_left = true :=
  Tree.checkToFrom_split_eq box10541_0_gram36_run box10541_0_gram36_left_eq box10541_0_gram36_right_eq box10541_0_gram37_checked box10541_0_gram44_checked

private def box10541_0_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram35_right.bind (run row10541Orientation.signs 7 0x7083804340314310403143104031))).map Grid.toRows)
private def box10541_0_gram51_run0 : Option (Grid 12) := box10541_0_gram51_run0Rows.map Grid.ofRows
private theorem box10541_0_gram51_run0_eq : (box10541_0_gram35_right.bind (run row10541Orientation.signs 7 0x7083804340314310403143104031)) = box10541_0_gram51_run0 := by decide +kernel

private theorem box10541_0_gram51_run : box10541_0_gram35_right.bind (run row10541Orientation.signs 7 0x7083804340314310403143104031) = box10541_0_gram51_run0 :=
  box10541_0_gram51_run0_eq

private def box10541_0_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram51_run0 0 0 3 6 (156520458802562) false).map Grid.toRows)
private def box10541_0_gram51_left : Option (Grid 12) := box10541_0_gram51_leftRows.map Grid.ofRows
private theorem box10541_0_gram51_left_eq : splitChild? row10541Orientation.signs box10541_0_gram51_run0 0 0 3 6 (156520458802562) false = box10541_0_gram51_left := by decide +kernel

private def box10541_0_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram51_run0 0 0 3 6 (156520458802562) true).map Grid.toRows)
private def box10541_0_gram51_right : Option (Grid 12) := box10541_0_gram51_rightRows.map Grid.ofRows
private theorem box10541_0_gram51_right_eq : splitChild? row10541Orientation.signs box10541_0_gram51_run0 0 0 3 6 (156520458802562) true = box10541_0_gram51_right := by decide +kernel

private def box10541_0_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram51_left.bind (run row10541Orientation.signs 12 0x613060737430814380439041403143107263706340314310))).map Grid.toRows)
private def box10541_0_gram52_run0 : Option (Grid 12) := box10541_0_gram52_run0Rows.map Grid.ofRows
private theorem box10541_0_gram52_run0_eq : (box10541_0_gram51_left.bind (run row10541Orientation.signs 12 0x613060737430814380439041403143107263706340314310)) = box10541_0_gram52_run0 := by decide +kernel

private theorem box10541_0_gram52_run : box10541_0_gram51_left.bind (run row10541Orientation.signs 12 0x613060737430814380439041403143107263706340314310) = box10541_0_gram52_run0 :=
  box10541_0_gram52_run0_eq

private def box10541_0_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram52_run0 0 0 4 6 (-156520458802562) false).map Grid.toRows)
private def box10541_0_gram52_left : Option (Grid 12) := box10541_0_gram52_leftRows.map Grid.ofRows
private theorem box10541_0_gram52_left_eq : splitChild? row10541Orientation.signs box10541_0_gram52_run0 0 0 4 6 (-156520458802562) false = box10541_0_gram52_left := by decide +kernel

private def box10541_0_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram52_run0 0 0 4 6 (-156520458802562) true).map Grid.toRows)
private def box10541_0_gram52_right : Option (Grid 12) := box10541_0_gram52_rightRows.map Grid.ofRows
private theorem box10541_0_gram52_right_eq : splitChild? row10541Orientation.signs box10541_0_gram52_run0 0 0 4 6 (-156520458802562) true = box10541_0_gram52_right := by decide +kernel

private def box10541_0_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram52_left.bind (run row10541Orientation.signs 10 0x97647430708387a3a3949384749698a4a964a643))).map Grid.toRows)
private def box10541_0_gram53_run0 : Option (Grid 12) := box10541_0_gram53_run0Rows.map Grid.ofRows
private theorem box10541_0_gram53_run0_eq : (box10541_0_gram52_left.bind (run row10541Orientation.signs 10 0x97647430708387a3a3949384749698a4a964a643)) = box10541_0_gram53_run0 := by decide +kernel

private theorem box10541_0_gram53_run : box10541_0_gram52_left.bind (run row10541Orientation.signs 10 0x97647430708387a3a3949384749698a4a964a643) = box10541_0_gram53_run0 :=
  box10541_0_gram53_run0_eq

private def box10541_0_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram53_run0 0 0 3 6 (132702028681120) false).map Grid.toRows)
private def box10541_0_gram53_left : Option (Grid 12) := box10541_0_gram53_leftRows.map Grid.ofRows
private theorem box10541_0_gram53_left_eq : splitChild? row10541Orientation.signs box10541_0_gram53_run0 0 0 3 6 (132702028681120) false = box10541_0_gram53_left := by decide +kernel

private def box10541_0_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram53_run0 0 0 3 6 (132702028681120) true).map Grid.toRows)
private def box10541_0_gram53_right : Option (Grid 12) := box10541_0_gram53_rightRows.map Grid.ofRows
private theorem box10541_0_gram53_right_eq : splitChild? row10541Orientation.signs box10541_0_gram53_run0 0 0 3 6 (132702028681120) true = box10541_0_gram53_right := by decide +kernel

private def box10541_0_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram53_left.bind (run row10541Orientation.signs 6 0x809490629271217072637063))).map Grid.toRows)
private def box10541_0_gram54_run0 : Option (Grid 12) := box10541_0_gram54_run0Rows.map Grid.ofRows
private theorem box10541_0_gram54_run0_eq : (box10541_0_gram53_left.bind (run row10541Orientation.signs 6 0x809490629271217072637063)) = box10541_0_gram54_run0 := by decide +kernel

private theorem box10541_0_gram54_run : box10541_0_gram53_left.bind (run row10541Orientation.signs 6 0x809490629271217072637063) = box10541_0_gram54_run0 :=
  box10541_0_gram54_run0_eq

def box10541_0_gram54 : Tree 12 := .close 6 0x809490629271217072637063
private theorem box10541_0_gram54_checked : box10541_0_gram54.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram53_left = true :=
  Tree.checkToFrom_close_eq box10541_0_gram54_run (by decide +kernel)

private def box10541_0_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram53_right.bind (run row10541Orientation.signs 8 0x70627291976121706130607372637063))).map Grid.toRows)
private def box10541_0_gram55_run0 : Option (Grid 12) := box10541_0_gram55_run0Rows.map Grid.ofRows
private theorem box10541_0_gram55_run0_eq : (box10541_0_gram53_right.bind (run row10541Orientation.signs 8 0x70627291976121706130607372637063)) = box10541_0_gram55_run0 := by decide +kernel

private theorem box10541_0_gram55_run : box10541_0_gram53_right.bind (run row10541Orientation.signs 8 0x70627291976121706130607372637063) = box10541_0_gram55_run0 :=
  box10541_0_gram55_run0_eq

def box10541_0_gram55 : Tree 12 := .close 8 0x70627291976121706130607372637063
private theorem box10541_0_gram55_checked : box10541_0_gram55.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram53_right = true :=
  Tree.checkToFrom_close_eq box10541_0_gram55_run (by decide +kernel)

def box10541_0_gram53 : Tree 12 := .split 10 0x97647430708387a3a3949384749698a4a964a643 3 6 (132702028681120) box10541_0_gram54 box10541_0_gram55
private theorem box10541_0_gram53_checked : box10541_0_gram53.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram52_left = true :=
  Tree.checkToFrom_split_eq box10541_0_gram53_run box10541_0_gram53_left_eq box10541_0_gram53_right_eq box10541_0_gram54_checked box10541_0_gram55_checked

private def box10541_0_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram52_right.bind (run row10541Orientation.signs 7 0x9084906298719271976197646140))).map Grid.toRows)
private def box10541_0_gram56_run0 : Option (Grid 12) := box10541_0_gram56_run0Rows.map Grid.ofRows
private theorem box10541_0_gram56_run0_eq : (box10541_0_gram52_right.bind (run row10541Orientation.signs 7 0x9084906298719271976197646140)) = box10541_0_gram56_run0 := by decide +kernel

private theorem box10541_0_gram56_run : box10541_0_gram52_right.bind (run row10541Orientation.signs 7 0x9084906298719271976197646140) = box10541_0_gram56_run0 :=
  box10541_0_gram56_run0_eq

def box10541_0_gram56 : Tree 12 := .close 7 0x9084906298719271976197646140
private theorem box10541_0_gram56_checked : box10541_0_gram56.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram52_right = true :=
  Tree.checkToFrom_close_eq box10541_0_gram56_run (by decide +kernel)

def box10541_0_gram52 : Tree 12 := .split 12 0x613060737430814380439041403143107263706340314310 4 6 (-156520458802562) box10541_0_gram53 box10541_0_gram56
private theorem box10541_0_gram52_checked : box10541_0_gram52.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram51_left = true :=
  Tree.checkToFrom_split_eq box10541_0_gram52_run box10541_0_gram52_left_eq box10541_0_gram52_right_eq box10541_0_gram53_checked box10541_0_gram56_checked

private def box10541_0_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram51_right.bind (run row10541Orientation.signs 10 0x4320429692717261726061302130327660737063))).map Grid.toRows)
private def box10541_0_gram57_run0 : Option (Grid 12) := box10541_0_gram57_run0Rows.map Grid.ofRows
private theorem box10541_0_gram57_run0_eq : (box10541_0_gram51_right.bind (run row10541Orientation.signs 10 0x4320429692717261726061302130327660737063)) = box10541_0_gram57_run0 := by decide +kernel

private theorem box10541_0_gram57_run : box10541_0_gram51_right.bind (run row10541Orientation.signs 10 0x4320429692717261726061302130327660737063) = box10541_0_gram57_run0 :=
  box10541_0_gram57_run0_eq

def box10541_0_gram57 : Tree 12 := .close 10 0x4320429692717261726061302130327660737063
private theorem box10541_0_gram57_checked : box10541_0_gram57.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram51_right = true :=
  Tree.checkToFrom_close_eq box10541_0_gram57_run (by decide +kernel)

def box10541_0_gram51 : Tree 12 := .split 7 0x7083804340314310403143104031 3 6 (156520458802562) box10541_0_gram52 box10541_0_gram57
private theorem box10541_0_gram51_checked : box10541_0_gram51.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram35_right = true :=
  Tree.checkToFrom_split_eq box10541_0_gram51_run box10541_0_gram51_left_eq box10541_0_gram51_right_eq box10541_0_gram52_checked box10541_0_gram57_checked

def box10541_0_gram35 : Tree 12 := .split 0 0x0 3 4 (87560090829175) box10541_0_gram36 box10541_0_gram51
private theorem box10541_0_gram35_checked : box10541_0_gram35.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram34_left = true :=
  Tree.checkToFrom_split_eq box10541_0_gram35_run box10541_0_gram35_left_eq box10541_0_gram35_right_eq box10541_0_gram36_checked box10541_0_gram51_checked

private theorem box10541_0_gram58_run : box10541_0_gram34_right.bind (run row10541Orientation.signs 0 0x0) = box10541_0_gram34_right :=
  run_from_zero row10541Orientation.signs 0 box10541_0_gram34_right

private def box10541_0_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram34_right 0 0 3 4 (87560090829175) false).map Grid.toRows)
private def box10541_0_gram58_left : Option (Grid 12) := box10541_0_gram58_leftRows.map Grid.ofRows
private theorem box10541_0_gram58_left_eq : splitChild? row10541Orientation.signs box10541_0_gram34_right 0 0 3 4 (87560090829175) false = box10541_0_gram58_left := by decide +kernel

private def box10541_0_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram34_right 0 0 3 4 (87560090829175) true).map Grid.toRows)
private def box10541_0_gram58_right : Option (Grid 12) := box10541_0_gram58_rightRows.map Grid.ofRows
private theorem box10541_0_gram58_right_eq : splitChild? row10541Orientation.signs box10541_0_gram34_right 0 0 3 4 (87560090829175) true = box10541_0_gram58_right := by decide +kernel

private def box10541_0_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram58_left.bind (run row10541Orientation.signs 6 0x403143804031438040314380))).map Grid.toRows)
private def box10541_0_gram59_run0 : Option (Grid 12) := box10541_0_gram59_run0Rows.map Grid.ofRows
private theorem box10541_0_gram59_run0_eq : (box10541_0_gram58_left.bind (run row10541Orientation.signs 6 0x403143804031438040314380)) = box10541_0_gram59_run0 := by decide +kernel

private theorem box10541_0_gram59_run : box10541_0_gram58_left.bind (run row10541Orientation.signs 6 0x403143804031438040314380) = box10541_0_gram59_run0 :=
  box10541_0_gram59_run0_eq

private def box10541_0_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram59_run0 0 0 3 6 (156520458802562) false).map Grid.toRows)
private def box10541_0_gram59_left : Option (Grid 12) := box10541_0_gram59_leftRows.map Grid.ofRows
private theorem box10541_0_gram59_left_eq : splitChild? row10541Orientation.signs box10541_0_gram59_run0 0 0 3 6 (156520458802562) false = box10541_0_gram59_left := by decide +kernel

private def box10541_0_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram59_run0 0 0 3 6 (156520458802562) true).map Grid.toRows)
private def box10541_0_gram59_right : Option (Grid 12) := box10541_0_gram59_rightRows.map Grid.ofRows
private theorem box10541_0_gram59_right_eq : splitChild? row10541Orientation.signs box10541_0_gram59_run0 0 0 3 6 (156520458802562) true = box10541_0_gram59_right := by decide +kernel

private def box10541_0_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram59_left.bind (run row10541Orientation.signs 2 0x64306043))).map Grid.toRows)
private def box10541_0_gram60_run0 : Option (Grid 12) := box10541_0_gram60_run0Rows.map Grid.ofRows
private theorem box10541_0_gram60_run0_eq : (box10541_0_gram59_left.bind (run row10541Orientation.signs 2 0x64306043)) = box10541_0_gram60_run0 := by decide +kernel

private theorem box10541_0_gram60_run : box10541_0_gram59_left.bind (run row10541Orientation.signs 2 0x64306043) = box10541_0_gram60_run0 :=
  box10541_0_gram60_run0_eq

def box10541_0_gram60 : Tree 12 := .close 2 0x64306043
private theorem box10541_0_gram60_checked : box10541_0_gram60.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram59_left = true :=
  Tree.checkToFrom_close_eq box10541_0_gram60_run (by decide +kernel)

private def box10541_0_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram59_right.bind (run row10541Orientation.signs 6 0x60737083321087a321303276))).map Grid.toRows)
private def box10541_0_gram61_run0 : Option (Grid 12) := box10541_0_gram61_run0Rows.map Grid.ofRows
private theorem box10541_0_gram61_run0_eq : (box10541_0_gram59_right.bind (run row10541Orientation.signs 6 0x60737083321087a321303276)) = box10541_0_gram61_run0 := by decide +kernel

private theorem box10541_0_gram61_run : box10541_0_gram59_right.bind (run row10541Orientation.signs 6 0x60737083321087a321303276) = box10541_0_gram61_run0 :=
  box10541_0_gram61_run0_eq

private def box10541_0_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram61_run0 0 0 4 6 (-68640045853631) false).map Grid.toRows)
private def box10541_0_gram61_left : Option (Grid 12) := box10541_0_gram61_leftRows.map Grid.ofRows
private theorem box10541_0_gram61_left_eq : splitChild? row10541Orientation.signs box10541_0_gram61_run0 0 0 4 6 (-68640045853631) false = box10541_0_gram61_left := by decide +kernel

private def box10541_0_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram61_run0 0 0 4 6 (-68640045853631) true).map Grid.toRows)
private def box10541_0_gram61_right : Option (Grid 12) := box10541_0_gram61_rightRows.map Grid.ofRows
private theorem box10541_0_gram61_right_eq : splitChild? row10541Orientation.signs box10541_0_gram61_run0 0 0 4 6 (-68640045853631) true = box10541_0_gram61_right := by decide +kernel

private theorem box10541_0_gram62_run : box10541_0_gram61_left.bind (run row10541Orientation.signs 0 0x0) = box10541_0_gram61_left :=
  run_from_zero row10541Orientation.signs 0 box10541_0_gram61_left

private def box10541_0_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram61_left 0 0 3 6 (180338888924004) false).map Grid.toRows)
private def box10541_0_gram62_left : Option (Grid 12) := box10541_0_gram62_leftRows.map Grid.ofRows
private theorem box10541_0_gram62_left_eq : splitChild? row10541Orientation.signs box10541_0_gram61_left 0 0 3 6 (180338888924004) false = box10541_0_gram62_left := by decide +kernel

private def box10541_0_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_0_gram61_left 0 0 3 6 (180338888924004) true).map Grid.toRows)
private def box10541_0_gram62_right : Option (Grid 12) := box10541_0_gram62_rightRows.map Grid.ofRows
private theorem box10541_0_gram62_right_eq : splitChild? row10541Orientation.signs box10541_0_gram61_left 0 0 3 6 (180338888924004) true = box10541_0_gram62_right := by decide +kernel

private def box10541_0_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram62_left.bind (run row10541Orientation.signs 4 0x6430431040636043))).map Grid.toRows)
private def box10541_0_gram63_run0 : Option (Grid 12) := box10541_0_gram63_run0Rows.map Grid.ofRows
private theorem box10541_0_gram63_run0_eq : (box10541_0_gram62_left.bind (run row10541Orientation.signs 4 0x6430431040636043)) = box10541_0_gram63_run0 := by decide +kernel

private theorem box10541_0_gram63_run : box10541_0_gram62_left.bind (run row10541Orientation.signs 4 0x6430431040636043) = box10541_0_gram63_run0 :=
  box10541_0_gram63_run0_eq

def box10541_0_gram63 : Tree 12 := .close 4 0x6430431040636043
private theorem box10541_0_gram63_checked : box10541_0_gram63.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram62_left = true :=
  Tree.checkToFrom_close_eq box10541_0_gram63_run (by decide +kernel)

private def box10541_0_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram62_right.bind (run row10541Orientation.signs 7 0x9271926172616130213032766073))).map Grid.toRows)
private def box10541_0_gram64_run0 : Option (Grid 12) := box10541_0_gram64_run0Rows.map Grid.ofRows
private theorem box10541_0_gram64_run0_eq : (box10541_0_gram62_right.bind (run row10541Orientation.signs 7 0x9271926172616130213032766073)) = box10541_0_gram64_run0 := by decide +kernel

private theorem box10541_0_gram64_run : box10541_0_gram62_right.bind (run row10541Orientation.signs 7 0x9271926172616130213032766073) = box10541_0_gram64_run0 :=
  box10541_0_gram64_run0_eq

def box10541_0_gram64 : Tree 12 := .close 7 0x9271926172616130213032766073
private theorem box10541_0_gram64_checked : box10541_0_gram64.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram62_right = true :=
  Tree.checkToFrom_close_eq box10541_0_gram64_run (by decide +kernel)

def box10541_0_gram62 : Tree 12 := .split 0 0x0 3 6 (180338888924004) box10541_0_gram63 box10541_0_gram64
private theorem box10541_0_gram62_checked : box10541_0_gram62.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram61_left = true :=
  Tree.checkToFrom_split_eq box10541_0_gram62_run box10541_0_gram62_left_eq box10541_0_gram62_right_eq box10541_0_gram63_checked box10541_0_gram64_checked

private def box10541_0_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram61_right.bind (run row10541Orientation.signs 3 0x431040636340))).map Grid.toRows)
private def box10541_0_gram65_run0 : Option (Grid 12) := box10541_0_gram65_run0Rows.map Grid.ofRows
private theorem box10541_0_gram65_run0_eq : (box10541_0_gram61_right.bind (run row10541Orientation.signs 3 0x431040636340)) = box10541_0_gram65_run0 := by decide +kernel

private theorem box10541_0_gram65_run : box10541_0_gram61_right.bind (run row10541Orientation.signs 3 0x431040636340) = box10541_0_gram65_run0 :=
  box10541_0_gram65_run0_eq

def box10541_0_gram65 : Tree 12 := .close 3 0x431040636340
private theorem box10541_0_gram65_checked : box10541_0_gram65.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram61_right = true :=
  Tree.checkToFrom_close_eq box10541_0_gram65_run (by decide +kernel)

def box10541_0_gram61 : Tree 12 := .split 6 0x60737083321087a321303276 4 6 (-68640045853631) box10541_0_gram62 box10541_0_gram65
private theorem box10541_0_gram61_checked : box10541_0_gram61.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram59_right = true :=
  Tree.checkToFrom_split_eq box10541_0_gram61_run box10541_0_gram61_left_eq box10541_0_gram61_right_eq box10541_0_gram62_checked box10541_0_gram65_checked

def box10541_0_gram59 : Tree 12 := .split 6 0x403143804031438040314380 3 6 (156520458802562) box10541_0_gram60 box10541_0_gram61
private theorem box10541_0_gram59_checked : box10541_0_gram59.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram58_left = true :=
  Tree.checkToFrom_split_eq box10541_0_gram59_run box10541_0_gram59_left_eq box10541_0_gram59_right_eq box10541_0_gram60_checked box10541_0_gram61_checked

private def box10541_0_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram58_right.bind (run row10541Orientation.signs 32 0x90629271213097649064607363403240642072a8427670836073804374a29041823142314031324074308230213043107083814380434231403132404310421042764031743043104031))).map Grid.toRows)
private def box10541_0_gram66_run0 : Option (Grid 12) := box10541_0_gram66_run0Rows.map Grid.ofRows
private theorem box10541_0_gram66_run0_eq : (box10541_0_gram58_right.bind (run row10541Orientation.signs 32 0x90629271213097649064607363403240642072a8427670836073804374a29041823142314031324074308230213043107083814380434231403132404310421042764031743043104031)) = box10541_0_gram66_run0 := by decide +kernel

private def box10541_0_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_0_gram66_run0.bind (run row10541Orientation.signs 5 0x90629271213097649064))).map Grid.toRows)
private def box10541_0_gram66_run32 : Option (Grid 12) := box10541_0_gram66_run32Rows.map Grid.ofRows
private theorem box10541_0_gram66_run32_eq : (box10541_0_gram66_run0.bind (run row10541Orientation.signs 5 0x90629271213097649064)) = box10541_0_gram66_run32 := by decide +kernel

private theorem box10541_0_gram66_run : box10541_0_gram58_right.bind (run row10541Orientation.signs 37 0x90629271213097649064607363403240642072a8427670836073804374a29041823142314031324074308230213043107083814380434231403132404310421042764031743043104031) = box10541_0_gram66_run32 :=
  run_from_eq row10541Orientation.signs 32 5 0x90629271213097649064607363403240642072a8427670836073804374a29041823142314031324074308230213043107083814380434231403132404310421042764031743043104031 box10541_0_gram66_run0_eq (box10541_0_gram66_run32_eq)

def box10541_0_gram66 : Tree 12 := .close 37 0x90629271213097649064607363403240642072a8427670836073804374a29041823142314031324074308230213043107083814380434231403132404310421042764031743043104031
private theorem box10541_0_gram66_checked : box10541_0_gram66.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram58_right = true :=
  Tree.checkToFrom_close_eq box10541_0_gram66_run (by decide +kernel)

def box10541_0_gram58 : Tree 12 := .split 0 0x0 3 4 (87560090829175) box10541_0_gram59 box10541_0_gram66
private theorem box10541_0_gram58_checked : box10541_0_gram58.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram34_right = true :=
  Tree.checkToFrom_split_eq box10541_0_gram58_run box10541_0_gram58_left_eq box10541_0_gram58_right_eq box10541_0_gram59_checked box10541_0_gram66_checked

def box10541_0_gram34 : Tree 12 := .split 8 0x43104031438043104031438040316073 4 6 (-108883598559678) box10541_0_gram35 box10541_0_gram58
private theorem box10541_0_gram34_checked : box10541_0_gram34.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box10541_0_gram34_run box10541_0_gram34_left_eq box10541_0_gram34_right_eq box10541_0_gram35_checked box10541_0_gram58_checked

def box10541_0_gram0 : Tree 12 := .split 12 0x3210708321303210a38787a321303210a387a08321303210 3 6 (108883598559678) box10541_0_gram1 box10541_0_gram34
private theorem box10541_0_gram0_checked : box10541_0_gram0.checkToFrom row10541Orientation.signs (fun _ => false) box10541_0_start = true :=
  Tree.checkToFrom_split_eq box10541_0_gram0_run box10541_0_gram0_left_eq box10541_0_gram0_right_eq box10541_0_gram1_checked box10541_0_gram34_checked

def box10541_0 : CoherenceTree 12 := .box box10541_0_gram0

theorem box10541_0_checked : box10541_0.withAngles row10541Pattern row10541Orientation.signs row10541Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10541Pattern) (s := row10541Orientation.signs) (cuts := row10541Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box10541_0_gram0)
    box10541_0_start_eq box10541_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
